import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346284d)) (.fork (leaf 0xe618c29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x115195) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1101b1) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62744d81b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec578ab)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x11018f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11518d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1c22844f89d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234466891)) (.fork (leaf 0x14624c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xea1941a825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xce595242)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e638c69873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1d239c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xba56d236)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1de39c678c7)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be36c4f89b)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c63857)) (.fork (leaf 0x15e27c4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f23c)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1181fb)) (.fork (leaf 0x1822c457831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1d22a452889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x1101b9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb8569236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a224447889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2e45b897) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239454869)) (.fork (leaf 0x15629c51883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xc8589310)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45582d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be35c4f897)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2444788b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4c821) (leaf 0x13c848))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233448851)) (.fork (leaf 0x15224444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x16a2644a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10716f) (leaf 0x122894)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3345688d)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462895)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6704e)) (.fork (leaf 0x1762dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x107169) (leaf 0xbd5732e4)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c48851)) (.fork (leaf 0x20220438861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235464859)) (.fork (leaf 0x12e25449883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x121812)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45282d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae34c63897)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x15222414809)) (.fork (leaf 0x17a2d452835) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc4d82302)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x19623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x109145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4568a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1be2844f897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x123896)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722d44c839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11b806)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x102a03) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224447889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc59837) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c64869)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45582d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3545a895)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13e2444788b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1822844f899) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744681d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xcf597242)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c658c7)) (.fork (leaf 0xf21d439835) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2b44e88d)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x1e62d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc2f83f) (leaf 0x128820))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1a233c668cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622b44682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da394568a5)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12222408809)) (.fork (leaf 0x1722d44a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc3d802fe)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc48831) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b472865)) (.fork (leaf 0x14227c4d897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822e45b839) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd2d9e33a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22c454889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb956b236)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c66891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x16224446889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x120890)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c4e89b)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19e27c4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d459835) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844f891) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11e88c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc54831) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x16a2744a893) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd159b244)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722644b889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1be33c4f88f)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7506a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4e891) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x11d80a)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e639471863)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646a859)) (.fork (leaf 0x16625449883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda19416825)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1131ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ee39c5b8a7)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c63897)) (.fork (leaf 0x19e27c4780f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2944a835) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0x19623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4781f) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xb5563234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0xd4da2246)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1722d454839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1be27c4d897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1722dc5a8b3)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12223c46889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1341680d)) (.fork (leaf 0x1722dc59897) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc39837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722644a889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ba3544e895)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11718d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62ec59893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4e821) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c234466851)) (.fork (leaf 0x18624c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xced96242)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc4087f)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1e62d4598a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xbbd702de)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c64851)) (.fork (leaf 0x1021fc3783f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1a228448889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1da2c45688d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f636c5d89b)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b6354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e22c457891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x16a2744c895) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xd259d338)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1722c454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb8d6a236)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021f42e83d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14224446889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc4b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x120810)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc2b837) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2c4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ee35c5b897)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x15e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2cc52835) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e80c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63746d89b)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd0d9a244)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be344678c7)) (.fork (leaf 0x1ea1d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1422644b889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17e2bc4f88f)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6a054)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14227c4e899) (leaf 0x13b846))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xbdd742e6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a899)) (.fork (leaf 0x13625449883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0d416825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ca29451825) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x121892)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1de39c578a7)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee35c69897)) (.fork (leaf 0x15e27c4780f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x19222424809)) (.fork (leaf 0x17a2d44a835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f80e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x15623c45883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be2844f88f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2744a815) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1cc32863)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c470881)) (.fork (leaf 0x16e2d459893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c668c9)) (.fork (leaf 0x104a07) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846e8d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16224447889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c54869)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc33857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2b45588d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fa3746689d)) (.fork (leaf 0x1722844c889) (leaf 0x134838))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2dc4f897)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1171b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844f899) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e234466851)) (.fork (leaf 0x13224444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c678af)) (.fork (leaf 0x1161a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x122814)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3344e88d)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6604c)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de39c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xbcd722e2)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1c234467851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1422744a81d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3945a8a5)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d452895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xc4581300)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x15623445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e22c457831) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x123816)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d22e454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xb9d6c236)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a224446889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x106a0b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c4e89b)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be3646b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12620c09803)) (.fork (leaf 0x17a2e45a835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14227c48821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc2d7e23c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1822c457891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xd1d9c244)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de33c5788f)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10e18d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x79072)) (.fork (leaf 0x1e62dc59893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1822844f89d) (leaf 0x128649276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x11d88a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2544681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xcdd94242)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1622bc568ab)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be35c63857)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x15626c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x114195) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b839) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd55a3246)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c42c642dd8d3e1a740b642d58bf22a52169c88502d90b46299893711f90b3e0cf8218824703e409181728583194459f8652857f21244258aaa857b20ec5aa883885772a4c39d82b085070a0c54d42b9911205b215bc36306d207fc54f42b388162a7a158ca93122e14fc2b44293852e0a4c0b5427d853609f2153ca470db10a960c386930baa173a151c5f702d90a7654a85f50ca108861108af104350a460048a5f13c6290453e428f907a2d44420428d953e286c5b18a168517257c4b0816c851321344238172850f290c54f42858ada2a4a140c8c905010a0e09c88a3050323340b9427f8ae22a4a13ec29902d509ee2fa89610b9d09e654a865b1676195213bc36306fa28e413942758856101a139c797137225ea138c40704df0c6418b816a82732a6c44f8139114509b617a82fb02e109ae7808f1083db07b46c4426983da361a133c1ed1b0909960f68d828397072c651426383963282130c1cb193d097e0e58c9c84bb072c64d41cf839e325212dc1cf1925095e0e78c9084a7073c6474251839e32320ebc1d718ed093e0eb8c748493075c639424383ae31c211fc1d718dd08f60058c66845f079c608422983ce303a10ec1e71819084e0f38c0a841f07645f741df83be2f7a105c1df17b907860f08bd083d307845e741d5978207a40ea8bb2840b07a45d74055951e0152101c8fb16b223fa0ffca430f5a269a0fdc881125e23e20fcca950cb62c7c32c41f78bde19620f9c5ab0b5a2aaa0f8c18109e221dc27241ef9b3636743d741ed9afa00046bf416982d22a520f1c24b04a22a542fc86da83bb2f9c5f481db89f62a6a0ebcc6b030e31b20e7cc890bf6322a0e6cc7915be31ea0e5cc97031e326206ccc5718aa30ac56b8c2c812f0364620400b8016314462081c9001607940f38c51012e30046088c230016079c0ec8c51012e314c61c8c3b185630b460f8c0f03da2ffa0e4cc1515aa305a04bcc4117ee2b2c5fc400b83de025c0f38c1303ca30140f18bf503be2f940e681cb039e075c0ed81c900163c3c7868b748017002c5c141c983922e420edc1db1735075e0eb8ba8839f073c5dc41cb83962f220e6c1dd17ad025e0f381e503b2077c0f08c271852305c6088c0118062fe45f88bdf17a207c40ea81cd17622ecc5d68ba1012e2e7a0f8cbc10b022ef20f7c1e703ca076461e8c3f185630b40f58c231822300c0f6cbef17ce2b245f441eb985a30ac60a8ad1182d07a60f48b9d02fe2e7a0f4c1cd1741079e603818d181107960ec81e317e507660f281e703b207540e68bc3178a2ef45d88bb3175a2e8404a8b9e83cf07845e941e583be2f820f1c1e303c207745ea41e383be2f8a0f0cbcb00062f320efcbd903022f6a0eec1cb03b22f1a0e5c1cf03962eda0e7c1d7039e2e9a0ebc1db03ae2e620edc1db03ba3c347858b7283bb002c5c041db83922e3a0ecc1cb03aa2ed20e5c1cf03962e920e7c1d7039e2e5a0ebc1d703b23c2c7848b7083b3002c5bf41d783922e320eac1cb039a2e8a0e5c1cf03962e520e7c1cf03aa3c247838b6e83ab002c5be41cf83922e2a0e6c1cb172607340e78f051e062daa0e7c00b16f107360e48b868397072c0e68f071e0a2db20e6c00b16f5072e5c481c9951e2e12005ca8b16ed00260048b13001506fe0048b11001506ee0048b0f001506d60048b0d001506460048b030015001e0048af7001500160028abb000d063e0028ab9000d06360028ab7000d000e0028ab5000d00060008ab30005061e0008ab1000506060008aaf000505fe0008aad000505ce5488a8d154d05c65478a8b154905b65468a91154505ae5458a8f154105960058a8100110586539800a82bf2954005415794a2002a0a8c9f7001505364fa800a827f251c005413d8f8a001a09dc7c3000d04e63df8006826f1ef400341358f76001a099c7b9000d04c63db8006825f1df4001412d8ef6000a095c779000504a63078006824f183400341258c16001a091c607000d047e3028006823b180c00341178c02001a089c5ff000d043e2fe80068217172c00141098b92000a083c5c300050416295800681fb14a400340f98a4e001a07bc525000d03d6291800681db148400340eb8a3e001a074c51d000d039e28d800681cb146400340e389c2000a070c4df0005037e26c800281b7135400340d389a6001a063c4d1000d031626780068187132c00340bf8992001a05ec4c7000d02ee26280068173130c00340b78902000a05ac47f000502c623d8002815711dc001409788ea000a04ac4730005024e003847100090246003846f0009023e003846d00090236003846b0009022e00384690009022600384670009021e0018465000101fe0018463000101f60018461000101e6001845f000101c6001845d000101ae001845b000101a6229800880cf113c004406588960022031c3ef001101861f6800880bf0d6c004405d86a6002202dc28900090166134800080a7099c000404f84c20022023c25d0011011609b8004808304d4002403982660012017c10b000100ae084800080530234002402780d60002012c0690001008e032800080430184002401f80ba001200ec02b0001006e0028023000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10b223fc0010faa1ea43c343ef830213ac272406d830201cc036439b82fe0fba199c18706650e4e0c08392870b0e6c54f4383936a26dc1c2838286bb2a4c29b835c869f0d3c54a42fb83020bea15bc35f056d078e12381e284ab1d9c12a431b953e0c6c13a427b830e09ea06ac0d5153907c62a8868f03e111f6549856b164609fa0a2c14315b60512152c9610549103e2078a9e880f101c54f447b8cae2a5223cc659152911de0008786837706ec52b444d800a1f220dfc1bf089911d62b48a9288e715ac549447191422a6a148c935052111be4518a9a88db061c086446b831e1842234c18100d9032e0658a92819b033454940cf819e2a4a233c17f00590ebe1d78a9c87530ea454e43ad875a2a72232c3ab1539118e0c385ce88c3285c54f445f94362a7a004c00914f911765098a9e8897287454f440994322a7a124ca15153d08762048a9e83c30604272409f8492027c62f8c6118ae315406c81e1013e317c62a85a318ad078654980f31882311461881e1039330542a78c16813f112c10e8c4103920874620845d0896027c0f08c331832084c1fe81dd041607a420f820517562b045d6445d843a31042258a93185a30c404f81e0839330ac61881c903c1027e60a809f182d116e123822288b3244429f820285430a7c150816a878b2a7c522869b0789115e549873709f20a1222ac8f916ae23fa212ca9d075e0eb4534842488a7335c3338cd888a30d9c0b541f7952a197c0fb4113952a09e4089866302e5107e20f8bbe843b0874624440d881a3b52227c40d1da5112e10e8c4a83bb07745f543fd87fa2fea010c03b00420b1a224c653152911166f882fd1be510f669386ef1a5110ee71988cf1c6910e669386f51a51016e162805b058d10de33a818b02e600140b844339ac61d9c6b044319a6a349c5798d28885f37c44278df2885b235455544299526033456680ca884b1f6447c4423859a2afc16443a7953a0dcc182c3d501a905be0b78a9481ab0ebc57d83a681a32a4c06a8abf01a10a9e115821e847b1454153422987b60eca107c231043107ae118821903cf06cc0d8816a83cb14542c641d9860a2a7a0ebca950bf20dda0e7c17f09050736017805902d5072e2f886e90db902ce43b887302d9025e47e8b5d11f1002e0e684230396073c0ef8c8703ae08a4107800b03b207940f38c6718aa31a460a81eb012e305c60a8c5718aa2f9c5f480b30aaa2a4a04bcbef1806025c60b8c570aea2fe204bcc1117fe303c6128c39012e3132107c20f183e08f406c8c34845308f406c82291872313c0058c688847329465741cd998232fc21181cd1961108e0ef8c8304b6098c127cca51959077e1278423043a313c0ef82291875108e632821d189231046318c5715b2315210ec1df186e30d40f581e183aa306a0efc1d5041e30820eac21d084610940ef81e1083e0752212c1dd17d9108e1fe8bfc883f2eec25e8bbc800f35bc0038d70883b36a40028daa883736dc3ec8db88827396449e8e5a88233a941e48ea6881b3b441cf8ece88173bc40df8ef2845f3be40048efa8453083c612822f07fa0794600420f8452102c0ee820e88170ff45ff41dd97ce0774549807717d1100615c816d0faa23e21ffc5f90eae1b821fecbf70a2e2fe21fdcc5518ae16ec2da817287f337ac6fe8dff1be237cc6f28aff1bb50fd6243856887e705cc0c6817087e31f5c16843ef8a5e121c24143ed8a12163c07c86de87cb2a5432a811301b605ca1f0c97d169e25fa1efc0eb01fa163a1eec89d1535044e54a8377022619521e8c315061a05c21e5ca950ec617cc1bb43c79c6638d446e8a9a878b2a7c5098b5f14350efe2068a9e8763152c3ae858c874b0f040a143a1952a043c08f8652873f28ac20d8a9e873b16441c481978b3a05ca0cac195032e05aa1cdca2712a228721ccca9d07820ea21cbc56f15250e5608a8175028d0e4e0cb806c871f0284051816a871b0dec1bc816a87172a6c4518b4f11490e262c880e70b1909b613682c6870f227c54d43858b6e16e45554383937626dc4da89b902e616c42d98aaa87033a3c4de8e9086ff236446f817286fb2404599890286ef194454a4375953a0ebc57e83a886db092c110436b925624d4555436994ca222c2a888f886c32574198435d89de15a215cc88b05710d6e3e8816c86b317d40b643578dee1bc455543558cb22c6c32b4353863614cc194435199ba33ca0facd2703ea34a21a7c61305390c1e2cf85a1060d0d0e2fb8342869b2c742cb434b953a0dbc1e983308693229c54d4345953a0dbc1ea833086872914145833993562d444d743338bae173a198c3a715390cbe521828b13550cb607280ed0b2506d675c81b51d750c7648b831c86572bb410c43298f9a2402193ce8f1d2227144e381728647383c71043219cc60644732430b9db60c2a18fc36f080d0c7629987cd12020c3e5b182d085d70bac772430b85d63b8a184c9b7136a2aaa152c6130bea0a92183ca4114762aaa182c41115d6101a180c3010b250c0e10d8ae9042d0c0658d859485ff26a45b489ac85f714b427242f98bbe05ca17bc19908190bd634685ce85d3293417442f38a7e299447f42f18cc21962177c6610cca2aaa176c843163e2102175cedf03763b82170c4b905c10ba62fc86d885a7221c16942e78b1a2cb42c742e18eba)) (q (ReplayFast.packedGroup 6 0xb9a160c2c11529045e54a865f0bde112203dc117089101be03d806e8b4b04d44d3458f8b4e169455543df8b1e0f7a1ddca9d07760ea22d9ce0b1c3e38ac2d9460592a21182301ca4501fd18064f4883c8bff091410b45fd8cbe05ca2c7c0ed01ca163a0f4cd270df234a20eac50f0db103660ea80d903d1179e6e78de48bcb335c0be8cd88bb738cc19e8e348bab093c13140bd952a075c2fc80bc8ba3335c33a8cd88b9f33fc68345cd952a17b423c81250dc5172e54a85ed0dc2049423c45c981d205ca237c46f0dc5171e69386fd1a510dfe719837f1c6911be07580e508dd171608280f508dd0f8e36f81170db103de1a480f7070d06a61f18a94834f069c0d4816a8b87066c0ce816a8b83335c3368cd8847b291c28a823d022e1b7a05ec0bd08f116ce26384d50992391c265825f0b6516fe28b832487bf0f7c23740ff8dd2159207dcc5718aa03ec07f81708b7b118c0b645bb82e60a043d088c48b7338742dbce2b1c7501be03784688b6b362c2b78d8c8b67133c739858b0b5b39ec2d5ce871d29162e209826705d61214127830b04c5162605f80d30b1d0db6118836c8b0f1bac0b945858c26185c0b645839a0e346a2c0c93b0a2a12e42c6457f8bda1ba4370412982520474370457d953a0eec1ba457b8b36142c2c945778aee2a722bcca9309f21d1423a457787b60cc22bac5f90a2a293436c455f8e76157a281ca9b09ee140a2b8c9e908c915be3cd8a9a8adb242c48c83088ad727a41ed88388ad30f0401e82c48acf05b429481ce8acb17c437045638a2e02042c645618e6a157e30a872c8aaf27a41e9883882072a7c21581d88203040c0808aa88aab14242cd85988a5b2a544f381d68a5712240e745298c3e18740b6448d95260e0c275848d08f9149e3c5879d08ed14961c4859101a613aa291c24504450f9641c883d02620f92290c61b0c3205b228fc5090de61b6a28ec5170b19146e088846c81f303a407c85928a331864199450395361e642694501952613d42cd828489ff05cc14487a3108513f62f0817289f7254c4aa816c89e7142437584e58dc62cf436f419592a61392086c16b032a0432275c9b9137605ca0edc50307dd05e60ed8a92807705e401d814489cb1e4423f445186ca11420d6ca9f0856101c0d781ad02d5138e54f8419034608721c9c17502f205c2041c08300e60e4a270c23509bf04440a044dd8066119a26dc54303c113664898a9a89af244c486891115260f0401e82c689ab38f47148e131c31134e54d890d070d134670b8e26892b37d4704448b9b963782105cdcb1bcd07b610581ec888f34b46a044379a5a351a219c3eb1a2d107e6818d16883b340c68e4315862a33ca11fc23f199d106e65a8cce882308fc664440d996a3322205c3fd0866350a1fec3f3083e34ba1f9c3eb083a34621f5c3eb083634121f5c315082233d218ac25d0816337a12ec23f04ba332a11fc251047e32da016c00f001a05fc025829300590c3618a885310b20c341f943e98cda060c21b42f58c3a25540c385f50bb20bd21a1c07d00e20d0a135c3eb07d1015e223805683ab075424a41e983aa31140f483fd18b909460ea825104d6311a0dac1b50819104e209848a899f3a2c74b44cd9cea3a02265ce751cfd13267258260898f38c472044c59c5e3902261ce2f1c7d13067078e22897f384471044bb9bda380225acdef1c01129e6f68e02894b37bc70144a383de375a003cd4d000d12866a78006893f349469c449d9a4a34ea24dccfb1a1d002e0058cea8933002c6744495988a09420eac49503aa307224acc19186508be774822e84c73b9c117425b9dd23bb2127cee71dd9027e04f8cd2840b027c668400b813e002c66a41df840a32e204fc495049e098c12d809f03be321224ac205197912461028cba845f3bac11742eb9dba0baa206cecd0819122e765840c889f3b2422744859d8e113a0dacea30369104e75081b484cf3a7c13342659d3a0992130ce5704c1097e72a825e8643394c19084131cb90c861908e6683df36640f742579b2e095a129cd9504a507b66c881ec800f357c00342439aba090a109cd5b0425082e6ab820a886734ac20fcd15083b340420dccf10823336c205ccc704bb08fc659425198b607a211fc3fd081609741288c7d18b208fa205cca5194d0ff6621826b983230ba0eecbad03b909a65d581dc845f09a4117840b1ded08be1178efe84d309ac134840b1de909a61178efc836b06d475b84111d5906d60da8ec084cf099c75a84111d55099e0da8ebe84cb099475984111d5109960da8ebc84c309842098e6084c30c84735425f84be104c72f425f864239a20f7c25f04c207bc6d34261883a36d212fc41b1b85095e12b825f03de369212fc41d1b65095e20d8dc084a7094c12b81ef1b45095e20e8db084a7106c6df41ed83da094c0f78da084a710746d741ed883636f2003c1ed000e10cc6b64007800e35ea121c269048610cc6b54243800e35e2109c267042610cc6b44213800e35da105c265041610cc6b3420b800e35d2102c20504c2027c6408256840b329465541e983d2097c129824318fd07a66528ca883bb084c1fe81dd041607a4102841e89073abc4f48eb0890339447278913153509c654f842704e110b654f842b04e10eae54e8a67075504360c3812102190f1e7198e35078e) (q (ReplayFast.packedGroup 6 0x21e454d47898bc61e644bb85af96ca25e22d4c5a90b5e05ca071c0e3021605b23c3c9e907a626ba3c2c7670eb20c0a3c1c5150c51151e54f89510491150e2a1854702d905ee0bd817715511e0627781e08eff38ac7438e3b04be1b22195c32b04351b4e05986d28013292c0044183822a060c0a3477d952a12e435d45238326148a268c767048a1b7a21dce371c7210ec71284d08ef708b41c782188ef3073c02143498f2e0d2232ac65515251aee54a876303ad195627a859b072d194651384eb0caa1aec2ef86508b4f24ec2d3477190ea1dc23bbc881126623e21cac22b07291dd669381fd1a511dce10c8ad3043d1dc65138248893f2a7c20c840e893b127c24e8d271a52347c5798d128edf10fc1c6840681db11cc07684748d4708b42dac19f0445055e4bc815712f9092654f8249168e112a28fc51f08862a7228fca650431132e62081c901b109864c4830909d6263c28f425784c2095a129c2610995084e1098252840b081467244cd813e339a12bc6a3099907be12b85b503de37623b6c2571ba91d4612b8dd2835327b40d4473181161cc238bc79f0e2d1a2e045868a8097026c025464d8c9a2a72302c605153d19ce3398a9e8b3f14c43a8859f0b21136e34784f109b5137614d84dc87a3214c1e88859090513a634384e90a0a07820cac87303291106220839f13fe0efa20dc26908351dae488853311fd1da6204876188862a723afc30907061d04142474f9486112a3a5ca47081101860308aa88e930dc41b9816a8e8b0b74339454194860a32052c90106fa086c2a080a515251d0e54e827d0e7b0ee41d4425f9c8e097a39cc4b906ed119e02684668e6313ac2f0897a8e5f176423142fb89de0bea23dc66308f50ff605380a902d50c4e1fe84ca86230c441898aa8862b097418a83510bca330a391c91115351c8648888fe8d4b1f543eb871886431a9472283208e3f2a4c1428b15072d17f633185fc8e331a6434b816c862737c41898df28e2f13ec3c58476862337cc6f883108e2337c457f8df28e1b21e454d470b812e2a6a1adc7d306b501460288a94881f2a7c10e8b01081d1c2649b8707897220f2362c6c515291bde49b858c8293052456181468b17162c2a08c1701b2310432b809d185609422c5ca93185a153c60b858a89db14e427686870ded1c1654d887908b11c0e689843d1a3634c2380ca93185a162a2d6c6a30b591bfe4818b2f11f118863108a9a81972a4c01e823501951bf654a85ef13ce11245a0847a8df721fc441816c8def220c28981e08873349c69484390dfe2aaa37ac00d053600cc37744319a6e10c46898d1a842f087c56782168de7254427589ae8ddf05ac1c784668c2f12dc30b86ed890e073a373c1e90b8e05ca369c91111f5052e088814a8d03349c3408d28831308c40a14185830a062455446d1810211a202dc33f1551008602d802102e11b3671d8e951c8e3a1c12f86c98d4639ea136c4d904d91b161ed81688aa3154c2a8816c8d87046c4bb46bf83222aaa35ec9b1167626aa35dca2712a21ada0bcc73709f211d203bc07702f11ab61e086ac8d6f25ec59a89808d6b1a6c359ca45143d1ac6001833702e11ab601e814084db0a5413646ab9452287a200c1fb125e1f5c20041ff93ce07fa15dca9309260aea067cddb1bf237ec2178dc7091500a60668029019d09d654f81ab04e9062e66b8cd90306062c0b84085868e021419241978b36065a354c1410072050a321c591164e1652318c7cd122e23f2078c4b90b2103be07780f1155116ce4eb84650529162e06c82510c623102264c9370a9623e2241c18f02e50d2654d834908e1120624184810c8637fc7068df90b651246241858a87fb1204264426589060992190c481064109a6134849083db16d40f642538b6a094a0eec26903ba0ff46a342578b6a095a251c5b509450816134820483bf09a40ef423f83ba09a411f409f84d2027a219c26903ba10ca1f9c26903ba0fca208c1dd04d21042205c26903ba102a353c1dd04d20ff46a0431584d2077418a425d84d2077412e425184d2077412840d984d2077406c43eb84d207741f58d1c8937002c24d44138906104a0dac4830369099e2418266899b190c26644cb8c86132a12fc48104bd09862408e4d04c11a963218e708d47190c739453b8a6e14ec0b6468b811a12ac1ce46818e0a1c0c0b9467f82e613ac3d189ac8cfb08c40a0467b93d20cc2339ca450c0b289c302430d9be20c346f9462192221882333c4b913ce20e2330cd27040234a232dca9f0d36291c22e4659845a086217bca9f08560bda32bcc570b46315232ac95109d625fa329c245043d19463cb81728c9b0f04325c3a916121192323c4d91201191654e83c10759126636d8b430db107563ac869903a9002e134849900161794661400b840a002a321ce6d12ae39ba134cc79023631ea0eec2690086077231ec5450a1e078231cc3d3076518d62298cb087db2a542f6866d08f10a8e28483ed0db212cc151436d813a0db2318cc5701e631522d2c5a5135d18ae2a2854902d9012e02580318062119a314c59301761632313c59f0b422aaa312c59b0a12165a311ca9b0f36188627c838686932c8c1a44613827604dc238461182e612b41ce460f8b3614242c9460d8a1e0bea305c24b060518264928a9a8c0f00d423345a78a2a) (ReplayFast.packedGroup 6 0x12941918dc71c4a373c25f8de50bb60f4424048a98eea07a4248ce25061a1ac46fe84c30e160c4c70e84cf1c561242453c3511a112296620865707d5228e1a8841e91430dc469883510cc2062a44fce331c6a176c24145978a12165a44ecdd11bc9120e46f8482913712ac224489989d626b244bc22b029107f60fe8895800a1b9a366cde509010dc6684837089231b3424843ff87fe2a521b8cd130e06346c1b848939a8a084a446c3511a12346a219cc2b1526310432b8432859b108420a83be846f08dc0df42cb859a2b0c165440b881607b22d5c4cf0d9216ac24848878882260221dce1b1c52384c21d472f8bee1cba442c04901361372437c54302da12cc0e7423b84760d040df446f8dd611ba0ddc8d70375047608e89b083ef2194437411383ee2a540b984ab02250f7609b83dc844b0904112821e87171a641c548838ece085a436cb3d10d921fe0b984eb023e0f8243dc937120121be43688688187030c142478183421a6c1158218889f244423a438b8a261e02185c28109ea0e2a0dac1b5089e0c2a2e5c5db02e20cde71983371c6917260d1885a87ff172c1ff85a50b921b62436c08d0122217a434c60f0c21219e04686108d6338cc71a85db0d620dfa432c08b011e217a306c4ef0c191fc63cb87f088ef1e443d484768ef32a5433686fc826b04d43bc48638cda19d40b945978122023c0cb8597163a183a0fecd2703fa34a2430c1970d1612ac594859690bf13ac4d883390f4621762f8817290b70444236480b832e0a12199c5f1067104962fb833280f7049403d460988fa010c100860905091d063a387411555171609c85c502e50d4e49b8352900b21e429a893712011afe35f8aa889ff0a2427f4779907e2c744214227844e090410f452b896614aa2eac66d02851216435892f12010c2e175830b0ba90b2625b8778818303042b44061890a0c2a02ec2c505920174030478b922221ac299893312011c0643589330ed507260e48700897f1e2c40584be862b20140e4831489031e2c40584808923202c24844958f1612520eec1c9100a0772260c78b09810c8e3c58322847f072411f44338392201421943f3839220141f9441183921042205c1c9100a102a353c1c9100a1a9a06cc1c901b10d46402835087d720140e483ea8937201424d400b900a002c67d8d1085d7202c175430b90160c2a42cc78b1c15213e4028cf8906f201467b470b8f16383231fc0430c7e0502119c23302ee051a24bc91f092e11d222bc4f90e6e115c061847488af1cdc22b870b08f920ce1a68592906324ec2598838904f1eb44d848258bde26ec3e545878dd2161a016c03500591c2e02186098c120b121d8c1f51a2509c64bd88990c7906a613881a9042a2a741e980d486e334cc67f841e84e30dc454e41a983520dc454e41a98a9a0854108809d014606a413883b110ea2a6a1d8c21509921f643264271926e09c40c3870b0ff60e9c54a84b90a1e0ec20d4c9370e3a29943948271030e0e9c06a8a95035212e41d88389101e0f9240fc4b907120f9240ec805039210442f28350886f10dc1094811926e1e72078c93701e1203e28787fa86e30dcc1b8838e8f7b0e243de480d9bb61c42405ced7149e3b62404cd21086109fe294875d0e5908061428b1704fd07f610081fd02e1201e0cf849e900b33b40d08cee90072a741e083a89003255c1ba47ff8d923a1a3fdc7d50fae05b23fbc091011a13aa3f8c9b91301111e22381ec8fdb14f43eb86168fd726e435b47e9848e08c404e843f04451f9e08d897a8fcb0f0c232425d8392310432b825c84a3072412887008f57342468d87aa8d1f1d446f4468d8d1a1a3c0b647e38bf216944f347e186c6127a238ca9b07ba2d7423847df953a10fc3e842518cae09423eeca9d06c610fc2be47db830205b23e8c3c108c903be07781010b211c3e11c870f0ee51f2e4d68b53135d15d63b185748f9308ac0cf8218872f0e5c142871f008608e40a04483866e236424147c7896e14f429546819bfa0fe46f88df30f5e373c42986810f8b084c6988d4487a30f446f946f18de211aa3e1c11b02810b6616c82d70591133633684488427133410941ed899a07b2121c4cd0485128626684a0800f133400347c18bc2065a241c48302e11efe1dc8a9c8c030f4c30045e98bd2118c08f865c8f7b24dc1f247bb887e17fa3dcc879153516b6115852289ff0a3c25684fe863b24dc18e4461953e28b44378460897f373c6f583f9094a383425f8e1d098638ac1898e3b099e097c2d684908f6f00f433e47b5834a0c64040806c8b9f34d4218843d0b9d11ee54a84af08f51ece1e183b907c11ec654e83c1075117fe3298acf0bfd17362e68b2b0b9517ce3ab871902da17cc37147af9be221646f947ab83ea34c23d3c3c3077225da2c0c7630b0106fe20b81be8f431f5c25b88388f3f269c5b289a88f3b24343e6837c8f3718ac0b687d312011e5611c87728f272434194455389b224342b440af94ca01c403585530801015e02b80ae8f1f14442c64349953623241a44695953a0f041ba469394ca1ad2194c92f0651197e349869502d917762ee86e90cbe11aa02dc34100b51dde2fb84628a9315243bb46559526195458a8500899b354c11c8d50813f133404f878d1999027e04f8ce48f1b335c66c8cc515ce330a3c5ce071c0a)))) (q (q (ReplayFast.packedGroup 6 0xb9c2c482d91bb60d8c73b837b06f23a6c68981c9153a11141e080030f9e0b541bd837912ae059c0ad8145006a00f41c68a93034a1d5c115847d0446225c2a6811b0972116435486a50e521dda0e4cdc71962077c04f800b19fe342c24e8d1f0bca331466688bf0b9e128c76283811d060f041ca847d18820364458870b083e090c3a88e131c86062e6f484a506460f4424881e9086d000e3e78a9d05aa11141bd837913d2000c54a8757033208ac22d877d0972187439386a880071f3c54e82d505ce11142c482d906c6255c67f8e9b13d2390c6e38cb103be027c6858d131a3e330c66685cb081a1f4c2e78a951a0e346c45082430ea2002c24e84a31bb617e44648e251d8a39dc1c08e831c260f440e485db066e062c19e83510006107c45e41c99bb6371c65881df013e342c6898d1f152a17e43ab8cc3199a002c24e86a50faa072420685b91be61ebc40b881503ae26b4294872707de13aa407c18b117d1aa640786f68b972a541288c2d0efa1b2430e87fa83932a540e485290ef90b661e089e907b620bc16c8035071a060454a875703ae18743fd445b87fa116a2c4c2e70f5a2a74222895705aa27a4526871710ca17e42fb8a9507b616243fd818107160e344428a9288fb067c115847c8b1324ec28a8759118a0a042c488b288fb0ff446b433d84562a542fc8757078238cc71a85cb067a045435480bd018e1edc02187270e2611f22dccd131cee1f4c68385cf1a36128c45084bb04860c8c3a884c31bd20c4c6fe85b911b911163e78a9d0fb20f041d442e78fb21f3c32642d58fb22a7474d89e90f9e1f240cf822b0c9a1ec43b988e112ae0de41bd83630ece0e3c73b8a9318562344721853505aa1f2429a88e10ece08ac0cf8773121d0b5648d8e251b8e32c40ef809f19fe342c47d8ccd0456067c3b98c4101b210343e98d071a4210c438582430ea2002c24e8d3d05d6224c6e78deb094a0fe426087c90a6a23843b38ec505aa3b146e38cb103be027c67f8d0b11f63334115819f0ee6310406c840d0fa6341c69084310e16090c3a8800b093a34f417588931b9e37ac25283f909821f2429a88e10ece0e0474189e90bee243c71284451bb62d642cb88c91bca184424089bb1be620544d642d587023a0c17383db05aa1112173cddb16b21fec6f2850f09022454173491b93d229145ac81f6922b205c6f944458cae0e046208e8313d20f6c2228a950902082c0f680f1119217040cb490f92661f2a2bfc6e3165615fa334c6690cd62aaa483c23111ad241606c840c918337f43f448bd8dce10da450c8c1114234c41a880051179040662b810118a9169e25c87630b4d23ee09e88e0909f254434947cf887e2a7238bca4d0f5a1e7a385ccff1a0e10744604537846a071435641ed99fe0fcc22383b103d90e2e29b838a8d0f1a1c66b452f84de0efa295c7cf0a5e14aa37ac07900fe1c5a250c011001e1bd20f7c4a103dd001e00381ee8947128425142eb800e128a12dc2eb04b5093e175824e89831c2c26048378e16387a3f4c70b1c390816102884e813f027c42742439a96090a3e9cce3106d18263048a9286a7245c1a9476f8ede2a7a166c2cd153d11de4a984768c7f06ac3f44497892e2a4a1e4c3c90c7d1f1e3e987c68e631f4454e408f811e1cc23b8c771153d13c643b84f08d0b2554342470f83421c3a100c20115251ed604c87b48a331a5c4aa85f70a31015625e8054887710ec54d47ab8f560dc2071c0b501c5144e34c85130eae0ba22d4c4ab0b2103ee62b8c550b5203ea478c41904391a9e549838309d613d410041ed8d4e07b2477c73f0e660c2246cca4d0eae2362476c6830e5923ae08d814890c334c421b444d850213ac22681728427023443041dd83ba084a0bcc17915251f2e28a8a4d0c1e164c31484eb0f9626c42f887a5032d239e470811902aa225a471c0b102d92386115819f043d23767418e77070216aa46dc35108391d7e3af8a92889b1e943cb844c91b317e424c45b98e1616e412f48599bf621621a3c43d1a6102061a38080805b02a401648d78496088a26dc50f09b5235627980ff02e5031e06380bb089116a600285a891a7085c11080a303cd04d63d18135136123466158a931962310432b8314919f26e43d189b091971a2c0b944fd89fa0f82464c093011a024433f402380460332190c155044506d67158321098e135473c831304be3a1426781b4915b28fc31348579be2215c6f9472f807a08c445682168d0b1a1439748c78f52199a461c4ad0c85030e06184748997132c128836d185522c66588a95198a17944584711871e083a067c8590e22033a460c37103ea34c219dc751097d0cd67198e35066a0cec55446cd9bb610bc3664807900e2a7a09eccc502ce330a09ac13d0269120e6a4824287bf23ac1ef433d867a120a1a6c869032e0d3245fcce1106d22f62e886e681030c64040468787d23362278c4f10d0d22ee6fc8858917300f40c443ef8a0a0fba45bc90d0aa2080a45ac1f309d522ce256883a916310341a848af834606940b541c98c1a0722456c15502851a1e343863c830b38cc71a85cb06760cd40c2408181020c92364c6990c19099670984be836b1b247498e8704ca3a5413381b4915717c44dd85e10dd211aa1e8cde9094a0c8c6e38e251b9e12fc6f28e331c6a120446f8df11bd2) (ReplayFast.packedGroup 6 0x17e451386730a8e25443cf81a10d3e1a743c08a5914be26bc10f835b0a9e1d9c480892d04c11a0654e86810c9a1f64371829905360f0401e86d48dc72a4c488817a8dab1384368c5c30ef51b2e11585c30ee51ace25c86f68d032a740018a9f14ca1164549877112b625642a882030aa61f6426445c19b8e376c24187511bd20f44252889306461eac24885c106a1191e69a85cf0cc2203a12dc5090dc508be12d822e89bf079c26f4621922214cc2424609922205ea2e5c675089111163ab8683088916f649d87ca8a5f14bc28d45b98a1e16322c4c767054d15fe3d6893b0ccd0fee3ae861d0a52150c3c742138116084a132c76d04c90b0e6898c2b04a210341a8841f152610dc1fd81dc80071f3c001890d0f9a0b0c49b879c8a5f04440a7814689bf027448343fb83d20fea26dc5f90a521f1c27d816d0e32118c115811b028e0f0224aca950eba24dc3de445b8eda37a2222c5ed0dd215fa21dc26f0da1013e0278a9484c3098418484ab0cde1122218c3091556272c4be43ff952a1d5c30f84b103ad0d3629485bc8097012c3da816a8013298c49c8008836b2a5429481b4868302243078939125a098219fc4eb09f626ba19bca27109d0bde54988ef0d4d0b9e13e82af09bd0b0e3e4805f8a9e017a105c7c915a623820bdc53310f5019e1cf8a27081d017e49b8900809f14a40b684b70eae075a001c20b0f9e2a741e0823b007a05ec00182e705ee0e8c14d84e1028a09f40318073034a09bc2a589370992191c53280cb0586101c166804f00be019c55442f7841605ec0018a9d0aa60df449b42e782f6000c488837d126d0b6634185870d810b563ac84b90bf214a432e86bb02fa051402182c90ace1c643bb822b11d5098e2e98462841705ec0018a93122224dc1be41c1834607020dcc1a5081e07140dc41c18222103c0dcc1c10281062e3a8818a836b2a540ec8103149e1d5c0eb85f9017a12dc27d871907fd05ee0018a9d07821f3c0bd803d031206e40da417b80061f3c549891102f624dc48041b986f20dec19b41b5846227a43d8869505360a640f588d30a9e02743b38155152a24dc25c80f10e120e2441c80d3026205cc43185ed089105ee2a787c88063290c413400385aa00c44ab800314721a4c16a8031080a2a741b18e7716120dec1bc8957000628e474d8dc713d21f3c65881df013e002c69e8711152630ac27c891104a2106c0bd8e25036a1f3c54e800305aa255c1bc8b0906f600c42028711152613e451c83c113d21f543eb865f03722d6454987d9148a17e450f89af0f3e296452f88290706190c3ca8608836b2a541ed85e51bb622fc68682e7093a348421882eb09061d446f484a50e222a4c3ea87d70cbe06e454a8d3d07023a0c21e8a45098e219450f8a5914be390c0da8df310ae20543af89b0836b37f426081b50ca608e440541b5996230ac128841b152a179445f88b11a260dc42228893088e373c245820b10b2125441b843b0369093e1278262837323dc359417b8e222a4c4f4834c819317e438b403180621f6454e8a9300060b642a9854b0406032439486848193136c3fd40c1886e0f42018c17b05b22a7416a837b000628e43ec83c10f9e13e439b81b9007a15a406080c90c421ab40a1879102361f5c34686c10a6e0bdc137803102b22a5417a87fb0d9607c20dcc2d900061f6454e83c1122214fc22b873709f20b545848957147227a434184c70b1105ee54e82d506f60de41e087cf08b62a542dc8a9d13d20b544ab8b0908b62a54263800305b20f64341837b14721f641e087cf09f21cdc29f89110b12115c01e856901820d04064833f0d5a050c0ac817b09ba105421081b90a5d16e6549803d071e06240aa86a28b13161c36085e10bb205cc27487fa898f21b4464446f89f2161c11587c30d81116e00182d90d062a7416a8a390fb21d5c2fc8589153a0b542fc875700061a0c1bd837914721f641e089e909f2244422d803d0c4204e42378791098d1626549855308de1f641e0803d0bf21d5c1bd837913d21edc08d8277032a131e0c4815b10c611e42248529097a0604377445b922214fc001873709f22a7416a8b090bf20bd4341895714721f641e089e908ae1fec46484e90b0e05cc2f086c085b33b1454e82d500063a6c3e7845b0f9e2a7416a837906f60cdc54982d888b72a5426a8a9308b60914470445b952a0f6c6ed8b0906f21f641e08dc713d20d34712845b007a030426344d586f60de41e0803d071e131e0f5818902b2128222dcd3d087a32c40ef809f198a333454a85e5117e34346898d1f1a6a120c3a8800b093a0bac6f484a506c639dc1bd837905ce1c0c68d88930d02373c2608de5088a111c2458859106e38ac26384d504a62374721825e888b2a542f28cc5196211f4219434d89da1c5c19ec5f70ff50cde0cf871085b31f3c16c816711c10b663e78a9d13d2000c16a895716120d8c1bc837b05b224445ac82030bf223243e488e107fa1d9c078886903ee12e42f089bb149628fc22483e10cd6058431342e786f60de468488d107fa1f2216cc54f0f910b563e787d90f61000e16a844512ae000c513869280072a7422282e705aa27a43e7800305b20dec1bc89570b5a11f42a6838f15261d6449b86c90d4a11640fb87fb0e521b5436b87771192174c1a642d9953a111400187cf05aa)) (q (ReplayFast.packedGroup 6 0x37a442987510dce01a6698824280bb017403480c71539061646482d8830726c459e89ac80d301744f480690f9e095202ec05d153905de1e88775086d05d604585e105b1038e549848f0b3a11ca02ec3c100b901963ac886880c7090c19d405d80c6038c0c1800310ea21dc439886b1c860f540df83811cee0f6c6ed89e900d2344c74d8175152605dc4ab837906f606140df89e900c60f5468980690306000c73b83811c86038c0ba817712ae131c1d18a930a7e2d7443a887907b228e439b84f902f2115c16c804302360b14119814100ca01740db82cc830b131c29f81c908fa1d5c29480f1032e0b5425c86a50bd21fea0bbca930a7e3a6c435887516ba0ea414c817702f2010c0e081b904f905de67f8dc71962077c04f800b0bca30ac128841b117e343424e8d1f0b9e128c76283db1bb60f54741839502ee384c46887ab083e090c0c541778456067c297847c82eb038c0c1800310ea018c43c83d9047600f40a2817702ea0e8c02e819f059905d6094811107520a640c7827c81c7018c1ed8183000621ac71288751d8a2d7443b88731c860f540df887913d201a46898e9b01c605d41bc837b007a05140aa822682eb0ea411a812905ce0a64088818e81c72a4c615853f04a207b466288b102ea255c26380e30d0628e439b84f902f2125c247846e81c7255c263837b06f217946588c2b04a2106c45f8d130f562a4c29f83811cee3a0c67f8759126e195c23e842f1bb630ac128841b117e344c0ef809f1a1a347c2e7800b093a090c0f784bb1526310443482c303d21db42058de91ba2038a0bac5e5196230ac128841b117e077c04f8d0d1a3e173c74d83a91962077c04f800b0bca106c45f8d0d093a0f6c2178ec51cee376c1ec83d5055e0ab40a2823702b605d40a78185116217243d5827d048606940dc81ef043a33fc25d8e13083e0c8c261831311ba097c71d8e2b0fd237f46f4876d086e349c11581bd0281089e1c786a283db056c26d41bf83060d8c20c800310f221d410e84e3034a1d0a0dac9550bee26ba0c7c231117206cc1c7832083072a7c43a8a9f148a27a4034869b0c0901a6031806907aa2a72055c4b3039e156c3214069815601a421f8a9c80d302ac0cf80631a263a0c001838110f221d44358ec51c4a0b3469e85e51962132c20d88bf03be027c6868d1f0b9e120c47d840d06a21eac449876d11ce39dc470815500d2067c113822b0ee6002c24e81ef153a3a6c0c783db074a0f040c18e431bb637446f48de507f2129426084811be20c4415a81be831f2a741e0872f09aa06c40d9827d0751036e6fe84c081572a7c5228875153a02ac22183848157018c54f8875153a0f6c0ca867312a202ac34f869d05ba1e043b3824b0ff6153c49b84b301b5060e6158a93188210cc32b810a829314d42cb410b888e10f40f640e7885e371a071cdfd09821b3206dc149107a034c32140ab800619cc54f81a1144e25441248443054d018e0318a9d0156031e21f8875153d02ae54a89eb0156031c031869707fe02ca055c0ab152a27ac3be40ab818e06840558767054d02ae06383410156018a05bc799102502ae54e887301c621d454f810b016602ac10580b1016e21ac43c81a1152a27ac1e080db10020dd41bc837b0e222a4c19240db953a0f041c08cb103be330c6668b5d10ea2a7c1058c4101b210343e98d13013e343468f85cf0016127469e848303de2a542fc844910d63a6c741870903061bdc49b80db01ce20e40a487a312ae05cc43183a9031e390c0a282af0a39060e0d080f10ee61c3c118847282931bdc28486cf10bd031e54e8a95068217e44f580c70eae018c43b88730a5211e405e81d710ea2a7c5ae8879009e12dc0c183c10a5227ac2fc89570eee046c08f84c70cfe04a4549853f09ea0e5c0918148830710fc0da414981ce17ca094c2350d59046654a85f9017a1b6409486e0818f2a7403183e710f22a541a089eb087e1f2410588e10ece15d41e0854f018e200434a837906f60e3c5498324818f0f0454a822b087e23843b385f9041612e422481831962077c6618ccd1a26027c62080d9081a1f4c6868d1f04c2002c24e8d3d090607bc2ba87c910f23a0c43a854f126e3b1407883891d36031c72183270b4a24dc3b38a950bf212e4224819f04561f3415e84ff0e12025c093807b0cda1ff43f986e10292293c4cc8119110d169628e83631cee384c2e0451d9d8a34f44038e771c261702192c9eb05c624dc0fb8a4f05be12e428e83248847083c0d881b304d504a6074812887cf018c43a8a9e8797171c330868686b72a543ab854b09720f2c354849486830d041ad843f15390d6e1ad8b0915390d6e1a08063084e21d443c81d88683018c43a8a9e84c3173c13085d1117d09ae54e827d0f61098669a88950c8d09663ec864c80c72a740318003153e110c522838480c7000c54f80630d3619ca094c9af0b4a04a40b9406380c62a4c340800312222a7c5228a950bf227a451386730a8e25443cf81a10f02296452f89af0a9e08ac15387730ece0d0448d86f3120212ac49684490cde0c22031c003153e018c34d867284ab2a7c34d867280c72a741188261078200f40a180630d02000c54f89e90ce606843c0821f0ee6028c034804704aa1b5412c829904d6108c1f382d684c308c4001868113d2243454f8a45152a) (q (ReplayFast.packedGroup 6 0x2bec1d7817f03c600ac0b48013005e00ac10b801f015a015c02a41e3823a299454e8a6704fa0094115821e821f2a5425b89e710720a541e0810e835b1d9c28a858c834f2a740af82950fae1eb44f488308327047454e815f052a299c3eb87ad032604745328a67153a057c14a8a5914be03f43eb87ad125e290c30584b31062073c420864313be04fc2ac82011525064e06a89e91061057e08e8a9d14ce1f5c3d6892f096615ac398411d81fa01c40358400821f20e442281cf05fa0b1a07ec07900e218aa05aca430b4a2d1422e40af80f201c431580fd015e02d44f38a950496220408e8a93013a1f5c0fd8a67060502d63eb8549016a220408e8a9301fa02bc533809d021e0274305410f952a12dc2968767060504162fd85f90d8902d6440892f153a03f4057811d152602743eb87ad148602d405881fb0652211453387ef0fea04143d6883902be182c54a4105821e027428688c5020a078c116821a821f2544087828882bf17e415b857c823b245c29e832881fb02bc3eb87ad125e290c440817f00f201ac03885490c560c743cd84b314be29645338a9312122a7407e811d13d2279c4ef8a950556064c16d829f034e1454462858d0ece1d541148217155606840af86dc8327210414481ad032617fa08ec4b30f5a20c442287ef0fea0a2454e87ad14862544087857d06be047415b41ad8be206b2155c9df13d224bc521867b06c2080628a858d0ece1d5410b8aab03421014510828c835b0d5c28a858d0dba1d9c0d08216834f069c2ff410f937626cc087897c81fb0dd428580fd0b29055e0ab8a69021a2a4c3e681ad016f247c24989d3016d06b61fc822b07822a7c1d783a905ce0aac14d8299063206b402e4165953e0d8c21f880682af1f342644127949e109c2fb8338821b1ff40868a9307f22a7c1b1843f093e0fe40cf8a9e821b212c424884d152614d43e6853f0f32178452e82f7021a055c1b58981145e0afc093848904020a242e980b31021049e3cc8849152614d429f884d0bc2297417b810d13020e7c1b587cd1096055c53483f9153e247c15880ed02ca2244144840f06fa043c1b7812684032a4c27a85b10401049e41085d0821b2a4c086849302ca1f34549891f016e06543cc853f07f21cec15d835101da1484144812705860e7c448895708b229a4207410d92ae212454985350a7e21342f08a5d05ee29a42f985e90f9a247c1fc8a9f10f20df441183170632255c3cc819900ce25dc36184d301ee13bc14484fb023e05fc08686fc8bd317a440145f392ae17845348a9307f20f0440181030be517a62f480d48beb293c213879e8be70ebc2f4c2ab00b917863e684c88a6b14fc53189350c610dae399873f10921e644778535057d059654983f9033e2a7a0abc7991526247c0ab897907c228cc17b816506d510c62648a630c4d0dae218836b14c623f22dac22b0b69174640d89ac8b8f2a741ea836f075d14d6517898089632a741b98330853b2a5425c89e7053903ae08280eb0db508160b684b10acd077e1028cd7013e077c6588ae519b102b6549853501590d36038834c85cf2bec173426184c22a7a0bac09302e906de0db8a9c8b831f4454e41bf852a06fa2d7c3c1153909ee30e827a88af222c22b43e787ce2a721c5c871071516963a78a9e89c300f4270455b89d605cc3d286bc8683139c1a0451d95261cec0614507939a189a0f4c1e9152513fe5b3845c89c71f641e144db8fb21efc1d444d58fb2200a265c10911c5117e3488a2908bd0b1e02182c682df170c153401f82de007c0b444c98a9624dc04b40f38b1a03cc2cc44a7878222e224bca9f14ca08ee440823b16ce196a247ca9d06f60352246ca9d07720d8c1d443f994ca0fe2004c75913c60022240c5e3145225fa099c133027620ea239c7d902f50f0e54e83c3075111be1bc837b080a1c4222bc69f0c79111e54f8689148a0a3213dc6a104f50d1e1a3870a886b1fec264442f8d221aaa145c28b02da0ae423f43f990ea11621f3c3db052a19121e2c75b05210ef63ac8498869b17d41a64085885602121dbca9d087e1ec2110c38f044108761348a95198a333410e43b39a0e34842e7422184620882064c9e701910a1654984f912220a121d8c7630a6612e437b43a389d607042568590872f2a741e78395876e11921c2c3cf08c90dd649d850b11890d46549891f06b90d0628381e0833b067432c433b8406240c19bc7d50aa107761288269199a22fc20683510e1633fc1f981dd076210da193c3c10c7103ee3ba80fa864b0f041d943218a960c820c5c18b052908a63b3822886431d6447642bd8f2e1faa0c5c321057a062a190c43f07b61f4217cc875066d0b5619184c2858b13bc38f41bd886a06f20dbc37b036d0b0e2ef89bb07c10af614a8a6907b61f4215ac4f705b10ab62fe865c84c322bc47842499472092212ac4eb12fe1fc417c424993a61e2211dca9f0d361d2a093c5df12ee049c32042378b5e1e9a119c9370ff6025a114c5fb0c9205a2113c38d076508762f288be83db3a6c13341e9891a0e0c27a871e834b069403641e58a2a0a043d28a4d118907263fd852102da121c43741c1936a26dc45a41bf878208a20dec3bd047506e63ac81e4831f10fc04e818e836f0f6c198418f84961a8a0c5ca9f12a20f12063cddb0976129c6f88df30f5e) (ReplayFast.packedGroup 6 0x14fc3cc822b0e2a050435387e6856f0adc54e42b1998a2a5465882b085fb277c31342f785f22a6a174c2950fbd0ade1ed82950b8107762a6809d15262a74054802b014e0e3454f8a651536076e43a87208383255c2fd8391135504fe3dc813e82f3183c0bbc4eb0305057e5498657185607740e2817907920ada09fc76b153504060af8a9e805704040158a95027e1f64333413f842a0ea454e83c0824326ec2f782fe8203085434a402b842a00ac54e83db01a9031e27581c10b5101165228759057e26ca015c02b042a15340228a9a81831d64354404594ca135404b402b808a30b41288269013e002c10d801b152606a41c08e83013a310472180a31d362a746ed8e77042a08442a68a9f1d8a103c17480d513d20f641e782f71b8e031c17b8211042a086c73b801b008a2a4c051809d185a06a47418e4305d2035454e83cf07b2103c7628a9f18823a6c0bb840704de048410885fb0036011454980a3153e085410d8e771d3630b4721809d188206a47418ec5081e153412882e9153a03541ec83cf13d20bdc0bb840704de11b408d8187153606540b688791b8e0e7c134809f00160e041048d130eb200242f885f9058e0fbc2788281198a08740b984eb19fe34343cb86c30f4e105420b83b31a0e1274271852f0202128c68d884300be274440e802b083e090c3a8813f1bb6076c0b988511c2610e406040c78bea101c54d8e1304de06540c3816d018e2a7c203812104dd031e68987590a1e13c43598cff198a087420a84171a160ecc6838101093a128c68d881d068e031c20f824306461d446f483d1115210da0bbcdc704a209a404f800b0702376c21584210bee344c2f885f9198a0874686849d1a3e173c2518a9b032a05b42788cff082e341c0808d1b103a00ac20f82430ea2031c6f48e13064605dc24842f78422085417480d513d22a7c3e682f7108617d43fc85f700be02cc54d42f7880e2a6c43c879c85d32a7425987d70ad60352173c2db137226ec03240ab9376027405182150422153416d82e7096602ac32187290aba23f2173c2e701662a6a173c05f12222a6a16dca9f030e25541378127080d0afe4dc82da808b0854106854d0412011406a8759153a27a41ea82bf0bee25544d688c905b50afe15f8a9a85b726ec4344045953a0854108820d0a9a082405482db14ca035402284d511f10b6e54d80d5153e27a415f81870bee09bc16d404587aa27a4522879f0bee25440c183c514ca1a6c15c80450fae1d342b688fc85b717d420342bf92220afc54e887701661fec259856a857f1354052404594ca0ae444588890fae15ac47e84cb12160112017c4ad005d0a0604684ad039a20ea082c933152a1d742bf86b309721f5c3ea851107f60a740b6404591de1cb2020c041008a051a00dc92f1536041404e8a93122221ac00d8215041a082405287d90f61041654d886b057e15343ac8515126618a41408a4d118a1eb2028c5f900a2041205fc0bf10850b2e4a888ce859305cc2c3850d0dc90b1e39286a5012d0afe3d68a4d057e2a4c00d821501aa27a40d485f10f3d00760bf801d09f60f0c4bf42bf8036085454d84d50c41098e21681218242146a11dc5eb04c5006e54e823b06de255c10682bf06f20dec1c7801b1526153449987590a2a29340dc860f0f9618a40b484eb0bf60ce211dca9f14ca08ec54f401b953a02a4053838d153e299411d40198036006408a8393112d0afe54e82cb153e0dec1bc83fd0a9a2a54164871d071e2a4c4ab82bf058d0b2e53282c9953a0afc54a89570a9a0b2454e8a95059602a4053838d04750b2e54e854d14860afc4ab875d126608ec1bc837b071e2a4c109857b09d61af43d642c9953e0de41bd838f07fa2a4c3ae82c793ce16f215fc36f153e299411d4169897a27a4327816885770f6c2d942b794721fc43e083e0856317940ee405980b200740b5421b84362a741b28367071e2a4c1b18a9f07f22a6a155c5290591086e155821b0fb229942648a9a85570854108840f08322a7a144ca950972125213cc739152908de4f483ae8453010c31d8140843708541dd420b8df21592100c487008605020fdc73d1539078e6628a95152630ac32b881c80ab0dbc02a41718eba152c359403782e20e4c01b8188839b0e242c880d302e5069e26c833a832710fc105416f816622da0afc427063d047614d860681d31b8407486d8821f152c49b838881fb275c11b40fb952a12ac331827881bb0ef44418498816b143446688c4815f29343d689a88067028c0198466815b220405a40558782015202bca9505d2143452685f90b9a02f40b984eb0f4a26ca02ac2950c7100be426828e80571eac69880fb1039007e440892f0fae03f44808951023a299454e8a670fae1eb4497801f016200bc01587d7015e04745328a67003e02c454e802f00aa13640bf829505fa1a5416580530d9500ae41c89e913ce035454a824b0c16029c02b827d005603740b4405793d21cc202aca9d0f5a24bc422828f13d20a54398402f805e24bc3d680fd003e02c408e8a9d14ca299c3eb817f0b022a542b581ad08ca0a640b7402f953a0f0200fca9d09b203f405787d70f5a24bc087815f01fa24bc0c981a7003e047454e8a6514ce057c57d81a7075e064c0bf80a7039a08ac3b9401f896606b408e8a9d052a1f5c2bf8a6514ce))))) (q (q (q (ReplayFast.packedGroup 6 0x255c10a8209012a018c15b87a905c220ac055877c80c726942fc875d0d161ea43d1867f05c212e428786cf0a5208ec031835b0cba05b4155817d0749025600c808b134a009c2fc875d0f4612e404a408b807e2a7c00e836f004e17e41bc837b071e2a4c1fe854d0eba1a2c27589570671007610a869500321ea41088215007e009c106854d0412022c0768a9301f6007406280a9014e038427380a50eae17e434c850501d2078452787b90edd03864f380e1030e09aa070c16d05560e9406a815b009d031604580ed152600643d187a90422085401f8027041a1534104801d0152029c062807d00d60382052c31b0e46029207dc61701f614640b640fb80fa038654d891101660292062c0c513760b6c0b682ab096e03541d2815b0ef103160b984af051e03142b3818704d5007604580ed152600643d1802713ce1ea41088215007e103c1cf821b041a153410482e10eba12e4383839d0a4a17bc05582890cba05f408f801d01c21c8c052401d803a0b9c0b682ab074903b600c87a3004e279c3d4854d013a1d7425c870707121acc0e685ef012a02ac25c875d051219740be84a681571ca429480e111f1025630a82ac811708543ec87b0808b17bc4f0866b0cb900fe01f8875153500fe53289510d6a289c54d4027804e0be454d402b8112022a013ca95042a084454f80271526028c050802b153a0e34131402b80321ea43d180271526027405080a3153e2a5410d8215042215341048759008a146454e838d081e0e7c015803f096612b438c816d0a1e13942c980f9024613ac0b98a9b07c602cc4cc827100bd00fe28c875915262a7c2c6850f0a4221bc01f80d504d616bc0a5814f0b91011654f8a95153a0e3406a826b0b5e14ba013ca9d042a011405480a70212009c4888a9a804f08242a6820d042a006454e8027008a027454f80a9014e0e341088a950ede293c13a80fb030e04840c387a90e4a1ca438e871511e60354055816d027e1e8c254809501da11d40b9807701fe082c08881d2827f073c0218487074a053c42d412191fa02ac3fd40fb814a23fc352872901f5042654f838d04d502ae43b8a9a80b313e42b940458b16087454e8045153e2a5400c821b042a08342a682090f462d443d48059003220a43d487a3004e2a740228a9f04360854108854d0156048413a837b06f20e3c3528a9b04ea255c3eb80b300c61c6c084858d055e1b5c19c41218fae1f6454f87590e32018c15f80c112aa18640838127077e1cc41cf897b02422a6a055c7d7003220a43d487a30a9a1c6403187290ed62a6a02cc05912ae0dec1bc838f027e2a6a02cce4300321ea45a887a30cae310466281df0016343424e8027153a01147418ec504360e0454a801b1cee0854108854d080e09d45278d130eb2183c15f80651a3e022c0da80ab0be23a6c2e78c2b03c607541b8816d048612cc0f78a9b1c260b1c11988d50e52055c1cd8dc7056206fc3a88058827f244404b80a50e4a1ca438e871514ba298c43b85010746184411d80b310de12cc2c883c1056e0804147811b07c205342188a3f03ed04862b7805c804f2a7454f8215041a1534104802715361ee448888ff014a1c9439480fb803220a43d182150a9a018c054838d09a9018e03280c10be2174c4aa846280b3376c1e84045952a085454e8a9f07aa0dbc06a402b9052030200cca9d0782011454e80a3005602841c68a9f0352077400c875d12ae08542a6813f00b218540af846513d204840b483db01f6018a0b4c28100c5057e3ec82950ccd016605180a1071a2a7c532854d09c20e3c02c80530ad22a6c26c887511fd04fe54e8045014600ac050838d153e1534532845510ea2a6a022ca9303ba15340158019153a0112086c2e9153902de549875d0a9a183a022c75d0d16255c4f3806306de17e40228a9e80c712e41c484eb13ce17e44d6401983ba2a7410d802b12ae006c71282150422153417b8a9f06de0dec1bc838f1c862a4c54d8911016e371c00c8a9d00560bdc54f837b06f20e3c5498a9b1222153410681dd06de2a544ab871d0e2a297453185010746022c0318a4f067226c40e085f113be05a430886430b1a189c3638a2f0375018e015895703ba0bdc54f8a9d06de0dec1bc838f0a9a084410a821b0036390c54d8a9312221c54280871d14c629741d18e9b1d0630ac62081e3016e371c3928729021a310406c8269013e08746868d091012002c24e84a30cae3b141c08e251cee08ec308808d0f2e384c1bf806314721c2c1218751097e1464158410d81b208746628a9502f2277c0718c4101b209a404f8d0d1a122024005849d0946086c0ca8a93122230ac7218ec50702006c7128e77042a08442a682090ff605b4402886f09660efc243859f0c8632c41e385e5114a0d1c121815f04c900663b5813f012e0fc43ec80b3021a0efc1cf87591526384c62081e318563a0c7628e9b153a0abc00c85d30bd61ecc2b889ac8033183c54a838105fe184415e801885ff195c62086b10c221e5c03142af857e2a4a086c1270eb20afa045c08b10cd038e43b86c880c70364134809f043a34346848809001612742518e7712f61adc2ec82b10e16018a05bca9d153e06545498911152a18c44088353021a14d43e687290e2a297443b80b70a56038c353816d056e0f040938843088215c41578a5d1526) (ReplayFast.packedGroup 6 0x3bc49b875901fe15541e0807702ea184426385710fb20a3c09b813b08e1081e18c846882b30f041bd8b0b071a09f408e803508ca05640a241c78782081c0d981e704fa047401a846502b20e9207fc0c1153a2c2c1bc837b08f903be0ab8a9e8183030415c80fe81832a7c06082610175030607f8a9d1536065428c855104c203541ec83cf04e22a7c17f822d031e06f40cf80c1081e099449b8759068e10540e3833701de0342190c83b16b220fa17fca930a7e2a6c27c80ff1222147417f8a390bc61cd40ca868d0d822a6c48884f91472038428c80b30b890ae653287350642186c15c40b7926e02da07fc0ff05f22a6a07fc261126e00642d68261153a24dc1e08a9f0a9603fc386831916020b6c212831d053606c41b040ff84c22a740df87590d06135449b8a9f02160f0411b88390f46006441e854b01fe098454f81b103660c7207fc407149e03fc0e6824b0b690d8654f840704de08ac297426184c22a72024c04902390cde30d86ec84e3016419b41718a2e05c2130ca69087e09c2085c261066d033e08580ce86bf0e3406a435794721fc427584fc804b17c401243519bb6116c1a540cf9ba23794067434d9a521be4693434b9182039c1564337866e2a7c5328271953e2914138431d863a2a721a3c4f1032a05b215cc51905710cde0cf833684b71bac12d433b84be3b142d54337895a2a6c0ca8a9d152612cc278816d0bb21a1428c803d07820cec13b8713066d0cee54e82f90a6e103a19bca3905b2051427b817d115605ca058ca9d052a02c204cc38d06f60264039843a859f1eb416742c58b1e164a130c0590175061654f8a4308c1041e46d81f480eb333403a40b9949a03fa058c2c51539016602c8a9f14ca29141384059953a10fc49b8a9b153a0fe429f891100b213e439b83370162041c488853f06c6123426d8299053602e413041079472041c0ca8a390fb220b4414818510ee13a418f8176820f240443b80b309f6041c13982d8830b20b405887fb099613ec0838184866f14fc488805909f21d6439b86830e5a28e40708685066e23cc3fd813907de05ca19bc901096602ca15cc2b91452213a194c8bb05650ab66e782ac860b229c46d42c587b61702156c2ad058902ee54e836f060902e6386890080b302ec05c805882d305a41c6431f92ae200a18ec27d100509c654f895104e10c6e2b88b0b07590c56585846485ff01c403c82fe851721d450f427586de22620fac1f50f8904b667f816e82571ea405f4087845e33fc1d940598e6e016203ec07d00e213ec13a407f80fe04b40958477153501fe03c807f010e0a2a187c87910ea101a181c9330a961d643c1403b878200ea0dac251036a32c2163ccc3058d0b1646082c5101a3792170c22b04450a7643a870d0201094612888bf0fa61e3407640d7819a035c29885a3106505be46d87c5053a050e0fa82e0822b310432b841080eb179445f4039894e00e435640218aa2080c26c816f08b22a4c1e08129007a050c08a842900ea008217fc53b0e760fd217bc14f04450b9e54e8951153e10fc173895706620b9c54e8951153e0bdc18c827d091d0bde4a88a9f084e255c0ec42e981661162173ca9d12a22a7c21f8937153a0f5454a89a102be1932170cd1311450b6e54e83c107510b3e3ec8295125e02fa012c9bb0cf21bc2011c02500450b1e06c8ccd0fa606d465889048353126c0d4400780160a5c24e822f000d049e03e8126847f036411f42c59bfe1fa2159cdff106d0abe6ff84c0823f1db408f42ad8eda37aa155c751023d090e6998242853b34cc449409f813e342a14bc09f1a19002e04f800a85130c5420e4281862a3422128c251083509a612882688423084454e40c1866e0302027c6990d2e013a0d3ca69034d08162a1820484eb021c1a641bb8a6606ea0e0c1c1153908a608d822884e3117c54f41af8fc22a7a0d6c24b035900ce14b8032815b02b454f4169953e10ac0d7831902d1075643e81d484cb24dc00c423b92a2111a0d4c49d0351001e2418006835306a400340d981b209a2117cd13087a00fa10ec09f0016343424e421b952a187454a875d0539085611582ce82170fcc085421187821192106ca9513ce11ea07ac5f70db1039607280f50dbd082e54a89e7009d03ee07d8a9484131f6448040bf817e20e2100c95701a9033e06788ba83c722ec42c880d0915077e2a2850f0d65077611583a483ab1a7c30641d386f6216a0e8c24f088608ba0e7ca9d052a0d2a0e0c3cd0729000e54d81c10005049e27584fb024d01b62e1806c838315bc1c341bb8ec606ea0bdc30f02f506ee25c89370aa906d654a8cc308a603120d4c3b3090505a61df8b0b0565055e54e82b716160f9a020c115008207420a7c019126d05365278118825f04bc369414b8e661cfc555413f8fca2a72091c7ad13ce1e82090c951085d047e25284b5101a37a2084c4b913ce187429489370f521fec41c40fb93ce1df2076c251081903a628a893b0b31038639b84f9147205d2062cccd117d02de2a185b902d902ae54989110a720b12052c44f152502564ab895104e9022e4f48730805300a41f440639222121201fcd1f1a69009e2f685dc803b153c435879280332a74013803f153e00741bd837907fa0e3c05b8019007e2a7c00e836f011626941bd837907fa0e3c54980270a9a)) (q (ReplayFast.packedGroup 6 0x24bc09140db9bb60abc06d80e70bcd07466ed889d03a1078e2f2888d03c6344a0f2c355152904ce2cd8132825704ac0b940998f4602620f1c24511c1074619480e703c5024e12f8257099e068c04981d0814b029454940938ffe07b4030408d811a024c0f24075858e036403a41ed9d2a07b20d1ce9b0345074e19181d281b7036c26142af855e130a07fc0ff1011078e0f182b281bb2c2c06e40a9887e02a211fc1ef03c1058e37d892f0ff623e2096c1631525041e0838a9a81530dbc05440fb99fe2a546158269198a08fc68380fb0259058e243857881df03bc0b1425b84b604540b940a9852a0c9a024c0a900910ae65268288856b2a7c4a88540845f2a543ab81df045d04b62f2812c85572a7c155845c82ab2a7c4408a470ec213fc0aa42ab96ce1022103c20702d9029627c80a484772a7c514823a853b17e44f3865c85230064291428993760cca140c1950415090e499857a842b255c12a420785ba0b4c1a041e7936a26dc0d882be838f090c2db414991c208543b3814882df14c40b741a98b3a230a0b7c7590b2d04ce2858300822b2a5433a889a81f730ac08a8a9281db33fc0b18d0719862a5465880ed02dd033e0998a9f019e10fc54e40cf952a2a4c06785a702662a7c07d81931539041e1858172819f04cc54f819f15362a4c54e80cf053a096430440cf953604cc54f80fb153a2a5454981931d3630ac67f81631a0e195c69e8c411986104408384b9033e0a9c3b38e43050239dc7098e2504d2027c0b181a90766120c0f0832306a2074c1898ddb19862a5474181e7070207d412f82071962071c7198e350bb638a446f8687019d079e74181e68503059454e427586b6077c0844057952a03243ab82e7032a013c02b427186b2049a07dca9315362a5407d861d0c3e1ca4174424981660fba121cddb09061a3c1a588c10f8a0d34186413395362a4c1fc8132828701a40a18242845f086c105413382662a720faca9513ce17e4160413383ea110c54d8a95152621d4099822b03ea2a6c43a844303261dcc0d086728267182449b853304b204ca0dac875036a182208bca9513ce045a0faca9b152621d448885330405075654a85ef099906d60ea87fa826725444f38763148a07da083c16f036a041c31a813283d72a5440f41cb845608620dac1f502dd06ae54a85f913ce12e43b182c0833b2a5425785ca82df344c68d87c5079605ba0b1c2690369055654f8881148e1da2003c005000e2a7421f816281bb0de41bd80dc816b21ac05a4007800e10fc54e4007800a001c0aa8a9c82c72a741bc837b0e22058a0aac163094e085c0aa80d481bb0e3c0f540c5926e14cc4344007800a2a7421f800700660a542bb838d01420672003c005153a10fc0cf82170ece02ec0d58007148a1a2430184f3153628b406e8a9d05321f640038005087e067c10b876703561a242798603049602ec06289e9091e1dea06ec48d12a20a2c06e837906f61dea06eca59000a085c3b38291126e092c1e1867b0902031447b8260818b25445228937000a0b2c42f84ad045a0a3c10c854f0399001e0028a9d087e067c003837906f61dea003c3b7000a2a7421f819f042e0a6c003831904de0e34247840f02ba07142364007953a0a64002843f033e001c1bd877a800f2a7457d8a9b1bb6001421f819f042e090412680bb1d0606ac74d81cb1a7a101c06a8237149e0f3c0aa813d19ae031414b8007045e120c0f080dd087e101c2108e430702059473b82491b8e06f43478e2506220cd406d82071c26230206ec93710d6145405a80dd059e16ea133ca9d076a0e12132c9330f05037628a8a4d01b90796499886b03c902d652680b484c326dc4da81b3074508865088a0b12b6256431588f883e707cc0b941cb81b20db462041b38a120b1206ec5f10396068406e41b18eaa1d945554163836606c454e843f063a09f43ef803d06f21bbc0b18220835706ac3dd41e78ffe0e040f3425186a216da05ac7ad125e02d20f3c4cf03cd08fe2f280c481df17940774207898616dc189833a83cf068c74a824f04ce01820f0cddb0976039c15541d39c5613120e3ce2b1c79002e005849c83473b1420940619d8a018203bc07703c1049e4ab8274812301c40934089811202420bec9e9063503f61dc80fc82d703fc1f540258bbe00920acc64b153904ce07f82888217068c0e940ff84a20a02077c23f117d033e0678e188123024415a40e98aa21582060c4ad0b3a03a2002c0c1153a00141b78a9f12ae28a42234099907604cc1ee4005800a2a6c51680c112ae21d4349406f926e006201bc9d10a0d001654e8a9f0182001428c83631616042c1bc837b12ae152c3ac8037071e01bc0608a9d16160ada037c93700de1aa437b8591051e145c0698a9b0bc61cd451c82bd068e0b640bf819f00ee05ac1378468806f2a7454f80c1000a0d8c4ab8037153501be1bc888503ce026201bca930a7e178c39a8a39057a244427c851d05b1001654e854b01822a7c585810b06f20dec3ac83c101de0e3c11884a7007205f44558157126e03fc0e3822302aa054c3ef84dd0fb209f4137828f00de0734002803681df03bc51c8a9a8277073414740ff8092137a077c759153a152c0608a9f1616042c1bc837b126e006407f86f70a2e071c0ac8207153a030454f8a930e6e255c585810b0a96) (q (ReplayFast.packedGroup 6 0x10fc54d819f1526244454e800306c606bc0fd887508e62a4a001c19f00062a6a004ca9d078215c2002c719049205b2001c009000a000c021824b153a0f04024822b05c2029c1c6826b0a5e0352004c00503262a72001ca9513ce17e40ca8a931222001454e80350a7e013c3ab80030fda146439d86150abe02cc105820d03f2297453183ef06ba07a42fe86330c5a1e5c3d18977024e019a001ca950eae2a4c29f89e70bf2244400188790e0a1ca41bb8197019e13e451c81390011000e001819515262444012895712aa025403380d50d2a00b201aca9d03260012016c20b00ba033c43b8622804b2a543ab819513ce013c54e84c70012033c0868695005a0b7c042838d03020204294814c80132a4c29f8a95032a244427c873705ea0384061820b02e621dc2744003953a0f045498911039e109c1b780cf00ce13e400140059536001401a8a9d017600244ab837b004a2a4c29989370352244432a8a9d063221e413e8609007627a4154885f02ee131c51f882902e6190c01b82c280772a4c48885330caa13ac54e8465027e1ecc12a82c30bae28bc51981730ff6131c02080aa804b001454989110a66195449b81a9006a010c05d800912ae00ec11282cd008a099c0128005152624442998655126e06a401a80bb0012255c09f82c304ad009654981a9153a27a41ec82a910be131c5278a3f02e60efc01282c3082e27444e686be808b195454987d908e60b440228a2f14662244220871f149e010442f40458caa13ac54982bd04aa1adc0b989d1139a223c144871f149622b2020c9e305f900ee5498a4510ea194442f847313ae15c2004ce131526002443c84d50c11002601a8a9d01aa0f641e789e901763a0c5498533126e06a40028067122219540a88009081e105c0ca8c2b04d2195c62080ef043a0a5c1c08e771c4a040c2038087149e024401d8a930a6624dc0d485f90ec6077c3f6833e807700ec69e822509060cd40f781e105aa010407d83510b6e390c0494043832a2a4c28c803a80832a4c4888533025a0d1a01dc0e30391002654989110a66195443a865108e60f0a002ca9b006a2a7401d8a93056e14cc49b81a903fa376c020804306de3a0c4ab8c2b04d2195c62080ef052e32c407f825d0bca08741c08e771c4a227c02a800519fe0c140a181ef03c2002466282b108b601142f28a930cae30ac205806f1a25011606d81d10b6e094c26781a3049e01840f687ff1c86097a004c937152614cc3ac82bf02de038c0048195035217e435989e7097203c408488c9067219fc14e85a1008a28fc367887f0cd2052c0b0827e80ab00d454e803b15260adc2998937035207f46ed804100860dbc7418c2b04d2195c62080ef052e32c407f825d043a0e0473b8e251a7a078c24187c51c8607bc0f0845b01b6024c2db8e1306a1010e54e836f12ae0f045498533148a24dc02a85710fb205ec4888a9a808330ac1348a930cae31040778297196203fc01a85e5153a0f0401d821d0a660e0473b8e25037e24dc0d481fd00822a4c54e81bf0a6624dc0d483c109aa1d8c46381bb03be2a6c4888803075e11cc0b3815b061e0a9c0a2809100860812020ccc502d601a40f781e100822a6c709889f05aa171c4018e830536390c13183131a26133c21981a310c2093c1a881c500c101560d481f710be1d640a4404195262a740df8533126e06a41e0823709aa29144a885c7026a0a2442f8065029100d654d81ab152624442998a9d078201ec18c887908e6010413a86c905b601544ab838d006a04740a2404195262a74488807b10f211cc70983191c860f046158657188203bc1348297014a021c54a8763043a0e0473b8e251a7a08ac045848303de04040548e830d2a084420183f7071a03b40208035028e047c0a281d3012616dc25c81d50d610406549891108e6033c27c8a39050502660ca822e80f72a74052809912ae0dbc03d829515262a54045810d0ec614cc49b8201149e07da03dca950ec617e45498533019e1acc49b89e7097203c426380c509f228e40fb82a9089201ec1d085a10cd628fc36787410d81026654e8a93122204bc0808407149e1a5454a87630bf22a4c29980cf126e06ec4f384b901321122097ca93122221d423987b0814b02940d5411d82fe2a7414a8a950ec617e4549814f0116047408a84bd0d76189430e87290a5204bc0bb40a5953a0f040528169152a1d8c54985330d6624dc4f386d7100207da052ca9d078210ac5498911019e13e451c80a5000507163bf81ec832f20d4417890082d32a7414a83d306de0c920a8ca9d042901be12282a70b5a01ba0a3c2ad06a6371a052c95714722a4c27c8911152a08ac54e83c10a6612e44f380a5152a279c25c8937153a0dbc4ab8a3907822a4c29986b90d5e1d1c39b8273054e1d9c078868b07120e7427583570bde07542358151067205140a38307006a07140b440a5850a029428080c300860d5c0ee822904e6065c43186fd0b12075210ac295153a0aec10a857685532a4c3b28a4b03ed080616f82e30b7e0ec204cc4b90ec62a745498a9b09f2279c21f83c1147207dc04c89570402218c1db805d05520512001ca9b075e0c3c00142af9116082a13aca950eae279c13a4211953a0a5454984f9042228e4001428380061cc212bc173098e27a42e04123953628e4412828281cf) (ReplayFast.packedGroup 6 0xbe21f8a93000613543c5401d833e2a6c21f87cd005e00743c58659152500be54d8799121a10fc3e68937005e067c1128d3d032a31047098e431c4a000c20780670cb217fc10b8069082e153c02f8d130ece109c43b809102da12cc14788470dce035401fc0d9000e33fc04f800b007e120c11f824d02ca39dc1e7813d066a01d416a8583014a0182048ca4f126e17dc04880eb065a11c200cca9d153610fc05e809d153a10fc06a893700321a8c0ae810b04d502f6549800309aa1e2a056c0b506061c5c046885c813b00a4116819f152a12e454e843f0ec607d413a821901460e341358043005300a4067408f949a21ac05a85ba81131c942ba402587a612c2007ca9f12a20f0454d8771033602b43b082170ece022454d809d0086061c0078159074e1f64040400f815a066c54d809d0ec2085c0448a9f045a147c2a7800f13d21d9c43a808f0fae0092047c937153e21d45228025098e023a007c761042e1d9c0218937153e21d4513800f00260eac06a87d906e6114415e8a45004a023e14484b30275022654f8089011e0f0204eca9f045a027428f877081130f6c1e98a9f12a22a5454d819b015a21d4513822d148a151c2fc87e30ec2147c52f8a590f0e1dcc10b854f137626d44db8767011203c205cca9f0d36291443a8a65055502b654f8a9b10ea02b434d8a9e815b2a7c5328a450555023e14a89511536289c43a808f148a0eac225408f801e004c21f822680870f042704007800e00a2020c93714ca0da421a403b887e083a01bc0030f5a0c7c004804102ed00a65498533000600a43b08037005210fc54e4037953e25440564029800602e401d80370172279c00180e7125e1eb454e8a93017a067c01b80030036010c170808f048e00a205ec19311c204cc3b3866702be1acc10987d5076e1444138403b953e00ec001803701ce197c3ea857e817308ec54a8003125e2a74549822b033e010c47081930ca61d9c0d685150966293427684990be217dc06287fb0df61bd40b64043833e000c00d82e10496010a057c21f0a2a134201bc23b02ae00da021c003126602ec02140ab8ab6000a052c7c504a1016602c830880f70b5c26b820280732a741bd839880532a5417a89e70bf21d5c34180b90052039c49785130f5a293417386fb02da1fec05f8527059100d6497886b06f9009e01a8a9c800f2a740138039000e0f0403d8a4514ca048403f82ae80f700e40138007152a0a9403d827a811f152c08240898b1e07ca043c95b0ff60882032c0650581020649b8a950972231c33387a30c56020201cca9d007210fc11d4039804e00e4044823a80732a741e0803d0462001c54a8039013a02842a780a3097224dc04382590e9203544f486010aae04c40474087807202742a78a9d004e001c54a823b010e11bc1db408f952a1d8c0e685ed05821754224408793ce25443b18a450512021a01cc027007208ea011c299007a09f4011871081132a7421f8085953a11bc34a4081851e045c0e640658bda073201cca9d087e2a742378080805324bc54a89e7088a144c46c85f9015e1fec105850d0fee04aa013c007152a279c0038085153a009c01e83c1046200e41d28029153e18fc032895706c62a6c0a0811b04ee09d454a82f50eba2a6c51c85f909e20ffc08a80b302da1e440478173031a140c13680f680cb2a543ae854b153a10fc34a83b7010e12e43bc402780ca2a7414a8a9f087e022c54e808500ca2a6c14a85e30e6a001c54a861514722a7c54e843f0eae022401380bd02e609dc3cb80fd075101960428007152a0bd439a86150eae1a0c54d8065032a03a2014ca9d1536029454d8a9f087e001c04280290e2a1ca403282950d2a0de41bd804a814b13c451c8a9f087e001c54a80850eae1a0c13a85f905ea13cc14a87dd0d2a022c4ab83ff02da1e4404780a50c2a0af408940a5878200f411880070cfa0e9408d827704b5025654a80c880cb2ccc54d8a39152a1d5c4f38065017a07c443b84e901be05d40b987a30c2604e447288e905d900a6003809d007a08c40428029013a0f0401e8231010a001c54a86150c3e1c9c33e8a9505ea02cc10182e909b2070c0664029952a0bd42fc87570d06065403281f90aa201ac43b84e90ac2080c17483a509b200a2042c0851539020e18c8082812707ac1f288f507bd021654f808506f20dec1c7843f0f9102160428a9f087e1a52042c085000e0f0401e8189153e10fc54a819301aa02041db89e90a9e1d8c25c81d5010f12e449b87d902be1c243d181cc810b001c0d54081887e108a03dc11b0f6d01a605080a300be1c343b74065952a0bd41404061953a3a0c1c0809280bb1d840d08725041d016649680c680ab1d8c1324045952a1d4c1784007800e08ea01dca9f14520ad201bc03b006e2a6a01dca95008a279c001892f033e2a7421f8a9b10d62a4c48884f9032600ec29f80c304120152022c003153621ac5498911152a14cc5498a9d08e6067c21f8003011601240228055953a10fc5498a9b09f2000c1db864d12ae048a024c22b05ee0a9a022c7670425010e0018a9300b206e2013c9bb004d0106001892f0f5a1c5c19e80be807708e439b8772806f2a7c00189510d12061201ac36303f500b6115877280072a6c0018a9f12a229145498a27051a1a740da4025953e06543a24003953a)))) (q (q (ReplayFast.packedGroup 6 0x34448981a7013608241c682da80531eb454e8a93087e24bc4358911006a067c1e081930f920a9c2a78767008611cc121802b0f62193402f817d024e02442f880291032113201aca9d006a00a454a843f0192073a01aca93122200d43ec8a9d087e0d1454e843f01622a4c48880350fb22a7421f80b5071600da019ca9d033e00ca00ac0a1002a01b2020c0130081008e1258022801700f40054079925e023a012c0251539017e02f802680e32554092406b80e201e4035820a809b013426e4075948a2a7a037c207153d001600281ae803f007c54f403180622a7a034c0050599019e002840e80cb00140814063800a0762030c9fd153d00fe34e8a9e80771a7c54f402d90ea2a7a013c951153d006e5118a9e8033297c54f401794b22a7a002c0051539002e14986ee800b2a6c17c8004800f046c0944005887e002c0cf8005000619640508017004e001a002c0170032283c002800b033e10fc00d8061047a00bc1328933148a08b405780f902e6023454d401b801600b40ab801a805b006421f8017152614cc52f8a59126614541c185930ece238200dc43f001602ec00b800700fe007c1a187da8033005c4998881001610fc00d8a930a661bfc05d88ff1216246400c8181003e1eb43fd81e70bee0cba00cc017087e002c44089330036055c00c401b833e196401780a111f2001c3ec8032802f064c17c8a9a8017002c0d5803a801700a403a4005807e00144a8800311022a4c0cf843f00ce006c0058021002e0194034802d00c501a614a808b1049018e0018933152614cc0318767054d005e0cf843f00de2a52005c067007e001421f80a7002e2a540058a9a802f019c053803f000a2544001893314862a4c2998133002e25442f781fe802f005c0554067833e10fc0e58005000624cc549853314ca076c54d4005800a2a6c21f806900cd01f60508082807f2a6c01f843f04b100fe49b8043045a067c21f803f012e001428f404395261e2c00140058142001403e843f010900ee03e843f033e00ec23780a1008609aa03ec069153501d600180a9012901a65328a27148a1a6c4a8828a80cf08b4195404f952a279c0ca804e80cb2a6c513834880bf255c1db405d94422a7a02ac881153d014e050802080670f6c21f81b706620de43bd40178a660152008c5130a510006008801500022a7c1c683b68003005c00a876100022a4c001826b0c9a1cc41bc89e9153629941158a4312a22d8c3b0860503420a9c01987730ece243a000ca9b144e2d8c0008a4500ca255c1bc8053051a154c02e82dd00bd01963b08017002a09aa02fc7d700bd018e12188ca8083003400a86d0807f153c2a582188067153c395821880471d9c0114027852a00cc1c68576804709840c14021953a10fc0038005005200841bc837b08f9008621f84d500062a4c2998063153500764f480d4800b001454e8007031e06aa002ca9d000e063c54a81930eae08b421f8a9b094e04a4021811b04fa001454e804304fa10fc3264005832a279c2fc804f00fa082c2a8819d00d621dc01080050e5209ac1f689570cfd001e00c819f153a10fc003854f0a96083a003c007126e009c54a876303be021c54e801d06de00640cf843f153621d4513803f152a2a6c43a8763126e077c1b7843f00e201e43eb81b50466010448084d9152a1d8c0ef84b9045a24dc06a89e90126161402180230c9900fe01f818704fa193201fca950ec6077c25c893702da1fec000852700821dec06a804313d201943004027953a007421f80ba803b0064116819f000e24dc54e843f00fe009c00e8a4500c200fc03384b305ba01a201fca9d087e00640cf893700c2001c4a88a45007e01fc275885f068627a43158075096620b40b683690cb2028c1c680d480eb24dc2c6850f02da05fc1af40698546039422b40618ece1d6410b4027807e001c54e807f0032067c21f8a950972279c030802700d207542534069953a10fc00c819f045a2a5425c806100ce00fc0b98007152a279c4a884c680cf24dc08783890a9e0862013ca9513ce12e44a88937022e0d3c315808107121f6427581730f460b2c013832113f604dc35b40618ece1d7410b403f8032067c54e843f005e12b400389370c86034c01f82f9153500fe49b828f153a10fc00c819f0cb2028c1c684d4805f153c2a58658803b08b414885fe8033001c54e843f1526000c014853300fe25443d6801f148602ec00e8a9d0052001c1bd827d0031007606a89e90f3e26c400e8533126e06a200ec4eb0bee081a00cc43f1526000c05d8a430f5a254429989370032242c48c800903ce26c200cc0030f5a22044a88a930a6624dc0bd82f301222382005c0030f5a25445498533126e0fe43c5809111c1001e54e8a9b013a001c4ab836f06f20dec1c680691526000c54d886b122214cc49b81a9011a0ae40834007813a2a7421f80bb153a2a6c04e8019003a001c7098d3d087e067c1128dc7005e19642a785ff042e1d9c0058937087e1454132808f0be202ec03380d48017389462080d919fe027c00582eb1bb606f4126840f082a0c4425d8d131c86001c0b28e77049a036467f809f01aa0f3c09e803f066a01d43ba82d50766160c0e3806081231d9c0d6802b105a05e2034c195033e10fc116877b071e1e14111817f094212f40a980b70a32129a033c9e90e2d) (ReplayFast.packedGroup 5 0x58a002ca9b000a0044003800b001a255c1818515057201e2006ca9d087e00740028011000e02b40054005953a001454a836f07aa003406a4011806a2a74002818f1529001e54e843f000d003621f8a9c800f002c001814f153a001454a8007001a0134010400780162a74001801106f6255c0028a95033e08b40a782230ece00bc1c6826f0302005428b818b00162a740028a95031e004c0ca86f70e4a1ca4259816d00e2001c3bb4011833e000c1168005152a002c54e814f04461d9c0178523037e008449b800d03020c6400a80630a2e158c52784b3032a016a005c00b087e2a72005c19f000a2a54005865900a62a7414a80328017000c54d8028800b2a6c00280290016001454e8581033e10fc017400b80162a7400280c9087e02ea005ca9b00222a4c0028701153a00140c9800b0111004654e819315362a7431f8005032a004400289e700ad002e0cc843f048e0122002c00b00da1d840028a9d00ca0dec0058a9d009e000c03e8072800b2a74036876100162a6c0cc804f004a000c18c802b153a001418c800307ee00dc0368a9d009e1d8415082da8057019c1bd838d0e2205fc0ab802a804b0a7c000400b804a2a74002806d0ec2067c027804900161ca4392875714c629742fc8003037a0a5401b87df00be022c01e84a702ae00040e083d7023211e41bb8047147e19c433b84bd15561bbc0c8831900d22aa2005c005009e2a7403687610006067c14a803700021c42002c76300da1d8454e804f000600143e480a101460e3434a4005953a01b400186150ec201ac0278295011600e4000804b000a01f400584bd03ad001603687251536009454e804f052a1d84045805f0c2a298c52e8b33033e001403581190bf2079451f804500ee199431b82ef07c224b40d9805880d72a6c54e804f052a000c0c58032809f01b43b0800300f6014c3e44025833e2a741b7842700da1d8403183170632000c05d8025153601ac015402580420a54012877a8057086c0ca816d0eba01b459984b9126e000c0ef804f0a1e03cc015406d80da2a7421f80030f92014c05180dd0d2901ee0018021001a0c643da8171002901de317808b03c901b603b8a9b0bf21d5c4f3854b02ae01b413c40779536004c54e4073800600f414a83b7021a0de437782e480db2a7414a861f0c3a02cc1e0806d15fa01ea036c3150759016e0b6871901e9004e01a819f087e014c0e58035004201cc009800d00a610fc0cf822d05c21d9c02d87b50069016e04c84c904de093412087d9034a01a41cb851700b600f406b4037846a044435640358052000a015c181153a152c49b8235153602cc17d80770196)) (q (ReplayFast.packedGroup 3 0x360028770801700143024009800a00b2003c005004d000e00187d900862a6a001c005000601540138287000e112c3b0864d000a000c1438027000e0154225876100120014001893300aa0a1c0138007051a2a4c0648a950f5a14cc24b844b0032005c3b081a100460a9a003c0050006007c549853300aa009c005800d000a000c5498533000e0554326400d819200c438b8a9512da17dc006847f00dd00360028003050e0154549853312661eb400382ab0032006c02e8027153a00c401181770e2e26d40d480c1095a06c402888550641002e0028003152614cc003815513d21cc2003c0050006007c01d803f00c2) (q (ReplayFast.packedGroup 1 0x6840048a9a8003000c00287610082002c13e80010ef5002e007800280130024008800a8013002454d40059536001405c400f800a003a008c00500e9) (ReplayFast.packedGroup 0 0x54e80070002003454d40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008008000008000008000000000000000049020000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008008000008000008000000000000000049020000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008008000008000008000000000000000049020000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 77, 84, 87, 90, 159, 183, 207, 219, 229, 231, 234] 0x4a008008000008000008000000000000000049020000820240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
