import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149862))) (.fork (.fork (leaf 0x101153) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcbd9031e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102159) (leaf 0x1308b0)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e821) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b434)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x122814)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x103e00260)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a62d26e)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x114621440)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x10f195) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10615d) (leaf 0x109e0c416)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b8a6)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb7d68236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12263d272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d88a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x20220438841) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b124a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c71867)) (.fork (leaf 0xe21b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0d40e815)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x118629450)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61bc3582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc658523e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12789e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x108a0f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x139842)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x102169) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x104147) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1422741081d)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105603262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11c63126e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc9d8c240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x115623444)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd8daa248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43d85d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb9d6c236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf4de2258)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4728ad)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x20238440861)) (.fork (leaf 0x1722644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1da1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x121892)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe65c5388)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0xf61bc35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f80e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c436)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa25449815) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10760740c)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf8dea25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12689c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x131832)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11b62f26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd7da8248)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0xf21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12d8aa)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x13a2540e815)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13783e)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xf61ac2582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c436869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10960b414)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12163b272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x73066)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea39462865)) (.fork (leaf 0xe21b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xcad8e240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba354668c5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10d197) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1338b6)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43a86d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbd5732e4)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121812)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c668cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762744c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc4d82302)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x107607262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdd5b3364)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122894)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e003fe)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c434831) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x115195) (leaf 0x151872))) (.fork (.fork (leaf 0x10815d) (leaf 0x10a60d264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf05d9256)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x20220430841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x118e2a26c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61ac3182b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d439855) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c437869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd5da4246)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1398c2)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x6a054)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12e8ac)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43b859) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xca58d240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133836)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba56d236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d80a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc778df)) (.fork (leaf 0x2022043c841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf55e3258)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10d613424)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcd593242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc6250)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11f88e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x5b036)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf95eb25a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c5786f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce38c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd159b244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1318b2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43b875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11be3026e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x120890)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x17e2ec578ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ae0e264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x104a07) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb956b236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf75e725a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728e3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1378be)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0xea1cc32855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394568a5)) (.fork (leaf 0x13a2544681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436851) (leaf 0x141852))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd65a5348)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622bc1882f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x109e0c264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd2d9e33a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x106605262)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcb58f240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x130830)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1288a0)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12581a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x110197) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbc5712e0)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643484)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e4410a8b928773247c1d1845707110ede3c4891a876b11641c443b3896e078a1d8c41112550e2e19d892a871310bc48f43879ad2072c6b5418382be060a1c2c24f02050e0e0d186f50f110dd64a780fc86e331f4649436f99e606dc67a43519b160d421b2c3a3092d0d664c0849e86af246423082d6839f073c6ca4351839e364a181c39106050d2e432891c868f247443089d310c90d060e5892a867f198c2e8430392421334181414d88d2053219ac5970fb90cc669c83f91a750cbe6bf84c11b010cb63dd892c839f363c0e78d908653115c48e431b8cde19b40cb43118ec61d840cb430d8e0e2472184c3d312f20f52181c921037a0c0a0c1c18303450c160a28459033505d60ba891a860712c424f43018d9a1a7217fc767032d0bee48c82db12f60b5a16dc2db1231024e049891685bf126c49042cf879e0f5c03683f503310b260a283e4858f234c45d42c58bda18ca160c8211046065a15fc4cf122d0aa63d582a8855b1fac3f2892c85570bec17e818882eb05d43c282a98f5e068a153c10702120662152c9170416259c10342a38122245a0bac91b0f0205d43c242a185ea0bc40c4429f85f20bdc0c4429d86f60e043a187dc853736c46e041d983b22fd214cc1d917e50a560ec8bf0852707645f7415382a62c22142c153160d0a0e0a98b0484df054c581426d82a62c020e9c1d315f509ae0e98af884d3074c57b426783a62bd2132c1d315e507560ea8adc84c7075456d425f83aa2b6212ec1d515ad096e0ea8ad484b3002c5664257845229ea128c22914f109261148a76846f08a453a423583f6296210dc21b149108c610d8a46843f087c51d422b843e28e20f6ca2b045607b450e422584562862101c9110529052e488814a83ff069c2b187510ab507e66038707181107665f4800117d5009607c802501fd075e03e807483ab2b440d48ad283a72bbc57881478bde245c0a3891c82a72bf40da8afe81eb2afc55e8959152903b60768aa88017002c55c8aa902a6002c1138229157203d45358a7b151a002c11481fb157203d455d8aa115462a545448a79046229a20a9ca7f12ae2a0207acaa914c22544531400b846a03d41148a7d044e29bc1128a5f0436293c0a981d503ae07640fc81d3001636fc6de89de8017002c4f641d383a627ea0fcc1ff140907660fc8a1283af076451141d583aa28ca0a9c203148103d6114822703f6086c10f8a91152629fc5408a7b14d629b45308a5b149228ec07a81ed03ae286c50e8a171416054c50440f5945603d451242358452089c0fd8aa5154e2a541168a8d14f629b4118ca5914a22534529422d952a29fc4aa8a80845708ac50381a5141108ae0eb8a0a845329c40d68a72844f07ec1128a5c83f7089c11481fb03da075c5168a2f144e286c50e8a17141605445044229843e28f2113c21b14950896112821f040628fa112c21b1499087e51a8003146d086e52181a71489080e0ea81fb146107560ec81d5144107660fc81d9142107e60ff81f9140507fe0ff82031b7a36ec4ee4203801627aa0ffc1d313f107ee0ea81ed143d07560ec81d5141d07660fc81d9140107e60fc81fb1b7636e44ed41fb801627a20fcc1d313ed07b60ea81d7141907560ec81d513fd07660ec81ed1b7236dc4ec41ed8016279a0ecc1d313e9075e0ea89fd03ae07646da8db313a9076600589e283af074c4f841d583aa075c6db8db513ad075e00589e483ab27cc0e9c91113dd002e48689e0801300244ca800a83a300244c9800a839f00244c8800a839700244c7800a836f00244c2800a800f00244bb800a800b001449e8006836b001449d8006835b001449c80068007001449b80068003000449a8002835300044998002834f00044988002834b000449780028347244c4878928833324444868926832f243c4898924831324344888922830f240c00541838e2e001a0bac711000d05ce36e800282c71b5c00541618b12001a0afc587000d05762ab800282b7155400141598aa2000a0abc545000d0556294800282a7149c00141518a4a000a0a7c0070a4600120a4c0070a420012091c0070a3e001208fc0070a32001208ec0030a2e000208dc0030a2a000208cc0030a260002089c0030a220002088c0030a1e000207bc0030a1a0002079c0090a12002a077c0090a0e002a06dc50300110366280800881af139400440d389c60022068c4730011033e2388008819b0e2c00440cb87120022064c3870011030e156800481830aac00240a785520012052c2a70009028e152800481430a8c002409f8542001204ec29d0009026e14d8004813309b4000409784ce000204ac265000101e6131800080e70584002407182be0012036c15b000901ae0ac800480d30554002406782a60012032c1510009018e0a7800480c30474000405f8232000202ec0a70009016e052800480b3028c002405781420012028c09f0009012e04e8004808b026c00240438132001201fc097000900f604a8004807701b4002402f80d60012016c069000900ae032800480530184002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7e660281f88507300c141426f980209ba134cbfd04d107665e581d884cf2f1c133425d978a097211bcbc1046d136e5ac84d9968609b6597826582de2c7212dcac3045505be26b816f04da09945718ac104b505be0b78b0e89af2aac20bca83152d089650b82248537285411242578536095c26b8da684af095c6d7429b8536105c26b8da4882f095c6d64387870e359c20b8d5c870f0e1c6b844d589aa359420b8d5a89ab0e1c6b744cf899e358c20b8d58899f0e1c6b64299853212cc678429986de33fa14ac295096633ba14ac36f19f90a4e14984b319d50a4e1b78cf883f30a4c14a81f918250a5626d8c2085271364617428385060a4c0fc8c108527136c60f428389b230b2137c26f050607e4607428389b63072137c4d9185509a6134826f03f23032137c4db183509a626c8c2883b3076413484e117b109a626e8be684cf0a6413384e117ad099e26e8be484bb0a5412e84e117a9097626e8be2846f0a4c11b84e117a508de26e8be0846308c4141821f15ce09a2118c16f162508ae115826f04ce0974572422b82de2c42112c237099e1354118822b044a137a238cd5f04b235821c0c381123108b625884c3097e08b20b8c1a7012211c2090c1a902e204fc090453f834e15942ad4075834e01ec03a43e78d9a0f9a282c1a9072a04a4090447d834e02ac048807488230fdc208447788fa2482229c8ef123a23c4164891687f72484468881d11750de622981cb07f60b8c23b41ff8b4619940ff400988ba00241bc84f10a0914ee3ec89ab0fc1127e05080c107a5126e490849f1306126a1bac375020102a60d680a88a73127c4904497892e2482250c4a112410f961f2891c86470c8c48d453780021b9229ac1cb114514c6430891c8a5721a448e452990be247227fc867123907460e884fe8a4f06b42c545258f0e246a291c7831235052e0a3814a84e3000413845218f0a246a28fc1a902410c86190891a864b0c9448d4327864e246a195c32b12350e360db838c8a3b069c03a4031834a00c21f6c3ed12390fae1f5891c87d30fa448e406f800601ba0c5c18b1229063e0c789148323064448a4437886e247a218c431123d10d621a891e84c306a42e84205840a245a103c207122d001e00382608413082448b42d585aa246221cc439123d146e0e8890485bb0b7448c42d385a6246228cc8bf1241145e004890a8a2b22e4490451391822482288c8bd1241143e45d89208933126449043ff834e156a12fc0090a0909261fd83ff125500e601c8914843f097c10f8ac7157e043c55e421f8a220924287821f15362a0c11b84cf09aa08c411584df044a28544a08a168a23092454a8a99043e143e53f80b11501143665583c71959142e34d89b70d3d06360c689148a130ac415b8188817302e405b81888a0f1f5c4e187dc85b3247c21b843512fe0b62281c39b03110c1601d80290609140648f843712fe10d226fc4df14510cbe1978d8489fb0cbc6c1424984922aca26ac4d514a9133e2678a6489f7246c37d87fd0f0113e60f0896303c913de65587b11959139e2de80fa89cb0ae415987d889c7194c0d981a3000a0662270cbcf0da22f32231cba116fa2e1206ec0df12a6037221dc6cd0d310f9e2d0869885b30ae43eb425988c62462128c143122d08d63d687a9125908b645e82298e8e246a113c917041a08220fdc46102d210ea0eac3370f62246a0e9c2d91231054e1f3891c81db069429540eb8ea21d340cb40bb98b20bbc62d400b89c2138c0a981d304362bb40ea8251046a002c0fd822704522b3455e8acf14fe08b40758a7f157a02ec52840eb94b229b40768a7f157a03ac53040ed94f629a453c8a8f154203b455a4235846a2a2412c80f51539094612c80f504a22a8455b800b159d138e0b78b1689c32ca458d426382de2c5210dc26309c2092455b821b04a22a8a270cacb04922ac45548ac9157e256c55e424984362a7c54e822d043f07b4542421b83da08d454541ed84921384271821b043e137c0f644e389aa295a270c4cf14cd137e5128055144d13765ed800717b9136e60a8005182d136661182b9184912ce673880719c9105e6aa84171aad0cbe1978d81096635fa197c32f1241135e6d081d11b45095e6d480091b55094611a8a8f04ae133c1138a6a846b094426b84d50469135e2678a6889ab29440448a5282df2c2c48a8b0d02de247a0fcc9191812301c0fc8291123908061008916899f29840498a62898b24843a7847c881734e42058d3a8973246c24e89c90f0d12763bf891a8923248445c89c9117d082e1058916890f12744904485809e0b4a240c1b90376062223ec8cf102e230223ac20f025a0792239c143040111c60dd807488df110c1cc83ce88db0fd41fb819888d70ebc1d6818888d310fc223892a88cb246416c894505b9117e39c87410345116e48d86fb0fd21d3c46784448573247c15c891888a3246c3c289bf0f0d11163c0891a886712bc1cb84a283071e9c0c1879c885f08440cc4423810e037a20ecd3910e634ea20cc1df1292078a20bc445123d10460978308880b0ae421a440387ee04bc1e943e1923e10dc4be843087bf0fdc09783d480ab015448c43dd80ca066217fc76905fd0f2e38d819687931d9c38d87d8865f35fc6c0832f11aa246a1e3c7bf0f72068a16bc2d712310f0e5a28b5a8783)) (q (ReplayFast.packedGroup 6 0x10b42d389148b9720742e5467d8e061a922fdc9170412253c10245a78d46165c2d386b5024e147c33e868b079e0f5449f830f014601a42fd46a3824e1ad4333851f0d46142a35ac1270d5b08ec0ee46a9922a05ac21a45cb8e36172a352c70507c91a2e030805f0d151a8e030805f0d2e1acc345c02b0322019434546978486077234ac44312291a463fa87e906451a3e0cb82c10e061c6c29b468b80be066405180c30cfa0f42344c5970b4e0424073467d80be2344333875b0cea230c40b891d0286245a33dc91903a6251416e467591de19d233cc8170cef23bc4614675923a197c48b46358d66245401b80e0807f03f401f80f88bcb169417f459b8b3617920d9c9210bfa1d6c28841af967e2d040d781b3033101ae0ee806b03c117fe085810d12550a4614889188abf043c12d43018b420c022a6c5a90b9513762cb850a88e311c426e436b86d6157a149c63506d60a4a259c47109650dbe1b5836e8a8717fc2a1423787e608da137c3f304dd0a0e1f9828289af0fcc2a6421f8bfe087a10dc5ff043508962ff822509ad05be11285ff02dd09b62ff822504d909962ff822504c9096e2ff822504b503d62ff822501e9151600585448afb11c42be432f88e20cba27ec47109f9135623884d4899f11c4267456d8c6a15b22b2c6350ac90a561b5829485330dac66982988cd718d468545918c6a3432268c5910b26065a13ec6fd04fa246a1bec4d108aa0df412984f104bd1986084803701cd197e0a1851e8057063401581908cbb246c0cb86590dda111232dc3c1173d0396072893f01c5148e29189bd0a4119663aa8757032d195e05780fe8c9b028c0cc42a58da2245c0de82a48b832afc2e08abc8c8b08ec06f4643810e022422246418e3a1fa43ec463f81c225240724631810208440f241ed897e07b2142cc4518d208c66268c311871002e2ff828504622cb431e8631001508c6118800a8c7b068458c4635923e34041ce8d028bff2b7c09a8ae088e311c448f43f387e617fc48d4631843e086a2f8c5f1123518be22b83e48c5b245401a84430c5704cc0c6462986ce0da4495410f957e043c55e462786c20d6a312c04f0c4700d4018462184ee187e14682708c3b030c19e81988c37110c218443d80e20662172c2e50331023604685f6853710f4495422b9a82350c1988d251a5907b6043860e81eb07b407a822a844b0a6c01c82248c3330e462641a1967e06845a04617923a054c4bd83ea8c2b34646964613810211b213fc91b0dfa243413f4611967e194c5a0460f82660772306c4b10945181609983d482c30edc0b08444856b1bb429b42af856a0abc0c44603811e02a2300cb3f0c962d022ffcbf704fa2fe22fec8ef09a624722fdc2a701c90dae66a836b19ad0fce5fb86fd17f10fc61f983f082bf1e9c0af879c822f00e40704115957e2af408a81170331098613081968bf3328c65c45f780ee14722fac45708710a3e147827083ab07540cc43f187e224aa2f9cb6f170915a600081968a5b14b40764383923605d41548569070517c615481a30dea14922f7c91f08860f820fdc44303f5179e48d86fb11c211122f2c57907fd178e48d85690b9d13ee48d88e109f517860cb85db01d9140e25785028bbf182c34c45dd8a5e03b22edc6090c0e065a2ecc60b0861175e0b581888bab0e541c98188884700d421145d3824e050428f45d19236158c47085cf92361bec2cf45cd9032206c0cb45cb8dde14da260c4c1095e14422e4c86f10e2068a281c4c10a1d0e661cc8502884708ec21145c78392071c0c445c5847601ec06f45c384ee09c2123c2470d3d16fe09f851e87530eac1d481888b7b06740cf81988b73245411d8127031916de2cc83fe86d70dac3fe891a8b6b021c48d45a9903a207c0cb41c38386049c0ee427984ee09e42cfc91b0fd211122cac6090b4a1a622c6c0e7129603822c5cd151a510a4e6838cdb052516266588cc48b0f321c6504585990e326a2c1cc5f18e9160661a8c4884d330d46274237846e09a22bfcb971755135e26b8b8089eb2dac5c044e396d62e1a136c26d16b5136e58f8b3682df05bc59844d9963e2cc226bc4d709b62db226bc26d09b22d72136c26504da2d1a132c16f04ca2cca0ebc1a700260a7c0eb416f84b605bc590441782d224521c3c64b035e138a19fc607103606a42f685db067d0a0647e86c684d713d414041ed83da09aa115c1ed155a08ac26b8ac484b707b412d8417155d0cbe1c3832e89bb137419744fd870e13f22bec4dd09f915ee69b8d468ae734d46a345719a6e35122b7cd351a8915b66878d228acb343c690455f99a20a622adcca9197d15666538cbe8aaf32a465e4555994e32f22a9cc7d1929154662a8c6a8a9f315c636454d83f231020eccbb703b1152e5dc81d88a932e345d14547971e2e922a2cb6316ed002e0058b52850b002c5a8426b955a096a0f6c26b03da2a1a135ca831535095e6cc825684c736646ce421b84362cea118c21b1671002e10d800b1679087e1188b2284371514131828504d6087c10d8aea8a8b08c4593454384622c9212bcd9b04ad073e6c681ce865f35f419744fd9af60cba270cd7909f9137e6bb84fc870f354c1c344dd9aa20e1a26acd4f09a9133e6a684d48967352c267429999c60a6214acce105290dbe66f836f096633b21b7c36f19f5) (ReplayFast.packedGroup 6 0x9be14c83f284bb0974137456d84362d3a1f9c5910ad90a0e2c88d1e83f30a0c1f981f918851bf61418c3e8c6b0a0c61e44d389a6245a1d4c015075110be010842e8a9b046c2a646258e9e1a52310c6af0c6906ce26681b28a6702b4312452f8a5e14cc322891487270e4c31046f98cca158c2db45d382ca174a36ec921119e205c45d41d7801a075a0b3c2b10db9013602681668b371d742cd45cb8ece172a17fc41505fd148e291891a89b7150c26d46f7811e03fa378c8ef0a251bae46985108dd30e941d381888dcf199c28746e5924211ac24c46e388d609c2370c8cf12411b7e37d88e10f151b761d2861e852b333414a43a98752187a1cfc39f0742062236dc37b06b5188e07f8943020115961b5856488f311e4099891482cf02b40b3862285db107448e42e985d20bb449546d784ca09b41e181a116590cf619e84f712351b4e40287dc8d971fb43ee46c381fe251408146bf807a010c0f0466b996a0dbe3358cc906dd1ade43e8d3a8d671fa4272405980ae01740f0404b809601640f045898042007c00c8423085d0cf6655833d195911e648b84790916008400c842308310bb662c82ed18b50ba662d8c5905d22462176c2ed12310a4e2c4829287971c741e546a38d3226943504677923a0fdc09e8616814f029c0cc467583ba01440f14603970a2e6a2f2c4bf010e079a2afca950abd16e601b819f032516d63f089a70fad10be15386028847083c21743e587ca027c1f540b586c202d4211449b924213340de849a8b4f1d643ae81968acf065c18d85a30d31146e085810d04920a9a23bc5a108ed0a6e220829a89131fa43a786410792065a23bc75b100a141a205c8ef08ed0ec61c0875b0a0d0c3669c8d3b08160ec2148c29106190fe61608676865302ac056818885ff0fe4209891d033221e42d340658b223472030c12b091211ec03282ff0eb6018217fc91502d6110c1ea8413082a066401b85b884a31ac4444851a80c3018427982ff091a120c244847b04a21acc247832911a2233c2da86970a150ca6461891502d619d217fc489091e04ac194848d091e120c244847b09e60944359806105fe22cc2b381a90e3a065c09588ab122a110c1e783d5014a1b0c35b86a28acf018427988b3091a11ec12885670fb10ca640b86d712390bfe030848d08f613cc1288567079101862d181a90b4a065c38d848d0906122423d825105fe1794032848f00c2208448e83f90652017c30b89188653122424786ca80c314dc48c83290e06017c030891d0cbe245a359c8b5116e245c2b3853f0b4a0bfc18d871b0a6e24641948703028624722b3c7e90b6a1afa29fc3c90fb21c7418d4347810e116a11fc5670345019e48e845907d50196246848f091211ec279825100ce04ac45a88b3115624540b584430a3e1b2c285823f0db6141c0a3891508861acc015819100ca066436a87e90c821f6436982b9123214fc1a384348db7077436181ed0112116c1e746d98b4a168c0cb46d78dae05ac48a46d78cbe245a36ac91b04f61af2369c2c10b52247423683d48d9724540b585a50b460b0448e865f122d1b1e04380890b3d03ee07c895301f51afe3fa87e9064d19f63c8878a8a7f168c0ff853f0d2d019e246848304a206a403385e50b4a168c0cb848908f60bfc48c848f0cfa1afc194870300c2247432f89168d7f123423d82510352019c2f285a50b46065c17f871b0a6d19f60d481971232017c194871b0a6d193612c8457123a23bc29543298cfa1c0c19442ff8b4a06a42d1819704fa1bb435e406782561afc03381a90c9a0bfc23d8489091e24540b586c30cce19d446143dd832200ac1ee46c3922a1ad4043808912361bf42cf46bf80ce13cc326825108f61224247848d02561af40d482ff122a1fa40b583c9063619d446146bd92360cac4a5832480cf094423d8489091e123445786c30d7a234c467812b083224540b584430476147c1ea802b00ce1afa361c48f08f612342448251115e1af4467812b079e110c48a46c1818219ea35fc0a503311af648d86bf12960c9435e88d104f61ada35fc91b010e0c9a35ec6b512291ae602980fc8d6f24540b5844302520c2428f8069033200ac11f850a8c9b0944279847b091a193445686b70c9a22b427986408d6f246c38e87d90fea021c193464d891e1224326825109e611ec24688b70d6e021c320871d056a0c9a35bc6411235193648a816b024e1d6c33a88c287b7014c1ab42b58fea1f62128c12b056a094427983db12361d3c0d4847b0912123c32081970c990d1e12c84570f320d1a326c91b0e9e24540b5851f0d46106403386b50476193404488cf0b9d1a8e48d87e90e9e234c35146a980920dd2326c915088600ac32683ce8d4717442b1844508861bf41e746958cce234c46142b58e36094427983db12361d3c3f487d884a30f6c12885a50b460b040d4819712361d3c38182b48d17012408042518912123c48e82510256147c0b58914856b1c6c15a45a78006068a1edc47b0912123c34a85a708521a2c2d281a90b46065c2f286a900be1c6c1ed871b0d4615321edc3cf07aa09f41ed891d05821a92354c51f024e2452345c5a708521a54043847b0912123c354868b0a3e049c48a46a98d6a2452352c7030a6d1a8e381832912311a2e333850b0d661a2a2d3c695010e11ec244848f0d52))) (q (q (ReplayFast.packedGroup 6 0x245a053c05d014d12a63b98916846f12a411b440d881a103c15341839a7234ec423887b030512862ff8656855f0424354428786f602bc49081c9038e25d415582af031212843f4827109860e0c1688287036a1faa296c53d0a59215603d847c89c308ec27047898f1234ea427c4b10931213665c8c971945212e143827082e3090c34d407f80fe05c23fec12d03cd08263fe8d388087080402182088a2f23cc28b484996fa1dca3e8cc97193d183e257829f0f750e7e258839f093115fe03d84e18962183a254c225078215fa225c5410c650d462678350831f064449f818e834306843e543d798ca1f421a8c32f0966073c270826306a2095a1e8c3d712be0f421b1c44b09520d8c12281d0908b06d405d45bf82ca16fa07cc24f01f1210e04981fe8e5b1cb448b46818d021a0c2904841850634c217fc87b05fd20ee626882a90730fdc28d8612906f2ecc1334835872211b41ec41e38266078a417cb490f9520b61c38b409057318c3e84825838207140c4481587020d3c3f047fd8ffa34ea0efc1df12ba078239dc3c316e10dae62c8c5b06d61cec496481389c20d42408cc3b1899203e64f880d98c61f446454653919e194a405cb3f168206bc0d6864a9013327c335425d975e0972403c04303cd200621181e68ffb104c20a81988c2718fc01b861301c916fe0e385be8df3000436c40db86ea03ec06d85fe8d7f14f435f45798af21be23fdc6cd087626e434e47f986c60742263c4c7094e14e23fbc5810b051fbe37686a48fd70a9c1ba42239722088c5c945178d9e145a3f3c08f03311f96095851e8f8317043b3456b8ad61f023efc1c10fa517d63a385f48fab2c6c36b46538df61112325c64b0ca6068a1d3c127074d144e2fe84cd0a2508be5c8822f17251f4e093851e8eeb04cc3ba478990ea21dc4964787851e0622394c91d1a4a34b439444df89be0d423c2c4a5095224aa3bac4c3119e0f3a36bc7850eea1b5a2c1c7870b05154e3c3855286e31e1c1b842258eea1e14112416f8eea05ba136c7750f0a09b207ac77501e90f0e3c283c28a8b1e142a2400b8f0a002c5b18b78839f1e240e743518f120d423e8c78718f11f3e3c28b608f971e145af47c98f0e31ea3e3c05506e91f0e26184b10a1d1f063fd85e687b304cc25883d88f772484250897509311ede48e85eb10e20d2a3d9c1bf0a151e96094851e8f4704cc25883ce826f04dc28f479f919e021c48d46e79242234437340a7818601cc0cc405b80b600bc05347998df61db23c9c9210e9e1baa399c1330e651e263c4891d1b0e23d46c447899b0e134c6c4478798de1d7c63845039716118a1edc3db123108ce25789210986140c4e985108447088c48b422f846608bc0cc45bf825216fa3c2cb55037e2d5a32dc91716fa2e2432d41bf837e245a39ccc590e72316a3c1c3d712c60f4a3c0c42309f115b665a856c8eff019469842ad855a0eda2ebc16d0bad1df62bf823683c712c40f1477b826618c23bcc39709621812318c23b0c6109963ba8aa9021e099232cc7a113961e7a29bc1970b4e14da090c12b0241157e32c891a8417108c105425b8eea096c2af477594fe02c4540477396e22e1439647718c6a314224ec91b0ff615ac24e4605888618123b7c1330e1517063318665032d096e12d80f50b822aa23b6c91b0fd20eda1a5c34b138213fa3b5c16d02d60aaa3b4c19904f60b3a3aac1090ea91d9e357850a8ecb09745cd8bae8adb0dbc68c432b82520f3a02bc32300ae0caa282c1430a0909762b6825c846f15b411b42678ada099a2a5c56d0a9507662b681d88ec712fc09983cd130e0f3a3b0c91b11a611122c7c58f0fe61f8a255c4ab03a11d5601b858c8ea7247c1d184348e9b247c1c7874b888610d20fbc1f703e213e23a0cc5305090b1e490874f058d1cfe490875b0a291cde09883f707a91cce25f81dc873b0e7448f4731857e1334298472d87822e6a395c4ad03a114a648e8529139e14c2394cd3d1a7e1074688858a8133246404c89148e1f34e469d887b0e1d02ee62c8c5b01760b922fac8cf0cf10266000801700220aac3af82f712361fa4393848d013217d41dc88cf0cf224722fac91f08fe025c099846e8773247c2fa896907711c9e29f866d0db108fe11f891a8e4b02040744069923a18bc22b806907d91c8e22b83ee8e4301b41eb423f847e05d22c4c0810b1118be317891c8e3f084c106892a8e33023c3614717922e083c09e85fa83a7246416e894503a51c5635386c90d41117e62c845f18b50b2648e846705911c4e26184af0a3115b65de82431775086e2b6821b0e222cd210dc21b16991c4659f8b4112de2cb2387cd3905fe34ea2c9c5930bb91c3626188cf064d0e9e0dc83a70cbd1c2e043823b03ba1c264b881da8e0f096422b84fe856b0d8415a435b86b60d8c1ae892a8cd30a2413843658cce19a448b8921099a0bcc27983648593247426682c88d7f1c7429645f5874617d22cec16d0a65075e19481d68b3316642ce819681532464029837b05a502163ce89c50f3d01660cc8423010a012e02580590d7e02a20d0cb1b09b624545a48b4b03422cb426c40eb8dda03ac29b470586de1c0627b8cb4865b1ecc19646ff8eb620143eb45478a8e2df45c445918fd21d3c3f1449b8986233c24d43f381621a6a1b5cc590e7e316a14cc36b07e5) (ReplayFast.packedGroup 6 0x4cc23743519a4a346c69687291a860d42022c88f124100f601e8045064922a602e805106491a6e12181bf0d35229e3a58914914b245422181330b7a05a40c7414182821e92451c25b0a862cd4417853c91430d8422546658cca0ffa44fc1c910a92276044807d0a451e263c48d3881f3024407c418f831e245244dc07b0d59226613d85bc82df2aa4087816e912f0e3c2368604901f0e644074437923e0e3c22c843685ab246416a897d05b51d4648d87510ba106be0d7891491232484477873e89a3134448a462d922a08ec316488f899a0b7a446c46d05160fb2445c921119e222a2c7c3cb0b1d1106398804a84af1104276824104ad1ab609986ac911716a4287486d92420b0443642ef82561062172c2ef05c91c8639083ce91131c7c48b4031815a00c2443c31b0a1d22161b88554899313242ff488188460b9c38f487f82d216f40cd487d8b3a062243bc74310bd21d63a188d70f5a1e62439c4cb06fe097a3d0c2b90fd21f8234bc2430d2d12b625687a0820b031c082487185160662163c9210cce0b1a437c9210cce234c397404b8846012c0cc486d91de1242090c1b90241203e0c484810241019e48e814500cd1b4e2d086d28b23168440283cb0b211bae49086670dd509fe1b7880f196909ae135827e8d2f1c2434b486982d21d32205c9210e8e102a433c0610a111d2e0b4874a90bf20142d0850690931c6c2e047cb87060aa43e54833922e093c41945d38382174a1c6c10d071921166a484ce827704ec03346b78d6e34e214bc07905a509ae13582968097020402541c5838207142844833922e13340a28200904f026c05084648c072dbc301825c8ff30b0435247df8262106403983d48d8702443614719820e1c623dbc09b01420b52398c20f0e611e1e04d80a103a51cc609884188e5f14444e9850e8def041c37b46f38d5e165c34d42679736099a27dc63509f51b9633a819884b3096448f449d938a127236fcc670aa518ae37d87a28bc71bec39745c9872e17ba0d6c0bb035a117a294c2a90ca208d2268c23b0c55131e268876689771ac4350425789761fe20e7c1cf04ad12b604980fa850f2454143839708861e8a253c3f90b461f72213c8ef0c4a1f6441188210db10afe0e385048523130c46987ba850f247c143846112310a1e48c80a7123e0afc4be828706c20bcc2254287923e0a442568915014e245c15f87e90bce022448e833f0ba20f2c47085e312fa096442486f30bb6065c0d286bf070617243db85eb073a205c2f7816b0ed6109c143849708fa1e1c398444b815e1b6a213c6cd08950afe48c8915014e247c48b84ad0522247421380d912fa129c1d782be894f12d43dd82f705f2175c25a81bd0a72238437d86c704760afc09384c70fbd109e4be88e1123a1fa412c85d1084e0e743db84a70705131e0f981e6894f0cfc1e588490de6217a213c7e90ba21bec3e788e1123a17bc4b485d9067e0f2c42487e10de6065c3c6852d070617ac3c7852887b31bf462842919232245448f8291122e029c4be845d089e06f411d86fb015e16741bd8827084e233c3638833094e0f6423f835b041a092c0f2800702ee2112213c37b12fa1674057845d089e06f411d86fb098e17bc3b588550dbe1b941ad86c707b208341258426908b06041f04833837a1ad40ef82ab041a084c1ad4827837a0ebc23582ab10a9109e0f28177000d0a4648b81bd0522245411d80870e650afe25a81bd0b3a0a7c42a86e48523245c37d8827095a247448a80a7123e036448c8917037a0964261886702da05ac2138539057e21a4044807b0312000414848278d8e12c4434452b908a117a148c6fb0fd2149448e882710660a4429585ed0f1a1b643ee4869837a245411d813303b9219e48f80a7072e17bc48a40d98fd2036236fc97d0986233c36f86e5084e14ca432c1c908f912b648f8457123112ae12284aa84c3176c13043d9895a0f62431c5b109b921860b587d2817302e436d485f8bb61afc0cb484990321fba1d3c16b074d211e61d8c31108d1bce2d285a30db2173437986a48dbf130c46784988c93199c35784dc8a6317ac29845618ac21112323c6470c9224b22fac0f509b113ee628842598ce19c220dcc970b09078625a808703c10f6625385fe814f245448f84250836029c3d140d98bea1c9c38d87030a99029e48f84f309f624743f480a707b21f643ee86410e360cfc0cb856303fe1e4436f40a7923e245c2748425083610a406c8919089e029a1ecc5a50b46173419f86d90e361fba053c1bd122a08ec09983d90962078c0c6802b03ba1c7c21180a701aa03141bb88488e0b161c382485b8bb61fea27dc91f08ae2462070c0e701c2163404484fa909303041c6484784d20f5c6228580905b06a436c47eb836a0a9a3e7c7e90eda1f2e4d085248f93023c07d41ab8356001a3b9c1430bf51b164168b3e8a972cfc3258b4083af004c00a81d681d71c6c08e80ea83f3152c0fc41d983b207e226bc54b09ad098e0ec84d6839f073c13145538f92154a354c7c9192119c63e48c8e8437086c3e74267976a099a329cb4b0f95183e30789208b7f194c48d44c7898e24821d4c01107510ec61bd83b0885f007c217454d822615322b5c2430d8913ae0df867087430e842df436389d60d8a1a5c56b12350a461a5891c84070a44101453d9092)) (q (ReplayFast.packedGroup 6 0x322c41588470e7203f2066c0cb1236263401e848d091e03342eb87a501c103f6405823681f31d6c34740f190ca245a066c07d10ca245a065c98d09e6015c3ad864904fa00f42468483091e234c066891d08ae03c405880cb09e600f402b80cd123a09f424680f911a61d6c48b8865011201f42cf40f981c2050c48b40cb87d603e4065846d01fa0c642cf808910ca245a07ec0370162171207cc5d70f4a0382078c4f3091e120c01e8057131a12343ad86b308ee033448e845707621e1c48e84570e9a175c05580cb122e0abc33b8198819b234c3ad827d11de189441188210db21fa4244850703fe158c33e40c980c2038203ac0c909e626343ad80f1131a13cc247803d00ae03243248075123a05a40a080cd01c103c648d87a1067101d63ad846102d209f422180750eb6168416c407580ea110c230816903521d6c28384050b4a168c3fc86d880eb0ca420287e10fea1fa448d807501e2038203ac32900e903c603e81d701e20392064c46100ae00f41c0880500a61edc06483a1122d032619480c881c3142443e40c98192093c48b40c981fa00fc48b82a7027221fa03ac0530672142407c891680af01d407080751232015c06440e18fd2246a02bc7f5091a11ec3f4832300ae01f443340c9923201d43fa803d091a11ec3f4832300ae01f4030887c80eb1d6c03a84f30fba2014064807504ca00f419481a911a213cc3ee87d90cce1c741e585d103be038437d85630eee1e2a070c91d00c2123423d8483091e22a43b989168193192448c807509ca16741328667007a12344c680c903be247422b82850d32245c368871900c2227c0c440c98cce142c12184f309ca16743ec803d091a1c6c06489690cce00f4247898d0bb6069c0c48061020e03840ef8185123a197c48b40c98d32245c368889f0e320322142c60b086909964c6891900ea139423d8443065600f4246848f04ca00f44c6847b08860cac48c859d0312024448b42658b3a0ca40c4807b0a39032e04585f680eb246401e847b131a032c2ce80750312052c48c80cb0b3a00f403a818903521b642d185a50cce035c27983cb0a9a1e5c3f0414b88860caa03ac0b1091a123c1518074819713cc2d080b11232123423d848f131a0ae420f87e1102a032c48c82b7007a052c0c48061011e245a065c0cb0b46169433381a90db20cac2a6879701ad032e28481d70a3a17dc48d808911a6109c2e7891d01960424345414b8122245a06bc8d10b52230a066c2a303ad032e22182ce819301840c4403d891a11ec241848f09d213bc279898d0196052c1b680170002005448c85090c3e0a3c425891d007a03242d2837281931d6c48d80c90e3a0ad40438322819306bc48e88ef0eb62464333891b198219242858a9504862c6c35e885f0a0e2aa413283810786035c0648917165a093c2de846100a60f6c43f80fb019a04e40f8809303320a9c003865905d60e2a064cb1b043e086c3248a9504b606845ba8b711716118c0058547174e20dc0fc86670a161a9c3588c97188a320c29e825d0dfa31442a7828506e219c4651855b1a92325c48b875b0192024c34283fe867311843a541df91a2077a06bc667032e0b041fc868304c1032648e88030ffe1e2408786bd04862a543ad8d25188a24646418b7d046e211c6458c9f19760a54137856f0192035c61885810672160c2c28cb706de0a0c6988351052632b43c8868507fd03260878b7d046e1af448d8207049611a46928c831236252c1b38c310b0203242c187fd017503262c28cb706de0a0c6988351052632b419d87bd019224aa234c08706450ce605d821705d103260e5892c807b005400b85090c3e24743ad8667123622a402b803d0fea1af419c80c9122e081c12586d108d224ac2ca844f06e61f642ef840486e7199c00086d90b46208c458436d819609dc48d4325885e0864110892a83bf1d6c33c414b8196246c04380cb091a11ec24784e909de26340ef814b04ee246a0a5c32311520c940648017002a2464284884b1232052c0ef42ad8bb60f9a0a6c03701b9052e0a583b1029a108c48b414d923201240a682eb1102245a0a6c2d7089e22220a5c597016208ec0358661033103662cb80b10c89033e11a82ac819713cc447809500f211ec241848f09d213bc4c68919019613cc000888f012a01e413e847b091e263413b82750e9e036422188ef12321fa439380cf0e9e036422189190fd20e040a588ef0fd21d3c34a84270ec2208c3e688b282971ab43bc87df0112020432184b9033222ac3c687af00920bfc32682d2819f141c2d286d9094e208c46986ad04761de43ef81330112020425c81990f5e000c01b85f105fe17a4383867b0076062a065c91d0c5e01a422b867b07da22dc48c891d08ae025406581690e99032e04a891908ae1e1c2cb82a70162033c3f4874f04fa005c13b83bd11721f3c3b087b101120394065836d07e20dcc11c814d0cc2052c45a8198917310644408916916f01e448c891d08ae0fb404a874f0f0e01a400087e90e4e0ec416980490332142c12187e904fa1d3c13b83bd0cea1a143b048b5843210ba3bbc8cf0f1e1e443bb88c307fe16a2453c461114d22ce2b1848891630cfc130813508dd09862f68260915b08ec211804b025a1062447c47b0e5213cc246898d002e00543a780d912322474284861e8e53) (q (ReplayFast.packedGroup 6 0x16b412187db05721abc36686ab0d76176c48a8087096a070c4c686a3037e1b8c0f081dd00d6245c266805903e6085448e850f09322cfc5a086c50caa15dc1964499905e2cd45968919123e05a42308435030306040cd432d865a149a0e1c74312361d6c49086af096a021c48a86cd0ebe090c35181bf038612641d689170276038448c4707900a16ac2d987dc8de320143ae87dc8ddf196c41b46e38e861d7c48d84b505bd121e27987dc85bf121c4c682de88070e3c20144f5872e16f202cc019004201621f6c3ed09e9174e16981988a6f1c0c29b43f387e6075207cc0f919550fd648e828b07ea0db21d5c3ab0ba50e4625883910a71153e2a78c4518a1136612d84d884bb1cb412e46dd86f62462289c7470a250c8640b889080b7016c15380a106410d1e04483468daf23bc3a388c28d97182c3a689148d6b05b43a6468f849612821dbc91b0e860eda346cb89173d193e59f8b410c9e1954496432389861e7c191468b8e9e1b2a2c1c58312410e2648f845705660e222fbc921099a0d62139c2731095097e22e825e8b1f065c1e585f6866732ac1998cac899720142c7425f8996097a341c919188a02ec2a8467d8fb6272c3ec423f873a224411f40f981f232b233cc4c309620f0a09bc27510950496092813684b30964226451b8256197a200c91903320b94145846487fb146c1fe84010bfd0e1e261860484472d0459f8b911726088c34683868ceb113448a4651827a0faa182c891123908fe1c7891c84531d3c36e412388220c14010805c802f04ac00b8825096219d208fc149023e048c26184b1097e08fc11489208c9b248440b86e68c8b130c25f84b112361d3c1e1453190f614c221ec73d0ca210f2315c1bd0831157e04480870abe0ffa30fc75b0b05103620685fe8bfb09ec1fa8782886f10dc49045f78b4e03c22d4c2c1112113064908747111510de2d488d10a090d461b0805c860b10441a842bd89a61302026c2bd0099067e2218436808f067c0238109006e0c1403742ab875e0aaa2f4c18907321e922f1c27708dd17563f485e28ba3247c15983b8808b248425783910089173e48e84cd072219da2e2c0af0c7d124e0df84928b0723bc24189bb0a29106e20d8cb68927124c28a426b89e60acc2c141ed837e199c0f6420380f209ac10145b58fae16d43f080b10fea01721a8c19908da0d422dec27d0c5516762ea87e48b070bcc450419b849e014c0cd43e9899a0fa22bdc44308210176153805d033107b611d81ec8af32454097819d031d07260e381c90a11156e36b89148a83213c49044d389a623d448e422d896208b44904373832e15042f0411182220dca2a6c21b043e2c6a067c0cf12350fa61f4892084c30444130426d8f96246a030c26d00c114f6453891e873f0e7c490411b82361fe219cc339123d03c640c80f08a3b116443445198e96247a28bc2b30f4112ae1b484aa8a1f225428b450d8e8a1fba24bc79912350d664908359092d14164908519139a143a254c8c1124104ee17c813a894f21d448d412187360482247c1bb10a9123615b859c82271d242bc40eb822603aa0eac1d51955120e378892088f713cc48f4469803a00640d74463898623443cf86b488b71f3c48d42c387aa0b0c0c84455836a10441ef81a309860582169c2dd00520b4a226c91f071225a421c443d912614d21dac921123e1cbc287891d073a0ed2213c8170de1107e13e864287e706d42864327864e246a1f6c7d512290fa62fe81b313a214521edc88712410f0e3978920864f12d40de891b010e0c8c193806b0146012a1c5c4bf04ee1ca21b9c91d0bda098441884fe86db24741f6896707d107ee1cb81fa86a309ec1e842e1826612fc384873283ab32b419e81d4859f05a448a42c3805610f2054c9190566118405442a3871e0fc418441d189da0742132c2730cd104e609c891c84171a744dc869883af06fc3338475122d064e105891682831b8c0c4413b80fa219209cc28b059103f622684550bfd03e63da87bd125903c637786a4819b246422b828d05a501d648e888d0331018e48b84230332106403185fa80c3228c12e4057923a0664236813a807b0b0c0374033849e1c62018c91500ae11ec24786ad00ae01d43bc898d08861e8c052803d08f6123c3ef8081033201ec2eb803d003201840668031056e2462018c0330266110c11d8193004e00c2066c07b0311032e45783e681930b8438f40bf811201aa03ac057007a123423d848f00ea015c01e847b091e021c35a891901c2075c048891680eb116c04486b51232245c44f80e080af015c48c405f833a16f4153805d8106039202bc05704fa199c01e848d08f6120c2478ba709e6330403a8b2d0c922a5412d854304362cd40058c9708ee2aa40b7810f0ca61f545ba8b710a8e2e2c231883703f2032c48d8c83019a017401e807d0106032202ec05d00be199c0ef891d0286245a02fc0e110ca245a02ecd11088609ec618863501e2175c07081a900c2017c19e89170a0a023c48e8d2516fa12a412e8c390e82314c338854f19460dc42ad8cb90aca0a540328d310af603e436889b70e32081c1f9805d04860c9c05f818c81f31d6c3248a950cce2e9c6608595163603e42d1850b0a0e1ac435387ff100635246228789189a3504267832f039e204c2598d3d1a5a34641b78cb5193e) (ReplayFast.packedGroup 6 0x12140088085040b246c3f48450828724840e4804481a7247c06982b31231034e48f8817124213cc1ce80d308ae2462069c44d1229010e0218916810b0a7c1eb4043873a247c021881910361b6448c80d3010a183433a4085902e24840de80851229032606482eb0845021648f88171036246402188190db2034c3068143123e1d34490885710b2214c428820510a6215c0428381084224641e581a703fe175c23c828d012e0b4c41a4205924224643a1860b059e13343ce83810796069c2eb828d019a0ea438b82d300aa1e1c0cc86330846023c1524143923e205c40d804310321b640a14185906e0bf2064c0c91101013e48c828d05160f8c0c48205009e220416b4143924213cc3f4867c81a71d0c3594051902e0e42021c817124206f448f860d102e248448d861f05ee0be43af885310ae1e741c08805071a0e74266891906b213a427785fb0086034c10e82210e460a2c1b981988087187c3af885310ae205c490891b0f3a133448f860d05ee0be41c0838d073a0d6440c881b0ebe246c3ce8805099a17ec27784e90702196417b8373041e0be417b86d91232010c2668919049608640cc828b090a050c1134043808613bc27482f90ebe133428484e502861fd42fd8423066e0a2c12483ee808713342fd84ef05f20bdc48c804312320a2c36083ee80870664021847900a21b4410586090c160a1448a85c10f8218940c24373923201241b9842d05ae0b9c175871e86e7246415780ad06e60ca2312c2430a150e360a183e30909092612480c10719121648c8509090a062210cc24b0432023c103461f902e247c48d83d71241061621f824b01c218a432f818501b9187630487fa87af13340de83d68c1b247c22b8918876724ac38f83b28bef116443f45e9922e2df41e085b1970a099a21bc667006210da07ac0f5105e194c38885f4893b11f459a8653163617d21a5c91b0df6238424e834a8b5715142d5455f8ab6157c2a3865b0b61172663486708b6731a4354455398d2154a2a7c6fd0a9d16b637e8c528b5318d42a7454d8a9a2dca2cec54d16e9002e2a6800a8437086c5b9455f84362dd22adc21b0015138e2ad84e289b7156c5b8425b84b6136a07ac0f509b503de07b855e897312e448f45998b5224821b9c0130b3909862cc8372823b0474130441b8836247a27ac16b09e9150e2e4891e884f109c49045318d6a247a190c32112410e461c889208647233c191451b8372146a128c8dd04a11476298891c845308a449040b78c3e248203fc0b700fd0b7e16f892089270e742494017801e005a101c09b0405076628e891e83432e9c12d8543043606840ec43f98b4e217a078c71b0eb203c20ecc3f903b116ae2a385ac83b307642d588368b6320dc0ec45ad8dde07622d5cb750cb513fe48b8b7d0782152223ec0f50a8510ee48b8b7d07821a321fcc00b16ea151a1f0c91d071e0fd20afc4c3096212a209ac6070875046e3f985970cf901fe17a807e81cf05f40bd80e682230e0431140158c1617bc48a400d801a247c48c847d023623bc00a85a30b4a1d6c1608111123612bc0af8197063606a413083f9026a20fc48a82ff8bc603820afc7030d4a1f340af411191de245c2d185a50582189425887e902221dbc48a411191de003448f847d1232046c48b80150b4616941608625096206f43d7875b0a4a02243568914802b24542d285a30eb6245c48f8397123200c400688ef088609642d580150bae0f8200ac44305820e5c0008197063609842f6811107f2005409a84ff0bc611bc1ea891b04ea0bfc4698019084618aa2d5c0310771046e2d282b90a12046c416459b837a1cc223ec5a30b4a0b043ad827d123e0e5c477859b0b461694160827d00021c0c2e580eb1236247c0068397095e246423e89148b371b6418d83f9002a20f41308135079e110c48a447d8296038200ac4c30e261b5c48d400d8b36246c3a388ef034e16941608695122e0054006882500f611f423f85871229166e09d89168b0f0054006882511350cae48a812902ca0cac44c818e80e701cc20c45818af20a9a2bfc4bd058515de2c387008a4f175c0a185e88a43175c2f44111823a19b408888c2897b02941e7404183320a9c0208374896b06f43064311806221ba08dc11d0622046a251c8050fc10d5e1ab89208837110c0b48500826304c421185e48577320c2c3841a805f0e3c15d82750cd100a6014802f06e90f5e25a82df00620e8c25143c787ae31142c041e18ac607821afc91d051a0b2211ec3c7000618720e8c4bd047a0d7c0e844f5875e1f4a23ac23b08e912e61cc85ee8933248416389d30f2511ce160892082a7247409e83f702a5111649087470dd50d5e1d185f6865b110c27a42fd8a9e30c431a42e3922e133423941e1923607841434215825a18aa02cc059163501ae17180c880b31abc48c805900d6248410a82fd1306245448f876b091a11ac2f7421580b201ac490821509e6247a156c087043f042401b80e8842b01ac4908215122a123448f4215842a06f448b421580d6248448a82430afe0e7a0f0c27d0889070e48d84b90a4209f43ba406b8b62070c38d871d00d60c6c2cd41c38b561d6c2d988050fc502a60838724813b246405482b306f6014c04e835680d70c6c15640598e0e1d0c48d875b12421d6448f821f0b6216cc2d586f1100a))))) (q (q (q (ReplayFast.packedGroup 6 0x110c280843505b211dc3af8143122d00fe48e803f071e247a01fc915007e0d6448f403f9232014c48a891b009a247423381390cce1d6c48f8169088615ec20282bd0042140421a84ff0b6a0ac41c0803f065204a40c78917032a1f2201fc1070042110c029805d007e188c1b48367049a0954045845f05450cbe00f802106a216d209cc9151242246448f8139122d08ae1d7822b099e0aac19781ce887f0aac0e7432f865e01962b980650662349220bcd19075d0f962c58d3e85070a0c2b843b5850634ca032c0650ae10ebe0328d32875b329465d4395994615621c4c5450a910df62ad85468017002c2a343739ae615f21b2cd7309f90d7e6b984de860b35d42be42c99aea13f2155cd7509bd08761c086d109cd081604483fe83a314dc0cb41318ef2081200dc01b026107063d4821c81ef046407b419f82d2067a064c397060901ae03580c8823b046408e419d89d212aa028c0511239066e08284e28303111c0e8415d838213d2089c3950a3504160b184da818708ec09980b9810202760de84b11001019e06186d4809b013448f405f86e2155a026c181122e013427989210cce2344282839d02ba207c48c891500ce017c089859080bf246c0c08361122e013427989210cce2344282815d123224540b4891d028a116440e881f015e066c04e84c700bd019e057824f00ce0dec35c404d833a0134164818105662462033c169123a11642808447087e0df42648066809b060448a804d122e093c057835f075a0ebc155846b012221941b2891906f6014c08280b886cb0acc48c435f922a0d7c1b9891886bf0604159891885e7031c07f42c992421d1c33388e1082e0ed20cec1811236067448e82c903be2482164c2f3096624620cec18112360d940ce823f122a06040b48389123106760c0891b05e612cc48c404782d2093c0234181923e060419f80f10db20d7c0c08919122e03c419f86d9049e014c0ce87430fd2190414e82c9032d067648a8181067e03c40ef89210db2245c48c819d091a0eb41d7846b090a069c48d81970e8619020cec91b027606721afc61d07f10b2642180fa833b11841d085090a3106060c085a110be1d643ae885a8303245448c89170272245c127891900a6245448e814508b2248433388d10eb614141f283fb103e17dc36c808f076203ea09cc91d08b205140b4819b033a093c029848d07460b2409c835f0bee096c2e3808f01c203ec0c082cb0ea5147e2d080b10e31128e3f484a289ff110c0b48461080a046a15ec91d0ed20af403a406786fa05a422c80670a02111c1fe44eb801613fa272ca9502dd12ae22384aa88bf04a428443518042007c00c80af06a1053e0118021017505260a4814f08bd136600c801b0175105e48f841687cb2474288838f09a60f9220dc91f08b20e3c20d43eb89a60faa128c7f104a112e62ba855d0cc9128e3a184a289670acc450449d878e322a0aacb3502a9060609f81810a3d121609d80e088f7199c490439196fa0e4448b41df8cce077a23cc73b0bd10996132818883f70acc27981fa805b02bc01640c381860f42228cc83084910b641585b288430f641e2433b99560cec656428198720a021c8c73b07210cde19b81ae87c72dbc2d842818b5a0a021f0c91f072e186a1ebc91f072e0ce2081c8131a9212ca016c08f020e040a013c027005a0dd21e6c9150312175c316420788da081a10cc2a5043105b60b68914878b08c42e443a98782180a1d2c8930c710e465c2836f87821d9215dc2bb06dd0e0e3a18382871b247422b83e0860b0e741c78304802716843fd400f923e004c007816b097101060568040870b24542218578869b0ae41c0834d0fad0dce48f84610899010e02a804286b308ec099844302d216e217cc7d905720ee448c4269987609a2175c4430f450aee2bb82ba8327245c3f38192817702ec48c42e382c62c6a169c15f11350a96596849c850317246228c4c84e30dec157425b8122014c15380ab070909262d086fe844f246c3ab8560844309f422d42199636136a103c38f0f05081622181330f060f341ce838f0986120c48e4201873a0ce20d2c1bf0da21a620c3c0c30491058e12d882f0ca61c4426c415d902e11ec4904155905e18f407a40d3897e1c2a028c3a5051a18ba027c91d08ae0db2008c9190022245a021c0530c65004640b8921037a004448f8457073a010c21c8817124213341e285388087205c0088921099a247c0e480508023034c40d8011009e00442e681a5102e24840218093122e214440d8859123e034c40c86d902aa1b4410c83cb0cfa1fa4042891a82ab16540df8921012620cc304859504161a7431c863309d6058c0aa86730cfa0a040c3856a809f0f2c08d4011922e205c49081bd102e248448f80430126056c40c881b01a61b6400886990da20864266845704020f8c027815d02b2069c28383810f22121417b8204809f0e7440b8921123e010c069881910361b640d3815b02ba00440498699009e1b4410c84cd04020f8c10384ef09d2115c2838381090a074c1388827019108763d686470a5108660e382e2809f1b44284891703920b8a008c1a7123e00442848917074e2452008c9b7008605740ac815b034e206440d80d3102e248448f86d909de13a422b8093073a24542ef84350a0e10fc1c08791122e13341d381bd009e) (ReplayFast.packedGroup 6 0x224c4358883087a068c2ff892b07e606d432381b1009200dc0374179801e183a0b7c047067e03c436c891904d6053464b802d0d9a2aa415289b7123209ac0a18a95174e011c48a810f16fa111c12e8057106e11f42af82fd188a0674246825103be1074660813b0da2035c36786c91906108402282cb1a4a08ec0de813318621794106821305d20bb4199834101f105363f487430df6238433e8507079605060ff87910619035e277845d10e5011602282f7053e175c15f406980d20bdc24a814c80d3133421981c906e1011e06b8d1102f23304034891b09ee320464b8ba7005a1b3455482a500ae20dc23e855f05fa22142b28c4516fa26dc0878143152a111c02389190b9e0e34153891d08ae0e8c36686d100622454226800f0562142419486c2808f011c2364069827624640bc891d136e050c034891d08ae0e8c018891502d205042264069922a1234034804505ee122c0a6c527053d050615885d680df01bc172853480d304ec246891d074613341ab81c70392171c14f8445028209cc02887bb00d20c7418b82a703d20c4c233842f0d3605340cc40d784a205e4660891d1232349c5d3802d165a1b3455482a500ae20dc23e855f0d9e1b2464b8c4505fa035c48c891d122a123404240d792363204253834b0ea213dc3f487430df623841b58a95110a1db4067816f0f561ea41d786b70722245406b8c3105d9035e3a184570746199c018844d05f2145c2d2878f01ad050e08d86f30e3a2122022c04502860dc61c985c682f3247448c84570746133436686d106f602bc01986f700e905de279876b07c1030e19c8371018502e60168b2d174e08dc59f8469035e05e40bb80b885db0a0430c85f9101a0a5464f82ec893b0a54236c91d1a4e0cc423640fb901a03ec24e42ed8cd609bc420828305d911b62b7877f05db0c14236410390820cbc30a82ed1a7a040c0e744ab8f661be42e34471852a1dfc236c32f01870aac0e74061805a2cb40878aa9174e018423480c3035d036e02a80da88cf02c42cb80e488bf327c1ca841d00b509a66188268877f0efc1b642f390ca02441794453923a0fdc328444992360a8615088a0876b0ff41c1c91d0c2e013c09e887084db0e0c48d422592362cb41128611065a09b2041c443026615fc30240758cee01d2002cb2d00c211a42a586c5000a020c1da40c18182174a223caa9045708ac58d43838fd20e0a186c7e90ac61e2a0dbc789036e0c320cac1950819111614680e0887f0e642eb8124808f0974023422f901a08bc3be43ad865e0da40478614872b327c1d6829504de19ac1418841072910d63bf832e811f023c688400b8a9a002a202c59d00150f5e171859c878f05542ce422f829e136411743738bf2071427b8372878b200c2874337859622141408cab195a0cf419b8390876b04cc04e426984d212721d7c64f0f8a152a1d0c3311a4a1852042c3a701090e561978339087d0dce641880c86e334f41a8436f992e0b5a033cb6700cd0556152847d02a90d966a183648593350c16443699a8621121a8cd4309a90d366a0836486733504164432f9a822112195cd1b1a590c166a48304860735241b942ed9a9211c216cc6df07290b5e2a9839485970dc41ca42bd8dbe155215ac5530aa90416082850284e30f1c2d9425b9056323212ac39d086100a600c832e804700a448c401b8046006a10cc255123d07ee10c81fa809b1e3c64b804c81f703ec11b42499242092428a425588ae0e3c226424d924223bc40b88cf0e8e12a2124c9d10a2108ce1688434845704145c242238efa088c11b420189e617420fdcb8504b907163e883ac833f1afc0d1419b833e247a0cac449079e0f5405284090331059623681950331044e0b28112832b1edc1e8418f9872322c0d6883a82d3247c018854280b72484688891f1a9213cc02d8cc10ad9052648f84570e9900a6024802905ad04c613e8130827f0c0c4904139884a0f140a784d9045e1d9207dc14f0292202a05bc3190ec502b668d83b480cf019c58d819a811f0cc4176407d84f60b0a033c36f122d015e2ce865a809b32b42fc4047852a10842fc402d805a1d0c48f8047100a246428b804d123e00b448c8915008e20143a1851707ad0136163839d0a79011e48f802d0e8624642308053122a011c48f802d123224540268443059e0e1402984610e860e5c1eb86b30a2e02c41c084b105d60d6411d8133038a1edc0cc85810102201c311404792420b1c4378445073a247448b84d308a60ce4023824f071a015c16587c880b73444115403f9242239c2224033815e09c2016c02d123e03241cb847a805b245448c802d123e05a42218461080a00cc48f8915123200b40fd885f0eba1d642ed8012806724842808248805b245c48a891b009a246401f8053123e05a4221838508c212342028033049e014c047851f01f60ec449083a1005900ce0198067124202dc3ad86671042208c100850109fe08cc36c834d06560ad402d40339232245448f8169070a245c12d8461049e014c43f813f0a120ce2016c4af049e014c04180330a3e00b405683290cfa0a7c13b869080b70ac448d8509065201f407282a700b609ec16a809f07a1019e48d84af122a0084033832b053d019e48d827b00cd00fe48e803f071e247a01fc03f100a168448e891512362464233891f02d2)) (q (ReplayFast.packedGroup 6 0x115c2668443072e246c3a1802d0cce00c425d81690e2a0ee400781c90a2e14241c08803055e0dd403a8055059a023403b862f08fe039c0a383cf00fa18ea030cb1b005a2cb455483c7174e041403088370a9e108444285f9013901f613e81c108b501be48e891904022452022c00312361d0c37d845b0f621d443f489151232011430486070b1e0f2c48e84cd0746115c10084a30fc20e040a680b1055e162403a40458006011c48d87430fd2179c014c67f0d0a1a82002c35302ed000e09d8915021e00b45968ba7192e033c66080030c1618243038b1b123212342358005008a00540b4891d1a4a0fe455483c7188a01bc54a8105031e01f406780030c12182c48c813b122a1234235800500de00a41c0860707f205a422184af0b4e011c3f480850c1604ec246846b095e181c05886930db20abc2558001090a052c092827b06320172042c6b30cfa0a1438d82870b8209ec13b831f062a0c2c12384850b8e0b7c09487a503e610bc161407d834220dc2a78c831a22063c21083d90596159403e8d11195632b419e87bf0e1e14ac618856f0c320c141b9847080fb17e407c82951a7234ec22f887b082a06b4118880c80df046c2cb871b0f8100a60018607019e182448c8915000a169c28385970b460f2c11d807c800b04ec48a8919091a00b40018b1b0c0e18242d380cf1982325c0ce8047021e2e9c1288085078a077c20e80f10b1e1b642e084b901a220140148aa9188a320c152840500ae20dc0fc82fd01aa13bc3e0869f048e2a54353806f110a01140028d2508420e54618810f005a2cb45d3861916fa03ea06ac13b091a11ac00a40d18006182404280f10c0e1b642d380cf0a0d021648a8919091a021448e409d8aca1272034c25304bd00a64e586fb11c20502001c13b122a2464246846b019e011c0a1820b002602c42d185a500d2003404e84af02f213bc0018381055e00a40df85c1000212142eb85210296049413d805d03320c1c38c81fd05bd00a6023820b0162004c1578443095e04ec246846b0d42090c01482f7056209cc13b85e30b861c84153858d06ea05f41194029888612bc09d848d08d6067424285d70b8e052c094812504f60c240c8818d00ba066406880d501ad000e48a8919091a04ec2358047041601a400685a30b4a02740228d25095e004c0678143152a06841718aa91982325c0878ba7188a06ac0df86630b822df402b85a707960004381822b106e1f8401484850bae097417e87e902960494641827d04f602ec2108c3103a216d416581c70006060c17641ab988a245448c8047041601a42d185a5013a004c06781430d421c5412186b103560f2c0d4838b090906ae5d3810f15522a541eb8b1b020a20dc48a813b091a11ac2d185a5013a063c1ec81a10a9e02c43aa800d02f213bc0228d25095e34441e280cf1982325c0ce807d03521214284829f05fe09cc09781d50b6a06643a18c310e32320c140824b036e03e203ec443095e169409d848d08d6169c36c8029000212142eb814b025201f20c7c06104f60baa034c919122a1234042891c808b0114018806881af0d9c1878324819f09ac48c409d867e163a02dc8110361011e64b8915019e0e5c688809d12361d0c27b87e9190224640238ba7005a2cb43668aa9054a015c41b847d0abe2df44db810f01ae33040a18c4505fa2a5444284470aca097421085f9052a05bc58d80b900b6327c13482370446180411240b99636150c05c813f1a4902e63bf8065060a073c155832f06d234e469d8615082619ac05c8269193d05be48d86670062003447788d311861acc32082c103c2113206bc397013a246c368891901ae011c4db86cd056613cc1bd80af00660d8c0bb844d07c21c642258291089e0d7417985d7026e06640da826d02de246c3a187e90cce003447788c30d7e0784160416f8f7612943c285ff0472085c0d54151988a1082067c09d12361d0c3f48047005a1b3c36489b7067e03c412884a70ea21bec47086d90b1e0f2c1db80cf0a5a07041548893110617ac31b81510ba9027664b8919027605bc48a848d186209ac0c78c450e860e5c02389b7021e050c04e8397006200340b486b30bae113413b8286813b2a540bc804503962e9c01686cd15520a9402b883716fa111c12e83d90c3210b40a784d9047604cc043809c839734946608d1109ee2e9c0168b2d0d9a2aa41528057106e31144db8143152a043c5be844704ba0f6423e855f05fa068c2b285f901f20a5469c8d3b08be21e4209887b082a202c0d68b1b046e204412d8c310fed06c66188270831f246448a848d02de04ec02386cd0da2063c69281b10089063e5d3802d0d9a2aa41528057106e320c4db891904d6050c54a8915021e2df4223825d02de1234618828108fa157c2a783971a22330409d86d1008e06c40bc81c7110a15942fc82950efe117c0328305039e0aac1978d391a7621ec20a8c45031d071e688826b198232ac656833d0f7e14ac3878c4508420b2c2b2856f060a073c155832f0efe0a541b98c310c3106c6221848d095e0e5c018800d11de1d6c0b4800f0762175c28482ff053e09dc2e183b90872096409783d10d7a0a3c168851d047a12b20d1c231056903e62fc82950efe0cbc15581cf067215bc2b2823106dd01be6558cad067a0ccc19d80f90f6a1ee43df87bd0396) (q (ReplayFast.packedGroup 6 0x110c11d80a9033201c40c5407f847602a4490875b043e037c06c80e90ece137448c8039098604cc34b403987861414288891d073a134c1da400f810a13b41a7835509e20d2404f89210eb602bc06781bf0cce19b4337823b091e02fc01c807f013e02141a484f106aa0d3c2768039124202bc3ad81bf0cce19b4337848f017e0d1c00784c301a22462007c921010e246c3f4834700120224337866d0eb602bc32e85a50c121afc00780c502e901fe10f80df03ae066448c80090146123403f891d074e1ba413280d6818b1fac31f40399242199c11d866f0cda06fc3ad80af007200dc06a8089010e0d1c062891b001216443f4844106ea130c02a86c70cba16943f489210cda19bc1e58667037e1d6c48c808d0bc205cc24140d59242199c24780af0eb606fc336866f017e04cc01b80350476075c0ee81e50332130c106800900fe24741d386e9030e0624144804f123102fe11d83cb020e18c404080a900ea049c2338039006a1fcc0c487e3000220143e385e0801f2484337866d0cce06fc004823b0eb6165c3f6891901a2003c261811f03321e0404684830c8606d416086f5033d01ce48e83fd00e602fc09e83ea810b021406a891881b7033c10c891c81af115c48d823b119e1d6c37d84970f62162406787ed044e16fc32188630b5e19b40eb83cb0b2200cc200873481ab033c10c891c810b245c04f89210eb6033c4778919091a001c0df80cb010a034422180b2810b102c042844881a3199c11d866f0cda06fc00481ed0882003c48d40cb9242001c333823b0cde19b40df848d11de1d6c067816b0542246c2628009001e1104261815f10420b0436c877b1236182c11d8781033202240da87e90d7e05d2007c5910065001e246837b124223bc3ad80af019e1cfc2888321073a208c41084c3089a17bc00786d908860054227845d0542177c0b883e712361b4401986eb0eea1c6412b80910c0a108c2208199081a01c4240840f000e025c1ad409f800a000c48b84f3019e02bc04f80d1018e112c48c40c78e86000c0de823b09e6033c3fa8343072e110c25a84b103c61ab419685d903de07d40638643019603fa068c48f037a13cc48c848d073d027e057823b1236027c1b082ac819f0acc48c40bf845a225a052c1bf037a0f0a04fc91b06c20c9a03fc0a5124101ce084810701fa12dc44b400980120e3448c40098012034406789188013110c0998257008a127c0488921098612fc25b891b0c8a1d0c336866f07962464159807f019e00243c18407013e120c160882106f6074c2d282db08ba176c02a85ff0bc2177401c80730b8a175c1a28136816709540af4009923208ec0228921012212fc48d874310de19140df87e9098609f432184f904ea19bc33684b7088601fc2eb852103ee07ac0f9800909060acc1e582571042095428080bf069e113c2504091888604cc25e860480ff0e3406780d1008a24843ad809110de01fc48d4091871a033c068804512421d6c47780b300f606ec0d38443056604cc12b80d31136246c33c84b702be1fa433682c110420f2c2c885a5053a0244247834506aa14bc21c85e1089e036a068c39d072e0e6449081bb11de1d6c2c182d2819f0acc0b68532811b0e3448e844304761dec0468781040e130c20f40bf84c200e403940b989f2076c26181bf0a21028e38680a30645029e3ad8920814b1d6c213409d923614ac05d87af02c2149426180be811b0e3422040859242118c2134077922e0f045be8b6708fa086c21d807680fb176c0d2407781ea0f8a03ac081020e038a039c91508861342037c91d071e20e407283870c8501b613e86c680c312c42c34057923e00c41dc404780da01ca022c779014a0baa021c32f07420da2014c3290ea9000e48b891f122a000c48d87e90e860e5c22180290c0e010c15c871b0796176414286d903fe029c24387910441010e01486070c1601141cb800312361d0c3f489151232005427987d90db21bb422d87b1047612c42c480828053010c6928003123601bc43b8143152a0684087802d165a2aa415280470416169403087e90e8601141cb8915123205bc6228cc10886344427b8c81174e01d464b80290b822df402b86ed088e20dc22d825d05fa1ebc3d58421110a152c2fc8565052a117c1348237163501d6001891b0fd201bc3a1887702862a540d0810f005a2aa41528061008a0e5c48a891902de31146608d1109ee32045d38c9716fa015c223883704ba0bf421088850bf2159414a80b88087011c10585a50b4600b4030800312360f14021871b0f9a0f2c2e085ed0d421c543588075008e1a84001806112361d0c3f48681023a215c42987a68087011c48a8003008a018448c806f12361fa43a1839702de21dc10580b10b4a04fc27784570886205402185c1005101d611a81c10749010e157891b0e861fa4016850d0dda2164428845b008618cc31c87af0f560dd40ab864b08aa042c083810d033205941bc87848053246c3a186a10b7a00a4343859e80df245448c839709e602bc159837b06c600140078259089a1b6c227835d005a011c48a8061123201a41cb820b0026168c2d2800d0f7612943c285ff04960dd4179805501c20b142b440618006246c0378c451982011448c85cf071a0a9c64b8d1109ee320448a8047021e21dc0a18a950342018410580b1123a) (ReplayFast.packedGroup 6 0x1fe003807f0699020e00380830605027e26685131241026e25886451241026600182c68127196c2d58184800f073c1af80070555023600380c2810b001c1644083800e0c1203fc007067101f60f6892080eb10dc490407383862482038c68b124101be003854080d31c9c490406388ee248202cc4891241015e2e5892080ab0f24490405191ce2482025c9d31241010640e892080732084490403591da2482019c74f124100c640f8920805f208c490402b8cda2482013c80d00350096490866f0eae0f0a010c2e3054a2a5455480590601001e003891e8037325c27b8808802f0e041bd87dc802b12c41cb80170019001e0038916801b24540b58008800f000c25881bd000e0d1c35689148013245411d8082800f0e5c0188919002a0e5c00382eb1229001e0108477155211f40018b6704360df45d38c3104c600c43ad801b123a00342838381123201a462284b10b360f040de83971a22349401380a1054e001c5be843b0032136402482af05ce20dc341804101561dc4004891908c204844078509052d002615285f30eca1864015812b00120834109806b05360904012872a805710b43ad85070006330425881bd0652325c04c827705ae12d448d8c810aca13dc3f4880d0bf214fc64f82950d3219ac3bf821d0ae607d40818419077a34e2013c003004e09f4010800308ee1d6c00d891d001a141c48c83810962166c00c801d00920424157804105aa02ac03c8189025600ac2588003001207c40ae89148057087434c869d115e1b1c34b4027872e001c0228914804b02f40ee4007896206f400389148043001448a401f88ca0bec145804900c5006e48a8003074e246402b80610a11004e0df81bd037206ec49083210eb624741f48919123a051402880e11229003e001847a801306e41774007884608ec10a804a800b001449084f3019e0f840028921072e12c4279876b0f76245a002c005003602bc010800f0886001c1a489170026007c188823b0266034c12688ef001200ac0178089004e06640da803300120294249802480671104261864502be148c0ad866d10420aa416085db0db21afa017c1330476087c21180b88057084404080b8804f08ec0154025898608ec161401f923a004c06781491231004e48b800709da13c42218035004210ac00f8025002608ec099848f0012175c01381090216041c1538039037e01ca013c01b006a245c009848f0bae1fa400f891d001e024c003834f004a182c27684f1069202bc01080cf004e165c48c80cd009202340df81a507ce195a013c91d0c2604c40374013800e10a448b842b003e006c469891d0cce06cc229860b002600143c98649004a13b41a784f10692110c01a80af0042003c04980270f2a00cc48e844307fa0a9c1b6802f0136175c1e9889d02f605f406e403381fe039436880890bbe00cc2914025803e2474003842b085205ac48b8035091e175c48c8445077e059a00fc0050036102c00d8035122e00840038311091e175c3f48133047610ac30584ed069e13c41a48443015e003c0498009003e169438e87e30b7601c401281bf0072040402a80ed0b26045a012c133015e008400780930b2a19e43688605004a195c37b8194803f008400d8007122e002401a848f0bae0004215860b09da0d3c2788005015e003c049831b07ce007c08c886c803f159c0cb86d102b2009432b86f7003d00e6084810d054e11043c083b30986022420482790f05001e48b8919007223bc00d8005049a008422180cf000d00e601c891880e303cc077868e8073033c10c891c806b033c010800506aa245c01a8443123200e447780068073033c1aa82191239001e00380cb0166034201ac355000a006c12680db1231001600284f3003602bc0678917018e112c48c401b9236006c13589188037246c00d835505e20bd406785d7088607b406484308067168c2d28599123a10442fe805c804f02bc08486210a16168401989188037006c1bd8918803702bc11d891b06c2021c10f8181122e0084067862709e200d4324807501c6009c00d4035923608ec04382e1122d006e11d80090716006c0cc40278cce234401c891880431d6c057875f019e2484279874312361b74313401f80e20a9a00dc0b50902006a007c917013e24843ad800f003e14442698505073a0f0c48e8027006e00d449f808509da0d542788349015e123c1d3818900421d6c431891904f2059a010c07500420d1c07280391231008648e80af00120e2c22188390332054c10383830405007e0138037006a24fc0078085069e0d541a4809f12421d6c05784c3003e130c4908649047e2344469891b0886048c48e88911046208436c86870a15007e247807f003e0084083808100ea012c2338863017e12041ff86f7000201f203fc4c3013e248403f85a30b4a166448e86e9112e126c1a380a3123602a40cc407f8a160324261809f12421d6c221876f0266246c34b87e9119e022407b81c3112e00243d7891d033216640da860900fd02a6096870a80ff1afc2f84071888604bc03884c3032a0f52038c443078624742bd840304fa167a013c00f010a13b41a784f10692027c49080af047602a403f8089068e00242218133019201c43ad81090c7e02fc013818a80e306640388645045a073448e84d30e2d02fe2d085b7026a132a038c6050266)))) (q (q (ReplayFast.packedGroup 6 0x14c40108ba7106e02cc0498421011600442cb85a10b4a168c54a8aa900be043c00a83ed01761df413481c5052a09bc48f8915016a00340198c310fee1c14021802b015a015c0474011922a247c002800d0066006c48f800f122a245c1c781330476110c0068033009600440178017041e1cdc20180a7098601b200bc00f122a245c040891f074e246422b838f000a003401987e9002e019c02c809b034e181422280c080371fa40338078802b247c22b838f122a110c007800d0066009409e83f7051a0fbc269806502be1cda007c915001a2464007891f0142245c27b8ba7010a2a541eb865b106e325c2698099073a19dc48e845707ea045427580c5002a007c002844300c60bf46228aa901860f640d1801d016216942d18097014a03440a88c81003602dc02e401d801a2464007891f0142245c0028c45174e004c5968085152a0f5c32d883709a602641ce8677123a115c1fa811500c62aa406183d909d6031417e8c9709ee068c01a803f16fa005400f80330a16141c32086b316361ac43ff879b0432193c0ff8075046e029402d80d08037110c48e8411071a0a9c01b875500920abc11c824506fe0ddc15183f102fe00f40274015923e02d448a400d922e247c48d891500fa03240238c9700262cb400a8aa9163617d40998005016a055420283c7021e12fc0438c83019e24640628085174e123454a8105186220dc2d4800d013a01ac02280a304a2349c01880c3066e014401a86d902a2142c283804d0d4e31143c7829506d61864656801a801b245411d80870bc6024424081e70422108c0068028803709bc13f803a802b018c48f80051229004e48f801300c6001448a40138026246c48b802d097e1dbc48a40139232325c5be802d16ce245c1e0838918622aa423e821b0876135c00a891f09ee0b3c48a8b1b070a02d4099807701a616a46228c81110a1dc4009806f0102344402980bb0412159469284250ade034414a877f065e01fa009c91f059e0e1448b824f002a24741c68053028a004c0c94019812a1fa40334015923e007400c88a480130b8c1eb865b16fa0024223861904ce005400d829504de00ea040c0810ef6033c0df809a804b120423a807b087e0622001c003004902b600180be80ab000c02a402f800600ba053c0030171028e0018248807f000c01f407d800601f203ac00300e901ce001807280e3000c038409d8006193204bc003098102560018228811f000c1ed40838006120a03cc003112101be001840a80d7000c3734069800601a2031c00300c5019e001853f12410166001805880af000c02b406580061312030c0030921014600180508097000c02540418006010201cc0030071017e0018472808f000c0534035800600d2019c003006500c60018030808b000c1fd402b80061b82013c0030055007e001847a8037246c640828101a10056013891a80132d9c48b8b7d078202ba003c1631635000e00180071236021c48a823b05c2245a003c003000e021c48a823b05c2245a003c06500062d9c43b8aa908fa086c48c865b188a24546188cc11902001c14a8917008e2e9c41b8771084a0342003c007190201940018b6710ee2aa423e821b06fa30c448c865b09ae311448a8917008e2e9c2a8883709f6022a003c06519820a640038d250076002448b8065123224545d38003190221dc5548015188a30c45b38047101a02cc30c400980ca330400d4007990201940018b6710ee2aa423e821b06fa30c448c80150cb6135c0878c4509ee2454660801f0b2e2a5448b8b7d0782011c2f983ed174e1544133808f008a1df4033805f018e1fdc14a82bb04de001c1498c970b09001e05680091a4e001a004c009083a028a023c003037a002437d87e90e8608ec0a784d90196027421184c3010210bc3d88496808b1dc45d38138803f019448f89190e8624543f482f909d213bc28386b308ae245c2668003037a246411d84b10ef6078c035801e807721042b983ad0105005658d80f48013000c48a891f072e0bac03080d9002a0f3403c8095012e110c3bc8045026612c400481bd122d002606a804700de002401b8429031600ec33d40d984762452032c065123d019e5b383ed00ce1864117826881872df406140c181820b72003c573000d019600289148087344420b80650086020a06bc2e3174e02ca06ac08109c1034627b884c80bf0a0402f40bd992e02f2067c13304761c24356408d81020232023c0470dc9032e0a784d91159022e27b805e804f32040134053922a106c48a802d00a6246c043823b05c2245a029c91500a6044c48b4053819600cc3f4891501a2076415c8053020e022c06740538196247c48a81d90fd200cc15c819b102a0d642218459114a081c48c80530f6d034648a891f03b2142448c40cb805a245425883ab00c2032a067c53b0fb21f84058811081972454099891f03b20f3404a846e818f325c2fc40c5974e30c413140c3974e00b40fd40a5852a0a6405240bf90ba215c25440bd857a0b6427b8450816b001466040a59a2224746938331014902ce48b8b7d075102be2f9808e81530e0440282ae811f2e9c3b2408d8422076a003c32b011a001c04783e506a102962b784350105028e141832f0105007e1c0801f1231003e007800309310286001847b0f25021600186491241001e003808506c9) (ReplayFast.packedGroup 4 0x130c0018058800f2464007891504760034019891f122e0e9c008838d0012001c35982b10a2e1424058848100f602a43c04007923e003c48a8919122e00440038009001a13dc64b838d0266034c64083a700262d9c2a6843b08ae0e3c622823b000a02d401986cb174e008441b80b30126108444280d1014a00ac018882900821b6400583bb009e1fa414680170c861f74240818907021e040558022801700cc06787e90c85002622b82b70a61001e0088917123e0e3c48c89150886003401980070cee134c04f815f00560f7a003c00d0066003c48a8917002a246448f8011071a08ec00287e9033200dc0038027001201ec05586610d1202a40384009923e246448a8917074e1424006804901c2000406686d90539001e0068033001e245448b80150176246448f8011071a04543f481af1a4e04cc06983c100262cb45b3854d08760e3c6228443000a02d400587c300c2033c04480730f1e1f7419a85a1152a139400380d708f20f640fc82fd186202f40044017923e2454002800d00661b4a00ac13304761dec04681bf0f85004648b89190022003c48a891f074e003401986b3056e0ac428485a50b46120402f889b098602b4075808e8023003c48a8917010204cc0698c810782004c5b3854d08762df448c891f08ae311405a800d0d96)) (q (ReplayFast.packedGroup 2 0x247c48c848d0902062444d84c30105002648a81330476247c2218005001a00cc1cd816b10c20f7400c805500d21f0c04840038006001c48e802f00720e7400789150266034c04486d9123e24542218005001a00cc3f4850700b201cc03487910409000e48f800d000e247401780390db2003c48a8005019e) (q (ReplayFast.packedGroup 1 0x43f4806900f10026007800d00062454003891d0102247c48c848d0fd2120400581a90012168c36c83cb0a19002e006800f0066000c48a8007123a) (ReplayFast.packedGroup 0 0x917000e247448f8915000a003401980030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088060000840900000000000000000200040100004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088060000840900000000000000000200040100004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000840900000000000000000200040100004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 76, 86, 101, 172, 175, 182, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000840900000000000000000200040100004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
