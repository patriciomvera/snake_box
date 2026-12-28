import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xbe15c29847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61742d84b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14624c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b44682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x111197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x10aa13) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11218f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ea1e43a865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x202384688a1)) (.fork (leaf 0x1021fc3785f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1a626c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x10615d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e1a1) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x14227c4b81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842e821) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x107151) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239452865)) (.fork (leaf 0x18628c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10614b) (leaf 0x7506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3746d89b)) (.fork (leaf 0xea1cc32855) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5a034)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xda19422825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f859) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e478881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45683d)) (.fork (leaf 0x10915d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c871) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10a17b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394628a5)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10314b) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d877) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f85d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x11318f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10e1ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10815d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d452895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5282d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x109151) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee19c31827) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a473869)) (.fork (leaf 0x11018f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10714b) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0xea1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10e195) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x17e2dc53897)) (.fork (leaf 0xee15c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x18622c41803) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c428831) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x15626c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10d197) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e22c456831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x19226444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x108133) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1412e423b96a2269411d89a886570edc1d9825c86530eec1dc825c864f0e1c1c48260864b400480842ad855a38ea191c2ad1c710c861568e36863f0ab471a431d855a38ca13ec27d1a9d0c6e13e8d4c863309f46a5431784fa352218ac27d1a8d0a0e1418d4086170a0c69f4303850634f2176c2831a750bae1418d38850f0a1c69142e7850e3482172c2871a3d0b8e1438d1c85c30a1c68d42df8016344a16dc29319790b661498cba85af0a4c65c42d5852632da169c28519350a2e1458c8a85a30a2c644428d851a31f214ac28d18f50a0663682950502317a167c29518b50b365a086d485832d143494193967e064a15fc9ed180e27c215ec3390ad50aee4c48a1f13d50ae6392885e856f0f0412e42b3916a2a3446f42b184d21b1c4bf86ba855b38bc0008e30855334943cc8d268547208c4128827105209944b6896f16c10a7e1028b4a853b0524017814e853709a44be899516a20a66048808a851f324c64a82898da22d32143cd1704d63462141cd351a6e06c65a581b084ff34945cf8d2684fb350c1378d4484f71c645a741ad9a06340466b8b9919b104ce0998cec8017002c67e8ced04f2002c148829319fa06b46568cbd199e002c149828519fa06b467f8ce519ce335c66c8ccb19760a64655427999822e5466141ad99da328c5c38ca480170a6c0d68293197e0a44658828f19420a2c648827d04f609fc141828704f2002c807900d1841002e0058c2e84f309e461e4287850e311a141c28318a909fe13f8c6484f709ec63a427d8512320a0d6c29305220a14145828d19a633546608cc3197a32b46578ca3193a322c63e829d050209f462e8c5f18b231340d68c4a853b31b40a08c6685370a4c148828519d233ac66b8cd9052e333c65e8caf0533326c6498b8119290a5e66c8cd719822e446614295852a31241338c4a852b09f46264293996609b465a4291850a0a3c64f428585220a4c142828104fa31bc6388c6918ba317c62c8c4d0342312a149c28d18fd0a461458c8c851f0a3c146828919010a3e1458c8e851b31dc0018c78851732141348c86851309ec1428c7284f709fc13d8c6284ff0a0c13f8c5285070a1c1418c44850f0a1c144900d2016307a144c00b18590a1e13c8c3a850b09ec1408c6084f709fc13d8c5084ff0a0c13f8c4285070a0c142900b20123072142c00b18550a0e13c8c38850309ec13e8c4e84f709fc13d8c4084ff09fc1409009200e306a140c00b185109fe13c8c3684fb09ec61f827d04fe40148018c1684ff002c612427d84f230ca13dc27b04fa401c8028c1884fb002c613427b986a09e65a18c3080172cfc611400980122f5c005427780122f54005427580122f4c005427380122f44005427180122f1c005400780122ebc0054005800a2dc4003426f800a2dbc003426d800a2db40034003800a2dac003400180022da4001426b80022d9c001426980022d94001426780022d8c0014265968a2d045ae426196862cfc5ad425f96822d145ac425d967e2d0c5ab424b80162cec0044247966e002a122ca390015090e51a800a848328cc005423b91ae001a11cc8d1000d08ce453800284632294001422f9146000a114c8a10005080644f800283fb227400141fb9132002a0fcc897001507963d6800683bf1eac00341db8f4e001a0ebc783000507563c0800283a71dfc00141cf8e0a001a0e6c703000d072e37f800683931bf400341c78df6001a0e2c6f9000d070e37a800683831a9c00341bf8d4a001a0dec6a1000d06ee34f800683731a7400341b78cd6000a0dac669000506ce3338002835b199400141a18cc6000a0cec0070cc200120ccc0070cbe00120cbc0070cb200120cac0070cae00120c1c0030caa00020c0c0030ca600020bfc0030ca200020bec0030c9e00020b8c0030c9a00020b7c0030c9600020b6c0090c92002a0b4c0090c8e002a0b0c6370011055631a8008828f18cc00441458c5a002209ac62b001104be3128008823b180c004411b8c02002208cc5ad001104562d58008822312a4004410d894e0022084c4a5001103fe251800881fb128400440fb893e002207cc49d001103d6198800481e70cbc00240f1865a0012076c32b000903ae194800481d30c9c00240e7864a0012071c3230009037e190800481bb0b9c00040db85ca000206cc2e30001035e170800081a70b7c00040cd85aa0022062c2d30011030e168800881830b3c00440bf839e001205ec1cd000902ee0e580048173072400240b7838a001205ac1c3000902ce0e08004814306fc002409b837a001204cc1830001023e0c08000811305fc000408782fa0002042c0c50009020e061800481030304002407f817e001203ec0bd000901e605d800480ef02e40024075816e0012039c0b5000901c6059800480df021c000406d810a0002035c083000101a6040800080cf01f4000406180f2001202ac0770009013e03a8004809b01cc002404780e2001201fc06f000900e60368004806f01ac002402f80d20012016c067000900ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d542b48567178218ba329cb4b034a084410643c9858601740a440618976097201cc06100720f2202ac05504c119465aa85691782159a306c60d18d50b5e16b8cf488cf119c7ea464f88ce3f4a326c2d719ed0a3e1478c96840f081c653464b969a1b34324cb4d104e2002323cdd51056375a322cb4d104a1e4c40246439dea270477b46418596125c3ad814a8c7f281c28889ed11d2097a31dc29d04c118e6477834713d918de70a82cb1c2518d66f18dd5175a375a319cea312b63a9208fcb4702422e2c08f462f91de27aa316c3110a5918ae0d7852a8c53021c14f462785f62d42312cb55098e188e2ca85608c43286c4f5461f969a2b9440688008c3b117c23983a1057d186e3668a150b3f0d942cf82648417082c5a5461985962d2c2d08063053d185e0d58b4a8c272bbc5758b608b132bd457c8b5105f613da2b0c569177a158221bcb4702522dd409242df85f6175427b42d98b3615b2165c2cb16950b4e21b89c116a10a5e25b857509ed0a4e2d085888523099c33842878a660f2a142cb4d100a2fdc4004283969a2bcc3c887fc84ff026406e825c84fb25fc4bd825e826705345c28152825b108c20f8b5e81df27bc60489ea801709fc309827d05060a2c699828705b20b4c005828505220a4c6898d011a2a330414b812d198633046818d0119263254077872f168d04b664d8caf02663304680812d194504ce65e8cab19763344672813319f10b4e1698ccb05be06b467042d985be06b416c8ce519f6002c68a46139aa2356a13fcd6f1ada184c6ae827f1abd184e1458d2f06160c6c173cd511ab10a2e173861305ae33ec14582d919cd184e68882d719ea33b46878d031736340216bc28b19c6338414b828d8502331a145c28105a63332140c2d70c26185c145828d0c1a0a0230bc28f1931184e1038ca88c1b319c0328c688c1338840038e228c0b397c0028e608c0739b44778e6e8c033cc424b8f2e8bff3e9c2a88fa88beb3fc413b8ff285b73fe40048ffa85b30b4c66882db040e0a4465642d385b217d414782d28beb081c655428f99262d3464a828f072e2d1a2f3ce53062639422f2c3a104be23ac4f545d9969a2bcc2d9c7970ff916be5a585950b560dfc2d6c1a70422082a2d5cb4b042a16a602b8376840f328c0588ca4840b2d2c10280a1040d16963418a0708c5167e459891c8b3b209c4128364877b200c5a642b7877a0ada15ecb550b260af22c7c41301c610622c4c3110a45161e39e8b4680cb01945a545838aee12e427b4581896613e42bcc5350a6e0982266c4cf099a09722b5c96b12e209922afc9a516a1156e2ea84b70b9515662ee82fd14ae13e22a8c57916a9153e0c783ca86970d2c2b3454d8a6e063c27d454b96aa15a45df85628a9314dc0c784fc8a8f0c2429a85458a5a2e8c2934543943628945b0451d93261ca44f545178fd21fbc5b043a193260e8228acb4f0f72215a289c8e704bd14464c888e713d9143e388899313d9119e7e78fd108ce2bdc5a8450786ca0994455891a89d3164c28344a3969e222442c449990de215a1e6c9cd1392099201acba1041100ce41a8b60804f362c6cf4025804e009401f84a309d2054401a804700662d2424c8b47079a12845a3450b944e27da283c311070914164d68b508a072d5426185018b2a1342279c201045e245224fca07093d13a62748b4e89e32d2c1068ba306ed13a65a58033004e2d1c01284a3006a2d2401f886f09d22d1c245840689d3054c16584a089cf1ee426ac78f0f0d134e5aa856117961592243cb550b26121a268c56116a912d67dd82731f79101e5038406895b3bd42138ef689570b0c0a944a996122c441e744a797060532252cec71db909c679e82711e7d126e7ed849a894700d401f8033004e00945c284a3169e22245a38b49169e1c2c437885889332d2c24c8377041a2e8a203c8e3080d128e5a58b49168e05341658b4f10de12865a7871710b1127e38b849d91c627ba21fc43f1fc9126e21f8fe2890312045a84499911e2d3a248cb0d160a2d82243c4af0ac1120e586888d1671077e5a487d903be1f5a240c3e9176a0faa23fc26506ca2384455891888fb2d2c2cd837688db09cc23644759f0e14e47c4446d8ade14c42c485b088cf3f3c2ee8fd088c724546018912887f3f7c13a8fe0887b239c4c888ab115110b61b38ade881f263c207438992ae2ab448b424f8362093c1c4442b91c60eca207c98d04bd08361068b4a880f1c341feca2713dd0f8643c8b4c87bf07340f28264879f25544ab8b60879b21e45a643cb89f62ed427e43c9835e165410743c3928e300c4a243c1968e21bc1cd43b993261c4435d43b78a522eec29543b39312287c4fa43a7962a20621d0c99104bd0e7e13a8604873b2384456891487372d1c50387170e6d0e661328365118225321cbc0970da62d421c8c4f709fe02e429a826087172d2c0d78595053d0cd61a08334812702440498af516a10e2658b881887072bd45704381831e0dfe212842104c10df65608377840e2d2a1b9caef156a2cca1b6c009157e2c3459c436b95d62c145734369929230044a64367948e292412f436592b2254c13243618d02256448c43558962172a1a9c73b168d0d0e1e483cb04b90cee39f8b46866b0cf412e409381261ff2198c6d30d9e2d1c094832f82ae0564130432d878e) (ReplayFast.packedGroup 6 0x3b4477546d59da23b92369cea91d7d1b4673f8e928c1339fc74c46038c12180a365cddb1be11b066ed8df68d7b17d46e246bb9b62371231bcdb11b950c5618a8d9e85c30b846be460d9ac635f2302c2e11aed179e6b18d76863b0b8c3728efc85c70b3c3718ee6859f0b3c36a8ed2859f0b3c3698ec0859f0b3c31b8eaa859f0b3c3028e94859f179c16782e3063a39122f3c5e71d010b3e2ff82cf0da238222ffc5ff0d9637ca2ffc5fd0d8237722fec5f50d7a371a2fac5f50d7636ca2fac3150c1a36822d3c001118e253c47b88a8862b0c542ff8d8c862b0b8418a8d78853309a4009832905310b8617582e11ac9139e1358a4509cd093e05882cb049d12d643d827714222ad457f8b3288cf2cb436b43a58b4e0e920cdc5a703350d5e2d38356860317f4180428185021bca147c28119e20a3c2fa8d0885d70a0417584b519e50fb61f684668ddb0fb437646e98dd21bb23a1cf851f2d1cfe7c18f968e7b3e147ca473b9f063e5239ccf591edd1cde7ac8f6c8e6b3c6c19047339de63c22397cef11e111c9e7798f068e473bc478347199d8e3b7a384ce9f1d691c1e7508eb48e0b3a7c75b47039d423ada380c3171d150ab66fe82ac8dff37fc15646fd9ba6379a37dcdd11bcd1be66e98de88def369c6de400b8016366237ac00b1b2d1bce67882ea85031bcc1408cc88de7331466f42db9fd20b6a18dcfe705b50c2e7f48fec85cf3f9c7f6427984f2360214ac2791afd002e13c800b1b050a2e14a8d6684f31bcc173831b061609e41458d308de70a546b546f1852a35a216dcfeb05b510fe7ee843e88cf3f3423346ed9f96119a327cfc90c9d1bae7e3864e87db3e941f646e99f460fb21c0cfa1070118067cf838086473e6c19143219e5a0c8218fcf2b063d09c679482710c023cda138c2711e891b9677186e39d9e1b5675e86d39d4e18de74886058bce39f218bce4d062d0c0e725830285db391c17646039c860b8a2f3c31d0c06181472085e71ca918163028e628c07180c73842ad9c220ab216ace0f05a90b4670582d08c13381c167431d8da20c743048e050c6e385a304c6091c491b466f786cb9bb21b066e186bd9b5e1aee6ce860d9b1217fe6ba831585c23582175cd07051d0b862fa85ff062a0bac6948d0505c117fe6a88d528beb33bc25accc519b5081e62c8206864b315c10342db864a0b6c2fa8ff685b70b6c7ff4325864a12d42fa8ff4896b0b6c7fe43ed87da3ee42ff8fae87db12d47e1438187023edc2ff8fac870312d47e0432386463ed42ff8faa864712d47df43218642180479d432184e23d2218fc31f0c023ce218fc2711e8d0c6618c86011e690c661388f42862f0c5c18c85e71cb90c663028e6a862f180c73c430386060c5c2f38e5a862f181473443038c0639da176c2ed0606179c72c43038c0a399a176c6031ce90b8e17182ed0bce395a176c6051cc90b8e3018e72855b0ab417186371c3d0b8e3048e2c85ab0c8c16a86371c390b563048e2a85a30c8416886371c350b463048e28859f0c7c16786371c310b3e3048e26852b0a5418c82791a5a0c0a14acd511aad0a3e147831705da0b8c695428f9aa23552103c2d5040e0a3c1688295059e183211ccfb10b2e3eca06ec36504ca246c11c894a81b7036c5a880d701ba0fb41c084f6830b09ac0d481848d73000447588c711511ade13486c10d75189e5798af915ea189c27f462d8bd618b2045c269019202a4045458995e6162226ac26b09a9153e29b854e890709a404883af011510f6000843c877309a41dc40098012120a159c00505651ad65798a4315c115862b08b548d6710645dd841a85631ca415846b1809e00dc0a946af80fe01c420b46ad80e6020c20b46ab883a2e1420b46a9968e1ce45f1833a8d4f27b45f989f48d4b2d344028be51005129e2538150818f09b406346a390022d32350c7ff16991a7e4028b4c8d3b1f7c5a443e587ca2d4234dc00111511a661398aca84eb09d4595463184ee18c2092c125168d1a5e39b8b468d271ce45a3468d90b22d3a345c857169d1a264d58b508d0f269c5a8436d944a0db2174c00105d119f60588b450dd919de4d48b508ceb09ac0c243e387c62d421f3c3e716a10fa61f48b508ce70fb45a843eb87d62d42338c269011504a60948b46824304845a3412382462d1a093c127168d00c61338030841308245a54333800a0cca2d8c2730b6107ce0f98b4883db07b45a4407b800601ea0f7c1ef169107c60f88b488ad315a45aa45638ac62d522b3c56716a915962b28b5485bb09ac3c34007800e0b72337c7db169119b63ea8b488cd71f745a446698fae2d22333c2771665199642d8b4e8c9b1ff45a6463d84d21aea29dc855169d0b96004863c85af14ec29f8b5e851b2094410404b80961a1c5a4427985ca09e46858d031a020b5c13c8d0b035a34046818d0d0eca33b46788cdd051a330413d8cc285af057c5a342798c9a0b5c67682790cce1934332828d19be331416a8207051e0b4414a860d059e315c5bb8c588ccf19345a38cd919ba1994146427999ae337413c828c8ccb33040688cc2879b3bd41e68ef68cc72d3c43785148cc310641bf8423083e08841128b5e83d707ac5a4465f94061c5c15f465d868a0d2412e465b8bee06bc149465981ca038412e4657968e21a436783528cab27ac60289f08c5f))) (q (ReplayFast.packedGroup 6 0x20b239ac2390fc90c963ae873486330c943ae8318864708e419142718eba09c2378c2a90de1180e409860285db204c176430390260c0a380c8130e010a561548294921b0aa414542e1840e0aa41704279855209e2167c20710260aa41678ee48d7b0aa410386bc8bfb0aa410385fc85c7081c40982a905c5181610382a90c0917fe15482070bfd0c56154820706290bae154820705d506b61548207035917d615482070bea372a37bc00b0ded1ba611c86e887db08e41f646ed84721bb21c0c2390701180611c86008e730c9439c4737864a1cda18fc75d063d0c863ae8f1d0641242e1928f548e1f0c947ab45f38e1e1c4c12f4591942e199a17ec8bb05fa2d42247c5f30b22123c163861105c91c7e38f899313d524261878412920309842bc82f909f123ee0f5804703e123e65a882fb08b60ea41f2405f8926053c0a680ab00be097247bcac109a123d60938b73024920e646388388cef1a1c5fe867691e7260c4c2825e91e316540d5829e91032bc444048df819e053a46ecb5107520dfc24048db96aa166c26848979406225a1cbc3971699236658b8ade91af2d4422f84808ecb340c3b28d00851f2d4476684ad051d21565a784a311122fec42a48d590f219a2469c207055235cc18a48d191da233e50f89f6918323a445fc9ff13d922d65aa857d0acd22a611c8f8110ea1d0c3768601114f10fc375849b1151214647088e504bd1bd64338b4c80170aa437a88511ae2205c453800a90a30a54005481784323572192cb551e9612f47a642a99a4a349c19282a916990c960c88b48847308e45aa4207840e21445a386850649204e409881716a11d767908f1f0eba22ae50c8b4691533fbc16d48a7851609e2452c3111147164c29141c3969a209c32481c310392286234847116bd1dd61088774913f212c3da826082bf0c2421086aa821f340c0af8d00820b043c08283e4913b017c44dc03b00611f463c686688ebf2d1c3af867f0fa222665f086928fa31f445a348978d9e157a144c2890d9e120244ac79517c21e82029c02500a600c2101c5950ad907fe10181ff0a551e865a688250f411e565a688250f2a0ef2186c2f30619079632681e50d450c3618682e8912715e41db48918aee158a3f4c3650fd20992447c5230a560c24443c0bd04c120061b28800910b0d9413288b51239220651e8ae28f6f1edc48e483192b220c243dc5ed0b95027e04f87f090ef15bc5af43f187e60fc42a248759f2211d2439cf7b1f1921766c282271b0d216e0d38537076d21660d8881e906737544198dd690af35cc2f34853834e14aa350cb4d104e1b34140428f9daa3ba477f4281969a1a845fa86a2835b0a040d6828e90a30c9402582068fcf36143f38d868d5b049409086ad007e0982427c125007e0482425cb51012a109424042199b0a08646c3442f9dea10bc77b4849969209843b4804103e5149e2938bb90a55210e5a487930fce19aa17fcb5111762cfc17f48418162206241fc2e7063520f66d68db49077233c20e41c7838e208241bcdd5106e375a0e3c1c7038619da0edc81d03b6206241cc8ad0d3520d605180c690631a0455b87da905b3dcc23a873b1efe3e443f248179c7a0bf471f475d9e3e1d7479048139c7a22ec71f47e18a661f82402c8b914b1200e19781228fef208c3fb480184ca167c45987b797ba246a0bdc8250f6d05d66818d0102ea05ec13047ff85ba097a3fec30f0a891fde4148b608feb3bb478147f1811a19c23f7cf031e2d1fa645a8918838319a40e0866a85a70b4c13047e58dd2180421f86eb05ce126c18d47e385ae09823f0c53116bd1f7e41382648fbb1fb433647db922e2ff448c47d98d8e18f23ebc6cd135d1636298858d0a551f5641386e110391f4e361863c8fa319fc3af85868f9f2d542bb854a85b315dc16c47cd968e284c3418b470d9e21e434b47cb8b3613422eecb030bba2d423d2cb510d9a1e923e4c64d03960ef22d1c3690b451f1e2cb859b12891efe11b82350eb11ef62f585f915bd1ede3ce881e8973175425c41f3969207b45ce81f28f6b2d4417c84210ce51d3e1b288310e9d1ece29d8bfb0d191ec624580cf08ad1ebe2818b4a8f5b1eec3dc825e8f5719ec14847a9835619d22d1c1af0bee196c4a689490626168c29147a796a21b1c58087a489ab1ee426a47a596a222e43a247a384ca0d94461894e8f431e5435042cd96a2025c166479b947e290412f478b915e1a6a3c4cb510d9a1a8c0e786768f0f15d42b146df8dbe209c4108bf910391e162ee85d515c91e0e023804f024d1e0610d822106fd1dfe5468a8f04c916de2db84b8812f025c3bec289168d1dee165868c806b2d2c01a8376897317745704061897201823bccb510ed61da404a848085df0bbc1744777861e0ba23bac18f03e11dce11b823504b91dbe17982e88edb2214430868c8ed7084410a837e899706a433a44c98996132412e47698422085413047678baa172a3b1c21503dd00f601e80308ec31c7431e475d88e628545a84759869a0d3c12e47559486291412f474f879e20b41b2474d94861d2e462869a8e933c0c78284ad1dd23b2c76a474596a227fc2af42bd8aea2d5425782bc86e714cc2f0852c84ef281413b887b06e504a65a3812916fe048a379c5750672159a372c09502490c667a88f2506311b8e77d8f0e8daf) (q (ReplayFast.packedGroup 6 0x26a2416c82d0c2a17042e28971135a26645a649ad83162d224b8c67503562d2a41dc419176e105a416c82d005a16d42e1883b135a2d345a7826b03162d24433879912e219345a883970c3a0fa24d6c5c10b8a045a4d4cb510ce62dfc1f34971969e1ecc3cc886704d60e84116880d077920ee30a882d005a16d42e085bb0b8a170c41d8af51699232e17c8260907709ac1d08b510caa125c4658655092e239c2888a090ce60bf434d8b4b1076185c2ca811709c614aa465c25f0c3a0fa41cb863d01621b9c20c483b919620ea416c5c10b8a2d343258b49031619d441648bb96a20bec4274499969e1eb424c484f96a211bc339464b82fa05bc3258b4e905b06ac5a5477d941227b2061c0af083100b60618615005a2d444be89ff057d17965a785e503162d34363864b16910e5e1cb877c81fb2d242be80fc8c97219c3d6868a845b2bd457441eb845a2d2a0d1cb1515d1045e30b867481fb01240f540c3805a2d445a7872b0e52030c1b38b4d12fa2bd458a8ae88187030c01686070c1e16d42e085bb0b8a03f408b81ab1695045e29584db0ce903f65a7872b04d61ca412f80fd0eaa25c40d58b4a81fb2d3c38b8b4703460e5c07e81ab169503f65a7852b023615e42988b4b0412045c11080fc83472d3c5a885e509fa13dc2bc88bb000603d45a78717168e2d444be867503460cbc5a68af5105a1a1c32581e5109d25c65a888b112fa148c18988eb0d3503f607e8b5e92db06ac291484f939e0992416c72d0e2e2d444be8af510da28242af45e5831a062c5a48b4d10ce139657a864c88db015c130435d80060992016c02d018505de465869a81872d2c2ca40c18b1604b204bcaf315d1016615d8a1f009b23b42f2402d8186025c30a86070c1e16d42e085bb0b8a170c060837f0ace23bc5a7802d06be0d74490897d13fe197c0bb89ec805b159c4b88b49018227241bf88ef04d62d3c4d4895d0e561ca412f89cb00b21c9438b8b4706fe22f4394872b0e5a108455988af105a0c4c4e681170d5a049c025802d009a24544b689ff0b621394490405980b20f4439288bd0e5a1c5c08b884f024e00b4026896d08d901665a7872d0e2e13dc27f8087135a01624d4c971169203041bf89b70cea26a24e6ca0913ea248c48e49b7969e021c3d982cb136e00dc31449cb90ce2d324e4c37f11de2d3c15d83ff07ea1cb439288bd053a05445bc8b4a938f1c5c0bbc72d117a05da4e2ca43137508265a5820916f2082a060c0c10cea02dc5a5820916f2082a4b8c971031619d24e1c72d117a23d24e0c717137b281c4f649bb91ce1e2a0bbcb47008611bc09340c38c2a2d3c303860f0b8217142a98577169205dc33a8423137a05b44dd87b30e2e1cb43928b471266270405b80c306fe00dc09949c184160ad45a549bd8ade04b24ddc9b70f022d2a4dbc2cb041526c61158260935b011c016820893572d3c16587b282ef2d342bb8b4901820dfc4cc856f02ed26a65a581aa93332d3c4338b4707821c5c50386c30d1614443d64997941227fc1f245a984be0d9c46588e70d35045e38b872d0f0503060cf8b4a812f03042bb80c10aa6181c30785b50b8217145a78b490dea0f5c04b856f022e2d245a781770781045e2ec811703120dfa08bc67509f203d408b43d390d21cb445e886c845b015c0c3c2c3053d05de096817704562d3c3968725030d08ae5a787b305962d2c11085a8830f04b40c380571695061e09982b51695045e05a826081830f5c04b8b4f0b6a17042e281870b82030430a8b4f04d60f4c1eb80970c0e183c2da85c111de157408b836307ae08ac5a58225044204b2115c22b012e2d3c37a85d9052e021c5a58057041108ae5a4818b03dd045e5a68117168e08ac396815910da26642ec84f709fe021c0c58059008e00b4104422b84d6025c08b8b4707ae265c5a68b4f169201043b18979045608b409640c18182159a0c3c18716921bd42ec84f709fe062449743c1968e1a0c1e04187830e19d41bf819f1695061e0c3837e934f28f44d2cb1315d1266e34682cb041922f638b8159168d10f645e843c81832d2c2ca405982362d1c0ac88ef002e003c094899b01820aac4d282af022a01624d2c8ef002e003c1558b5f055e043402c40c18182082a02cc35700f601641a8499b823203340964999968e2d2402081290542062c0f7822d025921b65a3886710da2d240208122932f025c5a786f50f66176416584f70c52021c4cac03704151d8e5a4868d16960b2c10a81ef010e082a08bcb4d169e1c5c50388690a22143c4f6868b04be2b545a581b30f7619341cd8b490322045c3b14985969206440f7497990ce21b40f6497183562d2a4b7c4a105960dda4b6c133018204b24b1c14d00e605224afc999072e0fa24aec72b0741254649f829d0b1e09824a3c6331d5914fe197853f1265250658a8ade927f055c052814e927307ac05b81ec926b238c50389ee9267056c0ae8b5e85df0eac18782ee925f03d41304483815a120a216cb15085911ce22f847311c627d2496c10f05d5249639087bb0d221eaa490cb5107c62f141f2491f944e1c944f549139412125c21d89f490a3033406083768fc72d2c0d3821104110286291852d01421f8a416c7550f151f965078a1716c11d7617e88510d350a2e1548d7316962d246af8219051635ec6c742398472) (ReplayFast.packedGroup 6 0x129443e87231d360c94758873b1d8a287439a46039466180a542ca3305a91bfe51986fe927328cc156429d89160ea405786b3053a0dfa401cb471272200a541c61315c10fae5a8826106fe0bd41f5470d8e1a281c4fb45d3872e18f220bc419082e125c189894e8b9f173c2e9821295030c4431680b50a4518c62e9863094ff2d1c020812894fb2d54261856694f726244d64a7996aa12bc53bc5770acd094612a8251053d29d60d7852e94e71e7c0d88117169529b620e8077082529a62f585f915cd299e3418b4894cb0d1c2cd84d294c71e344c243b187520ec415f438392fa0e0a530c98915bd20f66f186350c8e20f252fcb4d0b3a1a9252dc0630265295e5888ae48fb70d942cf86810fb512f625e8b548fdb36143f68d8692cb3a8c4b28ea494ab27fc47189f48d3b1a745ee866a832306445a64a53969a1b1c326486390c621c45b04a5182e205bc3958058949f001413248c18e5623022c9c5930a5d293605c84fe949706bc08b4a3b8f3e0b7251cc90b15bd28de2ee85d515cd28d6057848b082520a65858829103528ce70182a71c0109e613c8d731af528be75d8eb9076226045a84a2b969a2bcc32647ff8eaa1ffa3bec45f0ef91c864ff8a09031a03ac1f242998b820a6238ec71d0e42097a109c21704262d7a514c48b0539149614985a106222f242924a1d9db23e447768f7f1e062804299476384fa1d8a4f8c1e504c9271658a817b0fbe207a4c6c0d1074227aa321ceff1e02190c77086d492170ec44be8b509177019410246fd9f1a0e02112c97d0df9087610e822506fd1bf65788ae08df31bf437c8dd51bae37345d68dc091370ec41d486548fa327fc4be89f68e732d3457987c883931a4c0e486968e6f034434540c18b320302387c89b1692099c018825f00961f4231dc2b70916163c31d432186421c3a176c3210e6d0b4616882ec852b0a546c9427984f23652387c70f0e710c5e3878f6a84e309c477d8f1486070c0c40983171d1921fe1818e8890fb0c0c743427184e2242a18fcf19063d0a9e43e8b4d10fe0a9c5a3487d969221f45a6452b804214aa44ecb4702b2170409347898f122d32116c97d04590d461a88b5482f30efc0bc48958bba22ea436c86910d914fe2ee853e8eeb1dd45a44839819622723b7c8e110711db644a8b4c8e9b1db45a746f3931a1d321a0c6f316a900f61a0803c896712cc187876e8f0f2d5419f87868c5717b43154299801a0a6219ec05d13e10bbe19e84c505dd1ea64c889c4898f131c3d446778cee2d4250bc6bf0db618f23d9c7b3169d1d863c687b905b91b6636c86bf0ec10af615e8b548c1b1bc430646e58dca2d1a50acaf515c9283e58b8ae4941b0ba412e488192ee2c4c4404a0b96aa0cd42ba856294033c5c18f457f8afe14c427f44c18f220b7225fc4bf098209724fec6c7117d09ee246845681a3034413d8b4693e7053c5bc8150864b0c9439b49f18196226a4f4c14f16f6054a4eeceff139b242c7898270939721bc34545179b0a145c6c3440b88163b823f7c9cd057e27fc4e541df9dda1fbc18f416183be0d920aac16102aa053a4eccea317863a92371c6e30631100e2018ee093a7124c0318150939b26041d68b5093970eb45a848e99382144e474851293932d3c34682cb11122d2c031814a90cb2d3c44188650d1926f65a7853b17da19922eec5dd169926de38886c3117d23d647a8b4682f30eb45a889810cbd05ce3f0817302f215e24d2cdc10c8e37246ef48d596921a0c46a492d968e336449645ad8b5a2d2a38dc71b1379265615d8bef0765225e4fa8bef13d520d657a88968a570cbc41a40e78a46039c2954971930e262c12f48bf93161b9c31e46178c2e186216bc15b02ba0b5c197484f8e4a213a43bc57310ed18d66f286351b823722435c9ff12fa2304288825e8ab70eb42f7855a909f26245118654905b2d1c43c882c906f25f445f4777898a1dda419c833106e0992416cb47140e1a0c349479992fa1d8e50189ec809b01344f5472d8aa60dda314c367134906460c887991691179605586708b830324065825c8a7f2bd445d45338e1e3da2235c3110d550d5e4358aaf0ccd0d462cd86f2822f1654291402d8b2a14aa00bc615105a0d442e185c50b7617042da86150c0e00b44168117002e19d430b4351969e2d1c38b8add1382301c32a43318e561ca412f423196a20be44d4422182922e2c0a5418d941227fc1f44087969e1cac325401795ba2b4c1358b4f010e11ac396872b0e52097c1b38231031a14cc5a78b4d03162d244338189010e005c0078b4b0b2a14ac10485790a6a136c02382210ace0cc415582af06ae22941a845339352138c2958595169511ae5a782bf141227fc1f48397031b2d340c5818d1692219c3264117905a2b4c01686070c1e16d42e085bb0b8611ac2e085c5022d11ae0438b4f1696179438b872d0e561ca41b385950312062c0c6858d0a5608245a68b490a7e14cc2bc8221008e219c5af864d08d60e5c09345e58c52291c2f28b5105f6213a314cb4b010e2d3c2ca852b0a4602e4073826100861d8c3d982cb132a18a23b1cb4f16921da42be8b4d12f21d8a416c5c30b7600b45a7826b105a2574395872904be16d44b888c8935b2c5c574499986261aaa464c8eb0d36231446486aa92e31cac135872904be1c5c5a382fd115a)))) (q (q (ReplayFast.packedGroup 6 0x1e543d082a7072e047a064c0c902a10c6e3ef880685cf0b9c18d4b8f930a19325c6ce83171726941684b89835a179a5c3ce9b16533ac457f47358e6a3bfc5948f90963b2d346d5864716392e167b38f7b1f2618041f6830b05b62c7c19184751f192e0e73d86088d8b1b144744b81875a04b420c4b7d947a068a5bdca1f14a90546055815096372c0c58d4b2d9dde3c0a58cc0570af1283619e8a0c95f30c4c2a24689815e27ca304c6090c661b6a282c9ff0a0a2f943444711862e3dfc23a8f910e862c62264c013001e132214cc013002a0a6237fc16f0e210c0e37f8302927324e418147018dfe1c0221fc9390e010c2e21f830a85cf10fc173471995f21c62581caf91db52bfe57c8ed8852b0a54581427984f22c0a542cdfb150929966c88afe882f20ec20b4a41965a2d3a459c8b316a11d2e4ba874a8ba317445a349c394ca2d52492c71713862d1a295c01f0a551d760c081830eb916de25e85b685570a9c155470b8e162d3a260ca4109811a8e3518b468f0303443c048e591ca2492478c8f1169512ce520879f09a90eae1d584b2832706440c945cd8b9a0a3a5bbc04102b2085402b807a96eb27fc4674ad792662b5c5af4b71865e05325b7c2a70d152db6058881c96d737ac1684b699bbe1b025b3c79f10352d960db825e804f009c31b431d8c020c8c18e449b8a663d947bf8f7b1f223e34300849a96c724fc4a8813304c202ac028825c953b2a741bf4b5d9692135c26f8b5b83e22dcc0f7428b85162bfa385c70b11122cb25acc2cb0cc91e2619789f2847314cc11c464f8c8e377a11dc23b03ca1e2224dc3ed064610fc327830b09360b6a592c493164922ce45989cf0a091c460bf871096af13fc5ce84f893f327e450d89f496a7104c4a8831304de0d944a54b45823613e25a1c6df02f609925a0c0910bc92cfe3a882b0967b37544158dd696770b0c0a44b39815e0b0c1104b3792f21932160c06505812ca67bf831f0a6506fe0df8696882b0c4c20a4b059abe2d245a58d7304322ca24a3c94716092cd674b86da96670a9c4cd4b3181a214ea597cdf915092cb6434868c921317ac12e832d12111d966c78afe856f0adc3b24b25878e2c9236dcead16091ade36d86b6965727fc19882be9653179c0134b27892e112c4fa47638096012448a47118e221d8a199c38706652c9605584129647009c6db4b21804e1aea58fc64f09352c7635d86ca892312445744acd9b6e37044d28dc915990b466fa82d094db1074536892e96373bb43998749064a280439d85331efe3e4458cc6010dd92c3e05783c88eef04345af46038bbe046c20e45ff8bfe180a070c0e101560522321c67f122d0f161e287768b9b3b5c77486430b9a3bfa260c79f09812c3605289f2807b0174065803c960f1c7412f869105212b5e15a814c957702ac12e4aa3815e0882369c33113d9071e41381c68da31b443694a33915a05da45bc8b714b128be57a8ae08b672d3458085b2916337544158dd68f131e24132483f877e11843d8435386a62d32409c93302650d4e58087970c9906fe0df83528e9722c43a546fd8e7614cc37e431d87da193c18e47158a8627da37ecf7f1eca3e447bd86fd0dd91bae13682648cf3009456b45d18e2a19e434b42078dc6081c2e6c4ad1d950c7621f849b107d0c66375849a855317342e88b5e840f28bc5518d9b14660c64409820705520c7478742ad945e2aec15648a9957622a2469cd9b1546234a11ccabb04711cd655d87348da728bc3694719945e1c62252ca2f09490b8655182e0859f28bc5518d9b14660b3a35ecaa31b361af22fecaa31b3617f2171ca2f1b362a8c51982e28c0b2a8c30245ff9546366c2ff43159546366c18a41ad954606b2013cd9b004d17d66cd8aa30be91bde6cd86f68017366c0058da71b7d10fe55d843e89372aec24d4b05945e3b0a581cd9b1b492bfe6cd8da295f328bc7624a2d945a2bde348894495af014401843df84760f7a3efc8250fbd2b460c58674914f13dc0c8864c8ddb2aec37688a6959b37846d686ba95970eb451c4ac98bee292a2f8cd9b154618140138817062917862f085f104251b0636082d089d7289c52a43e389d613bc1f14ac795e62b82562c02f009e13c2561c4eb09de0f92560c97d142927664ec8e8e95773f5c2fc8fd89573373c31a478185961a3210ec781043a04b225cc5d50bba12e460a8ae48d470d4c5ed833a87bf19341ef86a28997062c265416b82d6052a55bc5331efd2ac647588ed04bd0dbe237836e955b0bec14b46cb8d96180a1b7c04306dd2aae20d8b8908392a9e1bf83ad07dd13d617d84f4954b063c0f7492d96aa12dc30a878685d72a8c175892c954733040688cc2954327fc13e86a692db21f474d46ef88ce1bba3b2c25d015a104a175c2eb035a1d94676450596a227fc28245658afa1592264c4c9062225b21dcc0b107712a7e13082f907212a765a3815914fd2a56465837f152a098254cc425014a1aca54ac57906652a4e189894a95230b446ef8df4888b03445048445057d2a3e1d5825c951b02ec1304a8b875a27c2544c9cd1ec9105620a84128963153c4f84415978a105216fc4b105bd27c61bf815f083202941304835906a2d42324c64913e128760c584f685ab0f9403f867285a328cc16842ad94661be46e782ad1bc61c046fc870905aa) (q (ReplayFast.packedGroup 6 0x25f44f6886710820cb4456892b0f6d135657a8a0a88f31f143e18914865b124c39280630e5203443d68331096a09ac19644058bd60c44592865c870f1fdc4b482a2870b1c945cb432d8156197202ac055169a0cb425e8382865b01545a6832d12fa0ae2196c32d00aa2d34433859b0f9a0e145a6832d10ce128a1c2c0631356124c11080b112fa28543ec85f90a4e0e14067851510d50e164b1814d02b20cbc183c579060e14b2196c32d0e2e2d1a196c0d100aa2d342cd8ac10e4a17e4293854700c6124c188832f070a14b41b9814d13e60ad41648567014a21dc1c9857881e72bc407942a991c62dd213ec5130e19038607089bd019103ce3aa8ae080ab166c13e8b3f00aa260407980d1137503ce5ea8055169a219c59f86a700c612dc2cd8bd7092612d449d813701e62f8213ecb4710de1c5c34587bb0f72134c13e86150d8903ce05882b113fe018c2cd87ef080a0e141c38479115a0cc4387826b065903c61978261013a27a202acb4d10ce2cfc02a80d1010e2a5a02acb4d10ce2cfc353806309aa01542cd849317aa12d449d80f302b6057409b8bdf17c20c141c280f1071e10742f482a881e7018c25b859b096a24ec0ad815d026e083c1978bdd060a0e1407880f3083a13fc2ef85e910ed2f86031859b16e12f7e4b98b7a97ab166c25b8bd713fe2cfc3dd87b906a209f44dd87290662144c45689f512562472107cbd509f202dc04d820e949b293427b4a978d161ee413e89ba8d332a5c34c4bdd92e62dea5eac0bd016a083a5e8c36714752cfe30a859b09a5210e421837686371e4c18d46a7967e2d34433808712ca1ee413e86a6967f18544e1493b80c62d640a644d5896e166c26a87bb0f72134c2b3861509ba09f44dd872912761e6c31649bb93fe0afa353c9ff0e4a1a9c3d98655167e144a362cb470d8a0f0249dc729127513562cd8b4d10ce26ec0318665178618543458729010e12dc26a879b0ace137431644d58e52135413e893b92760cc24ddc59b09a520ce4378832927727fc28989bb127627d25e1c2cb17a12ec60658030972f222442f4b91814a052a598c97d172d214e5e1885295db0b2417245e38bc624ca23cc063092611e2550c769041d21c641c825c87bb21c41ee4a5b8d8e16ca0e0c7ad03811b36366831a942317040a649bd859224ca420c8ef13fe27d2414c793172103b63cf876080ab0bf402a88ef068e0ce44be89ff13ea24ac3db405581da015425e838316990ae657a8bac80ab03b402a87bb0f7223cc15c8bad15ea2d3215cc31100aa166c2b387bb01da1ee447984d90a5a17e450a8b4c80ab0ae4076897d00aa2eb457a8b4c81d3124c03180e9065e2ec44e986178596210202ac59b0926018c07482fd0622185c031859b09260c441c280e905fa216c02a849300c60cbc06789d314b602944d58be113b62f5202acb4710de015230bc65f168e216c550832f01922f7401e8be104ba029430b8b3113a501564de868b0596034402a42b991120ae44338b4c80ab258c02a814c8ea306bc0164667843e09821eeca1115da199a180c1a7065d0bfe1ee80ff06020bfa25acb59029103b617e875111de0ce41a389ff0f6e03b43dc87bb04fa24ac4fa40ed8ea22d345ec80ed15460d1c39288ef106d03b65a688670ea20ce45ec859b11de2f7c03184b705fa27fc3db84b50926219c345866501a20b2c441888b16e2088414f80ed016206c43168829079d2f7e44482b88ea30bf42cd8bdf0c2a2f3c3a887bb0f72159c13e83510aa227fc15f89ff04fa1ca4289891d125627d23a8c59b0ea2018c24980e9169a124c03188670b3625843328737168e0b2c5b84aa185fa034c1788bdc8ea32f7c30a8b4d0e4a2f8c3dd87b904fa2a8432a85130fb21d443d94be3969a219c4b24be184c20c9c02d838497bf166c2694bdd93fe2f525edc2c3071527f639489fc90e73dcc23a887284eb09d45b04bd9968e1b3c1e04bd78aa2159a5eac38511c6256c3db4bd3816a02f41044bd183620a7a5e6c86716992f1e3f0802c978714f42a08ad6977f215c5dec8170ec92a062f58a809547018c1618aa29777220c3324bb9834e00b223cc38511c6256c48e430188ee0c0423c4bb790ce1a2a42bc60d10ae29920bbc36702ed2dc61028b70976727fc2898b26976303a45b844c98bd61322074c0df01d20e12293c1a70a6e149a551c4931545126e77085cd0e92273418f849a8f4336ac6da87a116992ebe523876e975b2b9460a8ae09757033c16180af091625424b2c68b17e219924b0c86910671c5c34547059d1e1c243828ea31d4a259474d896110fa20cc542cddf15092ea60d682eb19da1c2c66c4b8790fa2e1a5d3c883103d1b7e47186de974719fc34945978b2e2d525d0c01b003200744244b9f9d621c62167c6cb0c8e2d32103c2cf040d2c765a686bd16392e7600c8095154d2c7632386ca8f9f12dc3e746d19d1e18cc368483f867e20fa185cdc116390b6e18582da94170d9c0d14237846e08d4505473585da3ba439d8734850b21a41424a358626233451a46df944e222436f87a28a171c9428547a386ca1e8c3478368937f173418f427b819e09ea318c87f1d35022e11b808a854b0a9431847d7937e1f5a5cdcbe910412e663cd89bb04bd2e5e5788b7c972b154448e4b938bde030a5c8c7df0d491e8631b864e82a3) (ReplayFast.packedGroup 6 0x34c2e185b50b762d3c303860f179e170412e8029005627fc41b8b2707b20e5c49288f5154e0fbc088886b10a62cc427b40ff8c2a03644be8b4f11de247c4fc855d0cbe2d1c57a8b4b01a6170c2da85bb0c0e2f3c504844512260ecc15f89bd0e561ca400b80ff042208543b48a0b0c9d03fe5a589bd041219f410481b111de25f450489f5144a2bd45a58003003a22f402085ab00ae01ec25389f305960dd41ac80ff038e02c4410828d08ee15ac2cf847b074a0e8c13983f50afd19f60d38255841206c45a582610b1e02c4055825504ba00ac1bb82cb074e193e184864e8b072aa41facaaf0fed0f664bc8bed114d0416055829881b3170c2da85bb0c2a2d4406c88ef0aba0f6408283f5169e21a438b868d059623bc4ca8a0913de125c2d58be304c216b21fac673169e21a438b868d05962d442d74105979e18542dd85b50b862d2c06c88ef07b215742ab8b51169e034c2e286070c1e2d1c4d4876b084a005c08283f515b62b540e183e5072e024412e826700520e844bc8a630c990fd65a588ef13522d4420f8423084a1dac48f85c107ea2d2c3b5839701220974014802b06ee0ad4096857f15e62fb21fac3e50bca244c12e805d15ae00a45a587e30afe0cbc1308af316fa27cc03d83f7022a15120e1cb4716a22dfc4c98b47169e170410485e503620974133802900560e844bc8377006a298c165868d1032070c326872503eb0b34377867c820b2d2c4d48b510ed6262450f82bb07fe0fd448f847301a227cc1f28105065e040c43581f486db287c4c488cd0c520db44a78abd0c250f665a883d916a226540af43d9968e10844d440d9969603645a885c30b6a16ec5a7861502be0f6450f849e87b32d1c4d480e307b103665a88b4b169e170c2da85bb0c0e183c06c8583168e21a425082cb0ffa01742ca85af0fc613c414f85ab0d561da44f8850d17c212141cf82128ffb18542dd85c301a603642c18b47169e21a425082cb16a2127c24b8be3002e097405584190b5d160e5a88b4b01a6170c2da85c51352109400b82838b820cf45a0825c81b32d2c1418615143e170c2da8b4f179e03641ec849f168d0f6650f898916a2170c2da8bcf08e60f9416a8091002e2832141c615143e26245a880d30b8616d45a7818311d61a9c4ca8a09168e0f9416a833d0122036e00b825c81a71ff406983c481b32d2c2ca8b4b143e2624215865514120cc41f282d5072e1da410481a70a1a09841418b5681a7036c5e786150c1e181c2dd85b50b86034c3fe8b5101b215741ec852d1696107c3f082b50b5d0f664d483d9168d0ace16585ae81b72f3c30a860f0c0e16ec2da85c301a62d343fe8b4f16a22fac06c85570aba2d2c06d8497143e104c20e80b1015e08741048b150362206416585ae81b72d2c4778b510002127c5a389a90842109410e8bf115ba2b5406d8b4b043a109c2108b4701a20cc410481b10ec226ec0c8809b05ba0dfc54e832f109a000c02085ab00ae0a84161807b025a27144ad811511860acc27f40db93de28241f2839701b62fb45b9804104c22fbc32688670ee9036e2c180db0322010459b4bf1893e2d1c4d48b4b16a20874210851d08e619541f2872b01a20cc4104839706ce06c43b089bb0322026c16e837f153a0cbc423804100ae0a84515807b025a04545ab4beb979e170c3fe8bea97df06443cb81f097db25e432685d913092fae174830e934f166c53b460395e6180a3fec0d305e62d42295c52b04b6098c5af46039312269a282cb4f10d225ba214cb4f10c2220c34643d391160db2141c3d305050f66503842b0d55034e2e1860301a62fac2dd8b4f0c2a2f3c3078607000227fc4be8bed0e4a1aac17e83d9169a14142148af50e2e2d1c19880d111c62c9c5a58bef15921ff25f7ca4903452fb64ff897d057d2fae30a8bdc8c0718544be80010b8616ec5a786070c1e2f3c5a6865f15ea2d1c4ff8bdd09d6238c59582bf164e03445f58523078a0c3c02088bd0aba14b435586031696085402b807b021a045456b4beb9492068a291c5c30b762f3c1e2830f0aba148c29680b514d92fa647187d097cf2d345808a530ea9259e415852a870f238c3ed42a3870e259c1514073810601cc20c4bbf8de22d2c6b98d7b177d2f966da8dcf10792f8e00f8019014a0dfc20c4be1810a01f41f34bdf843e2d2a5eac425014a055c0634b978e162d1c5a788890e4a128c3d982a7169221245adc5770ee92cfe0d58ad090c706c44de832f04c227cc02b80b102660b2c0fb8665103201ec5848b110082218c5a44ac9937a059a294c1a7041202f4294464f94da15122fac2eb0de235ec3b28db70bea193c5a644c5861e13145644b3b9f221bb630086ec961b25f45704aa588be09ea54bcb4b0416039c3b44677872e024433b4a3996aa16542618650937b055c58640a981522cea4ddcb5b1691260625e84b715c525fe02e825c92d333b40878604905f20bc3a7491596aa12bc2ca8568915739ec36846dd8dba18f23d3cb5112fe1e9a232c46511551e2e463878a90bb130c08b46679b0a361c5a5885d0ccd21be0588753029121ae04d80b704111f361bf89a88e232d241bf876b15491c3e1da8a388d8b15dc5aa42758c2609d20b3c5790fc2015c15a816702991a9e15f89f50bbf23ac198432d9ee61c4202ac05506722d341a388ef13fe))) (q (ReplayFast.packedGroup 6 0x1eb431e8207872e202c34f41d188e6125c210832f14e6070e1fb89f281ff2d3c0158b491322264c3d68ad515ba2d340438867074219943c6876110120ef2077c5c101dd03ee3328737059604ca077c25d00ba04ca015c02b1699036638b8a07057d034e2a9820880bf2d2c2ca815f0b560fd2015c577005500ee2e185bb169e03bc06c88c9066100ae07d802b0b8616ec5a782b30e2e2d1c5a58595007605640ab83f501d6037a01dc0fb0b8a2d3c30a82b30e4a2d2c2ca8717168e034406985c30b6a181c3078bcf00be0c044de8497090a00ec24b897d14a900ee5a88425012a2f541f4882b08e62b6c56a895d04d60974141803b038604a410982a703a20a1c3c883bc80bf2d3c30a82b30e2e1c945a38b4b0b8a03440698017081a005c07d8b4f0c2a0acc5a585950e2e2d1c39480d10e5600ac06985c30b76181c5e7803b007a0cf402e87e301fe03ec770805f169e18541598717168e2d2c392803d0c663a3c73d8deb19b233b408782eb0de20b8410c87651ae617c402e8bdb159a0b447418e970db609e46dd8db71b9e18d4597887d1d363ac45818eed0e92002c37c83030e121c643998f0b14020c840688133059637047cc803b0c8e1654394802b0b8616ec0af81290ed20a9c10486651b560c2c368820707ae0f4447a42079dc21d2450085cd139a0c5c35589990a1a14847c38f730e763dfc24d8b851eba081c3d487ad1abd03fe5a88af512fa2d444ff88ef16960bf45058745164e0e5c07f88f504aa01ec00e82fe881b036c12e89f3020a0a6c24b8a5516a10fd65a5876904c2069c10442b381f6170c2dd8615169616541598b4b01f6034c2e185b50b7617145a7861510d22d1c1fa840d12fa27fc15f440d90d22d1c5a88a99084a025424b818d09390fd600b85c107ea2d3c4348b4710ce0a9c07d80d30b8616ec50488e313fe2d440af80ef0076200a1fac2bf12fa2d44082815f050609743b4802912f10ace34682cb0b5a16ac1fa846b14121a3407d85c30b6a16ec4ff8b4b0b2a0b2c2d585ad16a2057c159840d04c111ae5038b4687eb0afc4be8b5113e229f424b83f4881b02541f443f591de27ba1ecc06512890f563958729074903be06d85c30b6a16ec2e28615020a036412e8419002e125c04a89ef01de28241f443a78162174a1d2c36704be0e8435c40df81be1aaa1b6c97d0cbd03ee015861513122d3c02f8bcf0b8a16d40698a5116960f5438b80d10e522dec5a882fd11c60f6417c8577085628244fd8b470b2a0e9407d8b3f054e2dcc1d38549065e23d41cb8091012a097454f876900ba16ac03d8a630596256c34f882306d903ee5a585950c2a26245a78bcf0b8a16ec2da80d30056213c1ea871701a22dec5a3842b14122d44303860f074a15dc17c8b3f05422dcc2a4832f11ea024404a825d153e1da402e85ab041201ec12789f301f61f84206852c87df025447a43d98e52262458b827287ab287c4c48654874b2d1c2da8bcf0aee0be42a4832f0dca0e921d3c9890b510e9619780d3002e09842e08a7e874711a43f0405f96960e8c1d2805f12fa0e9c5a8405f874a017c1d18bcf134e18544208b51074f124c1d343a580be18545e78989074a2f3c2e280d307462cfc08280e8874b2d4442089a680bf287c02f40e98cba21c202fc49700be289c56c8add15a60e8c01582fd169e034c2dd8615179e0e9c5a887450d8e03a4460836681d32a8c2cd829309922a0418881b10b822c9432e80e880bf125c513859b0746034c2e185bb0c0e183c5e78aa300be0e8c2cd80d30b8617145e7801f1502005c58a822d16a20e94141405f874e2d444be8af503460a4c264862d062211ac0d885c105ae104c53688b300be02c400187df059620821d3c0d30b8616ec2e28be3020a005c32e8282874b041432e435984220d621d1c02b05fa2d3c0698615179e2d1c38b8b4b07460e944c48a07134e23bc1a489ef092e2d3c43484a105962d2c2cd85c30b76181c307806301b614141028660874b2d3c38b8a07057d0e8e5a8897d10690d660d2820a860302743f8428d8aee2872139caf30eaa2ba206dc0a50156036a0e3c8670bb10446055829881b31714082842501b500ae06985c30b762d3c30a8bcf169603644be8af50cbe2d1c01589ff057e1cac06887250e520cf44718b7b164e26f4505801701fe09742ca80ab041227cc2c783008057185406c88ef0056034441b402b8c2a03644be8b4f15ea00ac0d18a49148e2caa015c61501b225f4015849714a900ae015861501b225f45a788ef123e15742ab865f168e2bd45a580d30b8616d42dd8bcf137a005c0e38a51057626b44fe87550722085408841c7968e2d2c5a780ff0412069c12a80410b560b2c08889790d1904465a38041124a0e5c1ec40ff842208543278768805703fc30a80d912fa2d3c477891f13f215742ab865f168e2bd45a580d30b8616d42dd85c50c0e183c5e78105022228241ea846f08d211cc2228913076628944de84191726107400b80b104ba00a401581c7042208544f841c784120ddc0d882cb10420a341d3885313e214341ec800316ae160c30d41118c2a2d3c06c897d0cbe2d1c477891f1696170c2da85bb0222084410a8aa7012a1da45bd815e822315745a38b4b0b6a08240888017033e2e72088c5c5168e04142ae855711de2bd430a897d1696) (q (ReplayFast.packedGroup 6 0xa0c2ac84f701f2046c43b403b97a613e427e855907ae0bcc2a8856f06c20e7c12e893300ba03ec01d4081979e18542dd85b50b8600ac5a480ff01362d1c0038b4f0dea2d3417f808100fa02441cb81c70d3e0aac04a8017065e0984001805701f600ec24b86550662000412e805109ee01d617e83d7119100ee0a689ab066210f43ef400781362d1c07f85c30b76171430a8bcf16962d3401d85570aa6238c003822d13fe2f740888b2717c6005c58a885b075627c4028825c800f18544718b4f0b6a00ac5a4807d01362d1c5e68075007615bc2a9800701a203fc1558b4b0b86181c3078bcf03fa18542da85c300562d2407f803b0aa62d3c04d8b470102238c2a880070e52034415585c5179a2d2c17984d9023a0bf45a7872901fe00ac5a485bb179e0b2c5bc866501f61eb41ea8af90eb90476143805700ba04743d683310cd609ac16e825d03620c040b98208850f154c06885b5169603fc2e186070c1e2dc41bb8913043a0fa20fec4f913520f9408d846912262b5c02b821d06fe02d4104417397be098208ec0ff03fa1d7207dcb4f0f720b745e18664817b012c093403b8b8616d401d818d14122d3c0158b4900fa026c5a38bcd00ea2f3c27b82f909fa001c0688b4b01fe16ec303860f01f6170c2da803b000e27544ff8a09169e17140158b4900fa026c5a38bcd00ea2f3c27b82f305f213f40688b4b0f720b7433281b1059602f4135805700ba09741808578817b083405e8783050e098207dc3310eba0c4c0fe88c50b2a14c429b86ad10a204b2042c0bd065d00ee5a785c50b6a00ac5a4807d01362d1c5e68075179e13dc17982fd09fa1854003872901fe02e41558b4b0b8616ec303860f11c610ac59389f50f6e2f8c4918105002e1a6c12e87ad00ba03ec0ad8172800f2d3430a802b16922d3c04385b500fa026c5a38bcd00ea03fc2e18bcf0a2a02ec0038615169e00ac5a480ff169602ec2da807d01362d1c5e680750b86181c3078bcf016600ec07f86150caa125c0158b4913560aac2e185b505f20bcc19780850032015c00b8a10807713dc2a98081023a08ac0424007817e0bf417c82f3055e0bcc17e80ff0c2a2d2c0158b491356170c2da86070c1e154c2b782bf031a301415d803b025a087402e815b10a2001a157c4fd057e034e07f86150caa125c0158b490556170c2da818d180a00ac5a48b4b135603fc2e185bb0b8a181c307861505762f8c01d8105043a005c02e820d01de02d419740bf8c3a0f9205dc9ff057d02ce05f80bb0166034c27e408584c202140c682be823b13dc27c83e50ade04742348b5e85070bf445689a880eb026c5a3807517aa2d344158af3077901d65a7802b169201d43dc8ab31696026c5a380ff0b8616d42dd85c50c2a181c3078bcf002e2d34579811105062df415789ab09e208740c682be855f0cc445787a914b20c4c29c854485572d3c39286550eb61eca141c7b90f76017412e800105e60cc4595861d07c907f6000805d03f901d604d8b4700562d245598669009603fc5a789650cca1cdc165828302ae049c5ea80750766053a141c66505962d3c345872912ca00ac5a48ab30cd219ec5a5809b168e03fc2e185bb0b8a2f3c00b8b4d15e6025c0888b1710222df43ff80010b2a057c42d828283a32d1c12e802500a222741d184fc82531df41f24051804a01442ab8bb08173026c5a3802b169217145a780b9159e044410981d117aa005c0944213872e1bd432641d181722b3c0158b49169e2d34433882b077904a6177825d007a2d2a05cc5b500fa2ab407f8097169902de4e3826081372d3c30a871701fe281c15f407d81fe2d3c30a807d168e281c38b82be80fb185407f8b4f00fa1c5c50382be80fb00ac2e285b50b860744109807d013602e40408261065e005c2e0819303360abc30381051696097402e802502522144155408185f210844d4407d8c2a16d42e1802b169203fc10980b7169e2d3443383d11056021403a808100fa1a7c1f4833d168e28245a582bf01a227cc24b847287a303fc30a83d1012a2f521e8cb47169e1c5c50382be8767125c239433d969e1c5c33186c311d10a1e5a3809501fe170c2da8473084a0fa206fc10504ba19e41bf826101be26a205ccb4b0b2902de5a787250f661d6c32a409b8b762f3c04d80b900562d245a68b4f169600b400f8017016e219c04381d101fe16d40d180ed15e60a1c2a9886a850f13fc17e83a507aa09a44bf899a85070cbc077421383a218541418b4704260a1c1598b4f01fe1854475818300562d244d089a30d4e0ecc34d892300761edc01e8b4a85ff0e5c159c4e516990a1e5a7802b0dea2d220fec0ff11d6060c0fe88c500750a0e1b68b4e842700ac5a482130f6603fc5a7861505061a2c4338b4c8507211415f89a1133e1932109c02b16922d3c39483310f5a0b745a68867045a204433241d180562d245a7800103a21ecc39487ad0cca219c5a641d18c2a03fc0e88283169e03fc0e8821300020cc442682dd10222ba2141c9ff057d09560e38b4c84272bd45a641d185e62d2c00080ff00562d242e185b5169e1854109800100562d242e185b5169e1c5c06887250e520cc45a387ad05ba26a412a82dd01fe16ec5e7847303a2125c50f801b1476148a12ac3e5072e1bd433288090d3d084e3d982bf14120f941cb86f50d16) (ReplayFast.packedGroup 6 0x40654083969e2d1c1e0833d169901461cb8095078100a607f802b1692170c2dd8b4f0c2a2f3c05f8007017627fc52a8a1f13c202cc2ca8be30e2e2d1c394872501a21cac5698ad906ce057c42d80e3065e000c4e3805713e6053425380b1059620640ed881d03ae200419881cf039608a44d7400781fe00ac5a48b4f0c2a02d42ca80ff0c2a2d3c47189c1179e183c30385bb0b6a170c0158b49017e014400382ab15a6084c0418085143e10ac52882bb08e6147439080d107ca0d9c06b825d00522274093815701c5021656c8be3010a11a4222877d0e561ca41b3854710b6038c564832f00ae00b431589f316e206c430b408587ca1ed406b825d0136099c01489ab113a1ca41b380e2810718544718bcf0c1e181c5a785c50b7616d42e1802b169203fc05f8051000e0aac5698213010a028447189c1143e10ac52882bb08e6147439080d107ca0d9c1798567013613b415a808281432f8c06f80a10f72159c1f480d30ade107c211825d0b82017456b40df81fe00ac5a485c30b6a16ec2e28b4f179e2f8c05083e50f6a0bcc04d82cb179a199205acb4707820cf45a640a1888a1df4395872906ce216c1d580de810b2d3c5a48213148a290c19889ab0b2a195450f808506ee082402b81a713e101460158b4900a21e5c5a64085857e08740c640518142064405f80ff00562d242e185b50b762d3c30a8bcf00a22ab40e982ab010a074c0c88b4f072e1bd41e08095169a021c05c80cb00020bcc198825f135213e427b85d301ea154c0588bd308da0882042c08501a62d3a042c25d00ba238c50f89c117c62d1c5e685c1017203ec09982f9065e04442a984fd016a0834042814c82232d3c5e680b90135032e12e85c100ba053408180310aae157427b82f9013502e60e98b4f059626ac33289d513c20cc411484788143064405f80ff00562d242e185b50b762d3c30a86070c1e2f3c32a872b0e2e03443928729168e032c0288aad15a6074c1b383310a26000411489f50b2a097402e80b901420b2c04183970dea19945a682810f861f142ce89188107063439081d101c6020c03b89f281c709842bc8bb8819700ac5a48797169902fe07f802b1692185424b80bf14aa2d440888615169e00ac5a480ff092e295405f86550e2e2d1c2e185b515a6074c10980e304ba017430a8b4f01fe125c32a802b169202fc0e98717168e2b4c52a8b51042616543dc80d10b8616d4303860f08e60fa408e82cb027a032c332411d843a0dda088c0070f1e0142071cb5105e611cc1f240cb854e049205fcb4f0c2a03fc24b86550e2e2d1c394872501a200ac5a485c30b6a16ec303860f179e0cc42898bb300022c9c12e803d00ba02fc5698a470452165405c80a1059604f406581f7034e038c07c87e107e1038e5a88b4f031a08c41cb86f5012a084c33282610f861f140018025123219244b5807a819700b424287e0817f18545a780ff092e19543948bb301662d42050c717168e1c940688377040a04cc0ae88bd065e055c05080e3046102e60b68169056a204a059c00700562d24028879716990146003802b169201443c68b4c80a303fc30a8b4f11c627045a385b500ea170c2dd80d304ba02fc08884250c2a2d3c2da85c301fe01d4069825d179e001c0c8805111c627045a382bb01720cc2028c0ff0c2a2d3c47189c1168e032c07f8615169e238c4e08b47000e06442e185b50b762f3c00880b309ee13e407d855300a22f4c59588ad06fe2322088c283119102fe1338b4f0b6a01d407f861511c627045a385c306622cac05980be81a7238c4e08b4700020bcc1988b2b025102ce30a88e300ea03fc2e185b50b762d3c17e80b305f20bf402e801101fe18545a788e313822d1c03a8007032200ac5a485b50b76181c3078bcf083e087406982fd0eba1ae41898545010213c2069c331057e26ac069872d09f902ce0c688c90da5020615a87e080eb001c0c880ff00562d242e185b50b762d3c30a8bcf072e0f040488095169a071c00b878d010e238c0598081092e19544c68331000202e403a80fa81032d2c2ca8bcf0b6a001c0c8802b16922d3c30a8397078202445a681c701fe0aac3c68095002e170c2dd80810aae13dc17e82f907ae0bcc464809b066226aa040cbcf0b6a001c0c8802b16922d3c30a8397078202445a681c70b76170c07f878d01660aac04a801716fe1714303860f01021ed45a7811101a20cc400080df10b62f4c1ea8559034504464d585670ade026c17984f913522f4c4d8812c81f7005c2e185b50b7617145e784f709f2155c2a98bd301bd02e65a58081118a155c3ae84f681670f6c59588ad1191026e2e0825d00ba2dc2040c8e305762f7406883310002231412e875d00a613dc27c89a90aa62f4c497403b9562247a003cb4b00562d24003809b168e025400b80ff00762d3c37a8b4d010e03442e085150f66000412f82070ba500ee2ca80b90c2a238c5e785b500fa026c5a3800701222d3c5a6802b16920e5c0e386f50d3e03fc1558213012a005c2dd86070c1e0204059803b0b6a01f45a7809b168e001c5a6802b16920e5c0e380910036025400b80fb00ba0974179858081f703fc30a84970caa238c5e785b500fa026c5a38007169e2d340158b49072e071c10986f50b86183c07d820506620ad40888313118e14a2088c69b0eba))))) (q (q (q (ReplayFast.packedGroup 6 0x1144226845311de1d6413480ad0ce20e5c0b489f301520b0c03c8065005e05b4241829b16a22d3457a867702e6048c39589e3034a18a44d989b50f8e2b044c081c6834b0adc31d8419062609bc4e881c282472d2c16187d116ea01fc31d858f13a206945a982590b2e048a0b6c0ad0ce22d2c1cb8169168e281c38b816d169602b4338839707822d1c38b89f3015200bc5a6886907361a140e58a1f169215dc38886b283972d1c5038b4913ee26242bb87110d6505b65a8897d02da2d320e3c5790c55070e1b2894c82e717e42f78ac082db2d445a3839710d22bd40df823a82d3289c39287d116a2120c1e08b490aee245207cc4fd01f207c20b3c613092102365a38157011a23d20aec3cf0a860da20a6c3a10e1904fe4b98b74827b02bc514413b837e0f7a09ccb5515c212f42804129969e219c3454125976e2d3a091c20b006e2a3208ecb4f02371eb45db411980ae2a8208bc06105b104560ea8b6482230be45ab410d92060d9447e81c8820b0b8c37140ff9dee10bc16940fb95e62b9a07cc8fb110d03ae02d837681bf138c0c784df13520b5449740db96921e3446a40d7809619a2069c4af0fc20f2a03ac157027604fc09e813900e9033617e87b681972d4422f809107c900de1058037053d031e21283e8818b2edc5a740bf9312283c60988d881732bcc57140b595e22c32059cb55099e1582050cb550aea12dc2b1409b969a1e5c4338738811702440454093872e1762042ceef0e660c9439d86e905b60c643008f911efe14cc50084ad1e05020e52d8b4c81031aa419d8693072e11941f2407d892e122c4f74075840a0ddc358826080cf2d1c503875e80a32c54573404382ba12140a7402b860e0982003c00716950096770874914023dcc7ae85331efe1d0c23a849a802f17d4168400781fe00ac6ae890d04f2002c5a485bb1bd62d3c30a8f0b179e001c5a88ecb00aa3a3c1b68b4719b2043c17588571b761be40218e7b0176295431984eb17ba10fc06884970e1233b477089bd094a234c6db8dcf0c6a2cbc43e8e9b1d622bfc7768733002e0094394872b14162bd45a640259ee61654184847510b6038c1978057010a129c77a8acd1e060b445008e8306423e6474b873b0db63b547748eff139a0c5c7bf8b850dc61b5418586d0802f2f3c30a860f0c0e16ec2e1802b169203fc0038b510086019c5a780bb01a22f74275836d168e295424b89bd002e1ca4395841301b600945d780510661009602e86ab022e15140d380f502360b5c5368b63004a0ad40fb807b022a1dda033cb4f017603445ee84eb06da2d1c52a8497137a286c394872b11c627fc00083310f5a01d41878413015e014408b85450a8e038c0b381a705ae015c086814d10c607dc033838880eb1aac1874067809601ea028c36701da2d32021c00716a200ac5a480510b6a01f430a80ff169e001c5a8804300a20e5c03a836d168e00f42e185bb01b6019c03f826b009a1b1c5a6407f892e287c20c40678b86171412e80db0b8219c2028c04300ea18545a7800716a22f3c2e185bb0c0e183c39580d10e4a1ca403f805100860e5c30a8b4f000e2d445e7836d01a22d1c03f8157086e1ca4392872b00ea00f407f85c30b761714303860f014a26f403380c7092e121413580c50d4e26741d281ab178d01463558b17072e0db45a38157086e02944de80c7090a0314028822d169901fe30a8043000e2d445e785c30b8a005c5a780d1072e0db45a3803d00fe0e5c01e806680ff179412e83350105019e06885e504ba0c3a021c00716a200ac5a485b5013600ac5a48b4f04aa2d3c0038b5100562d242da80670c2a2d3c0038b5100562d241b68b47007a170c2e28043169a219c57a864d0322131c12e85c10601019e14b8191169a219c159404385fa18545a7800716a22f3c0158b4906da2d1c01e807501fe170c2da85bb0c0e183c00b825d04d2010c033836d168e14fc5a64067969a219c043864d0f1a0e92021cb4f16a20db45a382f701c6010c01e825d05fa15d4033853f1699019e02b8b4702b217042af8a09113a048c03382a7169a19345cb819113e6054c27e8485010101d630a8b4f000e2d445e7802b16920db45a3803d01fe16d42dd8075072e01fc00b809300ea0e5c0038b5100562d242da809a812709741348b4d038e219c049808715ea07940c8878d052e0bf40758687074a27444e7835d01c5026e0008b4f169a01f443383310f1a0aca042ca55092e070a03ac0750c2a001c5a880ff017501f60008b4f169a219c0438af50a2a097c3638a530b660644178829680eb001c5a8807515ea2d3203ac6150b8a170c07f800716a22f3c5a780d10bca0db45a3803d0b76181c3078085169e1ca439280d10e562d1c01e8157060201dc21b89f301f2282c03e807504b9021600b825d066a0bc41e2408385e20ba203ac2f100e901f62ca81ab005a082408d8119019a2d7a03ac25d066a0f12003c0ff00562d2430a800704d201d403e80070b8a041203ecb470cc618fa03ac0070b8a2d3c38b8105168d01461b387e10a8900a6390842a800f001c5a68615169e005c0158b4901fe020c02888670052064403e8ad3077a20ac5ea40298b8a131a003c0ff00562d242da8b4f0c2a2f3c01483970dea01d41e08ad30556084c2ec8b4d03221e3455680bf000e02ec52a83310172) (q (ReplayFast.packedGroup 6 0x2d5432e84d085a71f9c375866685a30f3400180a8856f15442cb856885671d5456342af8aa2152a155c5eb075a057a154c75515e605b2152c54f02210a762ee85d5141d0a6e257859510b6151c071832f052f015c09942958bf21e12148c55114710a1e2be833504050a0e5ff891a850315dc48a4039842a015c0ac8041007201ea13fc58b0b322d7a12cc95906d109362fb84af096104fe12e806115a103ce4be80f2824317742da8ae6822f2d2c161805d0ca503e6257889281ab2c4c56f4097812e2d3a042ced50109025e08b80d5049a262458988ed0e5604fc4688a0916a228dc528870f0f6a2b7c08b8a1f02fa05bc0b88097140e2d1c47688ff03422d5413f8368812f2c1c39588ed027e26244688a07022e099c5898b4d15be025c5a38b5114a2035451b870f0242024425f80951412096433982f304ba0a043628b6f0316031407c428196920312090c72b11a2281c5a380cf141223b409f817d02de05c446b8281168e012c0908b6e85032c1c12c427f8c2a0d1c109425984b20b2c29d425989160ffc110409793122c4c51e80971699045e4c4872b11da233450f8b1302fa05bc3d681b716962d245aa87c7022e12f425b8ade822f15dc31740d591da1cac0328259169226244688a07168e04fc5a88a0914a2287c133829111fe012c5aa8369068e2d2c13f80d508aa045a13fcb4716de04840488061039d09663dd87aa849b262439588d1140e23b409f8a0914a22d2c4668a1f147a12f412687bb0f561cac0db80c5169909365a38b5116aa099c5a485770c5e063c2cb859b0f8e16642c58a2d036e033c12c827f0bb6093213fcb5102b20cbc17c84ff09ee287419580de84b304cc165853a849b175c499424b93d6225c4fa80d1141207da088c2610af20442050c3350141092638b8a25126908ee5a487ad0cd108e65aa834911b508b65aa8595098615a2109c3b5154904ee5a88b470e2e280c43486cf0276195a004cabf0011081e5138be883fb15dc2a741f7968e0cbc1f7826083e318440f84009946200220f8c48905c9063e5a4818f042226ea0f2c68d16960b2c031829e83b70d941b44151852a361413c890d1abe35745d28d8682631db40a84075826201d20ebc17117a107562948b4a802f0c5400b4177830205da049c6f50125074e125882e83a32f6c5a541cf934e2d520e5ca3f0f1507262ca8a78838f29dc5aa41c590662d3a0e1c973055106a64b08b4e834b15945aa418988e20a920b9c975146505b65738c0f15c1022e1dd808a829b02545ea413d9736207a091c2cb10dd03fe55a83dc81bb260c5d740ad869220e2054c0ff1de9026600e80190ccd01ce011801f0ccd00be0178b5480cf264c3e9404f8bba2bd42c48b51179213d201fcf5d047100be5a780a904922d345a5844108a6019c039872501321dec436804f007e00bc4bc8555006902665a58067006e1652039c2c30279019e0548b4d0f7e2d2c2248441089a114c47780991692019c03980a9049a23bc2268441169a02640338725144e1f445a48577015a177444f870b168d02b605488ef0e4a289c3e8844111ba01a43ac826b069e09fc5a8837f0f7e2d2c224844d015a029c13081a9175a26241d08aab0d220c4c3e3865080e702bc16189f301ba2d2c4be8173142a28bc15c84bd0b2a2a5c58b807281bb2d4406e837f0bba0fa43398079119503765a582c316a20dfc09182c3015e0524032898913be106455585f906262b9c3e384bd01b9048e5728b17053903762bb8650815b10644c48b1715c9019e1a3833f01322d34224845311de2d2c5a4821104de15dc0c78b5b137607bc1538b470586281c38b868506b2194c34981c90b2e019406e80670ee21a2204cc0a9169a1efc1a38b4b088211344778277010e219c04c8a270e4a1d343e887b30a2a22341d0814d0a162d1c4fd816d04de02b45d68aeb0c260f3c55e894f0f46231c0c440ad895e048a04cc0a9169a1efc5a584490882113422980af13e602643ac8069034a2d2c0548b4d01321d6413487bf095e021c09180ad0859069646e897d145e2f6425e81c283131b6412f416d96a2212c44f8261097216dc0d440ad9322279c3d6812881330cfc054844908a62d2c05789f3169a021c3df8441089a23bc1358099074205b43c980ad0386048c5d687fb085a1ca40e3863c82db02a45a6808704d60e8404c844908a62d2c05789f30f7e05b40b982b917b2151c091832e82db02a45a6808704d60e84044809908a611245a58867058602bc0a480650f7e0cfc1a38441089a23bc5a8816d04de007c01181890f0a12e42fd80e28313048c5d68af3034a0e5c1f282fd074a1afc0c441a58d3e072c0e282fd0ab2069427b41c587420e941ea85d3038a06220e5c08707420f9417e83a507aa18f440a87b2838f20543d941c3865e06a415c8bad0bba227a0d4c5f70a8d06962aa8bd283130d942d1818593ae1eda091c023003e17dc07140ad968e0f0450387170d061b24361882d04be1dc428340a996961104226845311de02a413581a9015a12ec0c284cb032206245a482c30246053409e816c82472d2c5a3812303d616520b6c8dd02460e5c1e0414d944e23940a6416980ca0f3c1b4412391ba227c2ee8212815b02bc1618b4d035205cc12c882b097606140c886a510ce132c5a440a9869e0d341a38b4b0892) (ReplayFast.packedGroup 6 0x2cbc6f5427f9ae62d2c676810f0be108f66f58d7302a2370411e8ba912722efc13f43d981960972180cd7302a20a2c1418deb12722cbc18082ce8793122c59c43438df20d0a1becb2f12710d0e253893884ff09fc59742e9835a1bc2167cdbb1b6e2ae214cc1af0a49075e6e0864707bd05fe0bf87b90f1a075a141c00b1b761be213fcdbb1b9a20f211fcced021e0b8211ecdc100161bec37c86471b5a36e2107c2e91691071e3d681c7169108362f5829a83eb17f416741df9d1e3a5c4a3403f9eba1c9c19281df007d078e50387170799072e16183d883371a745a44193875a0d0c5a8826b0a1d05de1e78b61157a253a0b9c59709f9045e0be817711de158a081c26906ce233412f840f02e61d74065401180222d5200ec01d16a103be0c7832e8023004438b8b4681db0d941418452806315442bb8a6708c50076210823080232d2c1068011001e0034394872b06ce1c5c3928b4d099e2d441d6800701a2017408b84b709920a64076833112ba072c0c985730ade0f1400e89a90846107c018855504b203bc107832e80630174008800f001a00c4268810303ea09fa0c9cb51075a12dc0c98b51078a13dc4d48a4d03c5064e007800d000e0f1427b801d135229340c98423083e066c1f9823f047a1d9a14ccb490aee0c2a12cc2b50592104a0fac2b501dd078e0f18a9c822f0174394872b06ce1c945a68b51075a2c54068860304e62bcc0fa895d13ca096405783c9058612ac25984c10f22121424a88bd1692211c1de81170b3a148c1bf84170b9e0df2106c20d05321c94394872b06ce2d342678b1501a203b4198895d04e60d9c0d185dd000209742668007078a023a106cb49169615dc185408f96962d441d6801d1352108c20f83f30b96022404784f709f215cc29b820d07f70ad4164887687e70fcc2f483fb13e6056c197887714990c5620f8b4b0bba022404784f70ab215cc29b820d056a0b2428342998e521cac1b38b4d099e2d4458a808b03ea14f418a8b4b0e521cac1b380ed0a260cc42678b5101560a642dc85c701221c941d680d10a762d4405582990b7e16e404883ad000e15cc2b788c70d360bf449083e708d2244c21185308a77231c3ae853a8a7b2d242bb8b4b061514ee00e8921149a244c3c4453193e6056c499827f15d914a648c891705fa265a0fac72b0e2e1ca43928b4d0c0609cc579895d0f3e13043c88847109a28ac3e481f51031133e3948b4d0e56133a206c45f0819148e5a8837f04620cba287c0dd04bd072e1988001015e034416180ef161e010c45e815b091612542ef88c70a1e072c3ae8b510a0a26a4526842310ed143e587849714a90ae600382b88a1728144f74225897a130c11242078e4a081a0bbc183081e05da283cbcb168a21da282cb51075a1f32280cee1051d042e1df810a89fb15dc32844f58c663a3c73d887d1d363ac438c8ee11d063a5c36d8b1a845f28fc3a5822f0edd13ae10c8b4a85ef165417b4461800e130c2e5427b88c209ea272c7cb16a9138e55987e885d30ba4337403380662e9c1e744df867e18542b6401b8046007c00d859507e913565a787171395133e4be84d489970e0c60a8ac0899317742ea836700a10eae1a683aa897f2d3c062876112b90dbe44c858684772d240be816f156619ec11d432785f615d42578a4d07220c9c1b744b18916053a179c97714290b9629982f2858f0b1c17244a797ca2cba20cc2c3083111de01a841887b311dc1ec8220893b14d429b832f091604cc49f8b188937289c38f4491940e143a246c497144e0882022c04516911226536852c89071c0c38389d91d3511ee2f58a8a88f32d542cd82d883a70bac2f34113822604ca019c95712aa074c019874e888b20942ce844488ef018c246822088d72d542be856688a70d94222c6431109061e5a581af030d10f63858b4c803b008c00e87cd16a110de6bd8764883326945b5441396a204b44d4440d805e1ec2203c037111e082a17ac023003a0bd21ffc1ad05d633b42038cd887fb09dc1e743f786620aea1f7c5a109910f7e6e68de287bb3a3c3198b3487b723bc28142d38fda0b4a142c285169906965aa859b06720692199c76b10750bd61bf82f5066509662fc85ef15cd07b63478258808b011410a81ec87ab0f545a543d79696018c5a581ab07ab168414f43d180ca165c14f43cd93de30344f642e3940e0b8a09dcb4d16a225f457a813a87972d242c283cb169108365a5837f006e015c2cc821d04190f2e3ba876b06fe01140f943c5948e231c3ae416b80ae05aa1ddc5d502150ece3618696873f17541d6839e874715d42cd856c873f17bc2e540859f8a0212075cb4b042a03aa06dcb490f72036a06ac36701a90d7647183fc86b3234c6d586bb05d6215c3d08b4d11621b021aacb4d10ce020a19eca01139a0cb6190832c85af0b5c29e854112650cee5a8832b8baa227a063cb51012a031a18ac991169e03140768330818b26444c98b4f0f5a0312187c2cb1696015c56288f115761902185c0070459050647885af0282050c35943079b562d3431b830197522c1217fc8ef067e247a17bc4af0ca10bce7bf873d16750bc66b98151177e36ec55c8db710aa2c12174cbfb0cd90b8e28989ee854b153c152802103ed0b7606780d113d5042e2f583548207042c081892082f71b7c444817a85b3))) (q (ReplayFast.packedGroup 6 0x24d2038c39705960194063807100f21a8c3a3818282cb2d443b58215140e0b2c03284810512175419d87b50d461da43a3816500e2060e0a588e300f9058e0528163090a052a0c0c64d032208541658595095e0a7c27d861f0af2143428489890d5d03de5a8886901ee06043b584808303019416584f0820f03ec57289930ea903de5038717059601941cb839b0e8203dc08387470265054e5a882fb0baa0f92051c0a302ae054a0beca0908be27d20b3c9890555045e4be8ae882173bb43938f03064a280417240e58a020cf2070c2ed05c903767828eff04e20c7c196408f9bd62d2c5a4821905162c8c183854281032d242bb818e80db2b945d685f9053501ae4778497089227aa02cc8ef141211044f6403b96922d442bb818f0655004e00985d5125a2d2c5a888ad11c217545a885dd169e00ec2ca84c3066e2d24350836513fe1eda009cb4b125a059c0008b4b0b2a24b4261805901022d2c0728b4b077e2d4422f884b000e042c0478b4b01ba001c08584c3169617ac1a78b4d169e219c08b806b00da245400984230b2a216c2b7857309b20fc42a283f9099e18ec0ff80e0811f235c034811701b902065a38081000e003417e85a481030cdc5a44059810200045a58b51125a238402c8425083e108c003810b077e2d3c0478b4b000e15dc116408f969211041f2839700d20954047416793fe001c2ca88e109860cdc48a8b4d169215444188af5169e1a8401d859e8283122c3c4411796961654261875903560c2c26c83b681cb001c5a48577045903760038502811f001c08584c3169616542f587590356022420383fb09ed02065a580070a050166003810b077e26a41f38673168e0e5c0348465010215dc5a4868300b20e6c5a740818986001c1018759169a02245a784f7050a0a44222405990f22d32016c1ab098e136c016403b8986165419b8b49169a1e4c43388250779003e2998f651efe21cc43a831c801b154448a4001801a060c01d800d00b22d240078081169203745a885d5076a12dc0008991078a0a341ec4081968e10f2007c4b70aee001c1a78562801b2d2c00380e51696001c0068577045900365a58117007626441e28a4701ba2d442ea83b501020034007856481032d3c0478011168e1a0c1f0808102ce068a072cb490aee08b2047c00101ca00ec02c8991078a03745a885d5076a032c12e8b510baa12dc003808e822f24b401d40e5807624b402c80dd16a217540c0803b169e03940678b4702fa064c0008659096e001c5a68869022e2d2c01d84b702820cdc2ca414193222d1c3418b4f169a21a406e8b510baa004401d8a47118e1d7404081670345045e5a4828d0aee0bf408b87810281059e47088c7148e1a6c3ae8683169e2d34434805901ba2d442ea8011096e001c5778aeb0d1a1a2c432888b079e059c48387e5039a2af40c887c10629073634189070fca1cc433686450d3e1fac0e6847e82cf23845238389122e059c15b82430b4d0c5634c84f88557281c1784183969e004442a4059918e1ea2026cb1d115500ee01d80dd0baa2d4201dcb4b0b2a130c0be818103060e9417e83a1118e001c00080dd17322d445a78011141600ec47487ef057e01640268b47132e0aac24b89a901220c14211841f062a170412e805d16e20fec48a43af875e2a3a2c2caf113ce2b845228a4306622d3a2c1c4bd0ac216545aa45818b2a29d22bfc8af0de515b640e8bc3103515ae5978dea8acb18542a7455f8afa137a241cb9f0aae120a2aecb4b0b5608541658859041112ae59484ab0aaf276474b4555812a24822a9c81d1786206a2a7cb550eb2140a14bc159052d073e25e81ce871f0e3c130454996aa0ea45a8854916aa0d1c0e44549969201545a742eb85d629946b981d28a872d343238a908a8309943bf88b68a7f1d9440b81ac881b2c8440b840c8a7b2d441d4889e8a772acc40245318a26078a291c523169d05be0b78ab115ed149630c87b2858f125416345238f5a1352287c8b913fe24721bbcb4b04160ddc0d3805706fd141e50f898b13d513f63418a07122d13ae24b848b0ca9133e5a78725094513365a883a911ba1ed403c82608993372454240b98bf217b405c41ad835a29946b98b8889830ffc59184eb1ab90d0e37b834286fb002c20986f903ae0df2222c82708890b8617482e089573acc57f44a79d662c0a241ceb30e31118e7588b0288a721fc241442190fe3a7220bc87d090509e613c8db8882709e46dd400b84f2002a207c8d30c6d103646986ba87ff234c6db42eb85d618321f9c2eb0de106b60d6860c87bf2acc1ef432786720c9a1d1c339074502860508b5487770fcc5a740318aea00c219bc4fd16a909ee19b827a85ef0bdc5aa436f8f9e2d521abc3a908190c2e1858b54860b0eb41dd42f595fa0d5a00dc01b16950b3e1b78b4685070c1417a41c983922d5213fcdeb05d61bc413c8bbf050624e4597827f059d0f7e3cb877f11722c0452c42f191c6233a13ec615107d05465a783df0602219c1788cd90352128438b87b902a22efc0d68ced0ea61d6c3e9827c82a337ac6b98151050636ec49c8b2f1b562f92178cdeb1ae605441758bbf050624e459782cf04fe1c9417843f38e26192a1efc3df13ce031418042f19ae605445df82831bd60bc41be43df9ae605441ff8bbf1b760a0c6d58be50606) (q (ReplayFast.packedGroup 6 0x3b845aa8f991ae60ea42458b47019e117c22b833f0c663a3c73d864719b20fcc11f81bd0826075c6e0821912d22c8c6e48a8512da2ca477684ad00161bec3808709094a1c8c0878ced1bd62e2c12a8e970db63b5477480dd0daa22ac3658dab04ad01d64be80b50b0a04e425e858316aa23bc2ca88b90fa227fc3288929172901a603a80e5013603ec1168b51017e3c2c7478fc500ca01a473d86330119039604d80fb017e08b45a884ad1d9a3b847858e8f19b20fcc5a3823f037a104c0eb810f19da002c6e086470df63f140728b491aba024c5aa83ff1b922a141818f9902ca00f431282ef075e09742e085e482cb39ec319841712da2ca42528eed0e4e3c0c19e85010db63a5c1ac8e8280eb026c07d80bf045a2d442568ecd1dc23c2c7478cd907e62d1c11f81bd0826075c0878ced0016370432386fb15e63f140328b491aba219c3cb8b5507fe3e642ca8dc9150a0c0c6b980751cf618cc47182f504761c144b68b29020e1294776872716122c44781833d0a021b6c74b8e8316d2106435e829f0a2e06c44fd8a1b09ce0e844fa40758b2a160c01e862505de2b8453483af04ba17044c8899302be02ac3d684b500ea2d64099408d9dc22d442568ecd19b20fcc0058dc10c8e1bec5a3823f037a104c0eb87010e1212943918b550b2a3e6410c810f19da35cc4b48b231b922a144b68b291dda3c0c19e85010db63a5c741847716d21af46af81e1122901a604d8b550b2a02fc5798b47009211bc2c1803d0c4a0bbc5348287075e1704034808d02be22741fa40e5813603ec05f822d16a212b47668ee11e163a3c66c83f3168e08fc0de841303ae043c67686471b823f1410c83151bd6059413f8b8b165e3e642298255094a04d474b87231dda18cc07240fb962a03ea12ac1131d0908b64be80b50d6a291459541e9818a19520f3cb0110ce1e5c1aa87c9063906f65de82ea836f293c333409b836e026c5a488890e4a1eca0dcc6471b822c8c6e48b691b562c820dbcb550aee08b20b2ccd9168e35cc4b4414591c627fc45c8931123904260c980a081370e7c3cb8867036e06e4084809b02122d1c1cf81e7036d026e559823b02ca0b0434a84670135047e25981bc813717ac5aa85950986238c5598b51075a219c5a38af30b72024c12a809b0f2a0b3444284e30e52264c504818d009626ac2758377023e15a457681450439079e5a8846f0b72024c17d892082130e7c3cb88670212238c4ff88b914be1eda0dcc39f074a04240db822d03d2079c5a883ad11c62acc3cb886715e616e4049809b077a1e5408f859d141214a40dc8884874b238c3cb886713fe22e40848a5f0f6d0e7e5a48b5505010bd650282f4850f018414343539016201a199cb231ae6181204fc09f0ed10cb62ca84c30abd0c763cd83de84a300d4128833285cb1b84413855284af37045908d730c0908464b8821084a7094c12b829e836f06dc17289ff1172238c18e897d14aa24a4084891c836f0c145a841b5836e06d442f431b91c615fc18d8a4507ed0cae3948506863b1544116431b95e629ea172c31b16921e5c433823b156605945aa82e500aa0c1458084c30b2a17ac1df84610f4e1d5400984e10f2a1a8412f85410ec206c41db431b96aa16542618336862b2c8c6b98604860f1a841a987951342167a172c30516a10ade1a38aa48533065c0ce831a850b16542ba84de81cb1b6c78180e484870e844f64237963a3a12108ca1704bd080e013854283ff165c2cd894e839b0ffc40b8b228227044c36541bd87422bcc5be40ed8cfe03b20ddc86915de16420b3c71702cd03c62e080f083471ee429841a18a4e00aa0c9cb5108de02440a9418f9d0604d20c0c51b0a3e0a7a0b2c1bd037219b20a4cb5107521ed424585ab040a052413041638bee0a6209ac4210955031e5aa8615096e04d4063411d8d060ecc08e414b91e20eac32c4149899a2e4209acbc10f7e0e7a089cdab164101c64718070814b36ac6da4071814a01c4089412f87121c52089c71716920314503871713ee270417b8551125213f2052c88900e22d2438b80c500ca044c052812f08aa1c6a052cb550aea0b2c0a480ab095e16540528566825f2d542ba89148227125c245889682132d54261862280e3238c03841018bd6017a07bcb5511e21592038c07116a9031e5aa84b7112101c6038857705ed01c603887170f31030e2ca8a7c814b23c419a407196a201c438b8a07076101c6038871702cd01c65a88071014a117422c843b018e0402052c8e316aa01c450c8b51018e1dac38b886900ca0b2c4f7875701ee02940618497079a084410a81130212058c0a58769016200143ef859513e217e42b6411380e2286438b89ef079a044c0388497018e2d440978100822701c450c871713de0f3408981351229044e24b8b51018e0402061c717018617da080c211042a17844f840c3879a27bc24b80c281ef040408940c78596019427840a583762e8a03cc4b7046e156a038cb5516a2019407b81a1018e01c40b2876b042208542ee8717059621a40c08107017e17e402f89f1014a122c03c41818bba2d445da857709020a240c04165859613c2038ca070e2e21a403881650f6a1da20b2c065059613c207dca3d01f5031e38b8869018e08440b24183930a1a7a063c065059613c2038cb51084a01c41f4407980fe) (ReplayFast.packedGroup 6 0x3d72061cb550aee0bda03ec86909420b2c0d48b550b2a12bc42d8b490aee281c38b8311069603ac249807d16aa2d242bb82f680fb0db44e0851109222d4448581c715320dd454a406796aa15dc1854051968e1c5c43480c30942132c02880c5175a17745778aeb168e1c5c1e08a07105a1a0c47189c1072e07ec47c812e80a3019c5aa8b49018603ec2bb8b470e2e21a425184a109962d4403882cb0352048450388e3076201f402880af027606cc167816b030504ee38b8869015e238c50386c30852128444584cb16a205241b3813b12ae08942fb40518186132c5a884ad1dc23b340908e8f168e0c043198709094a1c8c38b886911c6281c03e83b100ce1b0c1cb8b55169203ec2bb8f5d085212844458deb19ae0fcc6b98d7b037a104c10c8d5f03a62c8c55c8b2f00e206a47e28b8b00d23bb478182ed00a205c413381b3059e05940dd82fb02f20b8c0e484af05de15341878a9906be0faa0ddcf9916a212b47708ecd07e635ec0de8413169208646af81d316462ae459780691dda3c0c7478e7b1d063a5c36d828f063e14cc4548f65139a3c2c17b40518e2e21a44718a0700fa132c5a883b10d8615dc2148b150942222c1658149085a0d9c1d0805102761fe44ab8b67129602c4189841b0b5d060e2bb824c82f31c5c5a88a070762238c1cb8b1508b623e414484b9146e109c4ef83c312922974122859d12ae24140dd827482cb2af409d8a6a82a7242c1d784b909760a32033cb5501862d1c38b88690942132c5a88121140e238c2e8839b0d4606fc1d8807d0d0a05942fb871716aa21a42508071111610a45a48577140e052425188e300fa132c5a883b1162a0b2c0a980670772264c407816b175a1c445778aeb083600cc54941538e2e2d5443484a100e2222c2148b490aee281c0a488e300fa132c5a883b1162a10b41b383a10276255c4a588c30fbe2d9c0c1815282cb2d241658be300bd054e05881648293238c2cb8abd027612f45248651048504ee471836b00a22bbc0ae410d90161a7a061cb5502762f645a3817907820e5c086857502a60d7c061410d82922d1c38b893511c604ec4e08249168e0f0436188e30d06281c38b88690852148c4638233040213cc3db8ab5021a249c1e7879d16162a6c543414996aa048409d8b470e2e21a45038013023904ee09d814884a33b8455c86f9165e0c0c38484a512da2ca4776872f033a0ab436d8f0b1d2e00bc5c641499692238c5a38a0716aa1c5c434807d09420b2c0a4411384e21b5408988aa82930eb454c810082432d1c38b8121029203140438b47085a1b0c1e041cf9716063a0a4cb55096e04842cd8b470e2e21a426a83410f720f0450386c3023a144c0a482e311d2080449587b6829318544e1412196aa2d1c5a4827b0b3621a425082cb0996357c38b8deb09462c540f281211e16018c07d8f5d1f32132c5a884ad1d9a3f1466b83f31ae635ec0de84130432074c5918ab900161be4597830316aa166c5a38ee1029239ec20b84a50e460c940e7825304a2242c06c41cf8c8e2e2c6e08f5d16a212b476681d31dc239ec741818f1dda3c0c500853311523d944e6828f17061b2c6d58b2082930d4428c412180c6166c1a389c3039e110c090814884f72d245aa800706dd06de3f387ed036d098e770874904b63bb212fcee10e5e1c8c77684ad1d96063a12dc4630aae129a085c45300d2129408542578406205c207423f94aa017624b848d00ba24220cecee11daa1d2439a419790ce065c0ce8828836b114c03481b4845b14cc45589be80d33a3c318806883a3357c7668cd903a612b47478ee11522114c3188069094a3bb43918f03067a0a3c0e886cb1b562c82053c0a7084a20ea112c3691296125c20a4141819e05020f9c2c3168e0a5c057826112a207cc0a6825b04c6125445041f3968e0a5c0fb41e180ae2b1409941d19d0a3a5c4a341b5894a00fa0d2c861177505963b586b2828b0ea424589f082732d243bc81f2826f0a3c54440e58a7614e4257875081bb2b9425785f901cd02b64c782a880eb212c07c40698c662ca2030c06116aa01940e8406180c201a403a409b9586245203acb4910ce133a034c08d00c2222404d8af300d22d244338385036a1ee41d0813911de247a034c28116a901860348061168e152413d807516a90186034806101362d243cb886715e624dc49e89430a3a08ec3d4810704be1eb427388110cc901d615b8b51044a0abc0a24061843201a404d80fb017e3b847858cd907e62d1c11f81bd0826075c676800b1b82191c37d8fc500ca24dc49e8943045a14745a88ecd095a3e640d28e7b0f521c046b98969164637245428417094a1c8c03080d105ba03146af807480c33b845a884ad1d9a33641f9800b1b82191c37d8b47047e06f420981d7034a39ec38082191ae625a45918dc9150a105c252872316aa02b47cc85a1092633b403a8d5f10ce1eb449d84b5015604dc03083d705b101d673d8b4716a212b476682191dc2043c3238dc119b235cc35e8b691d06063c7768f03067a14045c18dab0bfd01a604d806900ea02fc245809b16922d543cb8867168e033c57980650b2a03741d4823b020e17e40af8b7113561ca44f382b281bb033c24589bd15e62d444be8585135601b2046cb550b2a12bc19b407580d2026c5798fc5017e03ec03a8b511d9a)))) (q (q (ReplayFast.packedGroup 6 0x201c413813a81b3011443384cf006203f45aa84af0b2a2f0406c85510acd03662458031019e26f402280d91f3203a42458031019e26f45aa800715ea1a0c50983bb01b60e742f988f3135601b2074ccd901d103f61b6897d13fe238c66c80bb164e03447cc89bd01d339ec0228b5500aa18cc11e8e8f0e1237ac06c8d5d121a33b40d6841303ae2cbc4b68b9f0062043c1ff8b8b04be3d7474183dd04c60bb423a84af1ae6001c7e28dc11dc2037c5608f730bf21cec2a386ed0cce3e4458e822d1efd03660228867099e2d5407e8f73043211d47ae8045047a015474786330e1235cc0038fc5006237ac676810f05d235ec29f841303ae2cbc0748b550aee011417b80d881d333641998b8b01d22d542bb82f681d33c2c7cc84f4808b2d240228b55050102ae1f78404814b09841848488808b01146af890d16aa2d2410c85950c8e37046f580071f8a0294385828b08260df40eb8b2f01d20494785813516a23e640558b55169203a42ca833914f102ae0558dc91ae6074209ac97d05fe12bc235412596aa01f4074cdeb1abe2434052828b06fa104c0eb8b2f1cf6105c3858cd916aa001c7e280450c8e3704770820716a23b3425684a50e463e64074808d169103a678580ab17163a0c0c78eed1e060cf414786090d962d2410c8d5f1ae6074c6d58b20815736ac6da40a59bd6357c4868ced035a104c0eb8b2f06fa2d2410c812116462e2c22980ab1d9a12947708b51095a1c8c0528b55000e3f1402285950c8e37042578dab16421b2c74281351dda3c0c0748f0b1f320d0408bc33d03be0a3a074c07d16a902ae5aa80a512fa12bc00383831bd6357c4868ced035a104c0eb8b2f06fa2d2410c812116462e2c2298fc5008a3dcc2ca86471b823b8423a8dab16421b2c7428421090602ac7858f990682077c131825b14023bb439783210e761bb47c88f7f0a663d7435a8a45165502ae03e8b54814b3e640528b51095a3b846f58b490432357c67681ad02422c8c5c5890d0826075c5978e7b1d9a063c7768f0306fa105c74184210906097c5aa80071f8a01143238dc10aee0bdc785833d051e18243658dab164102966f58b490432357c67681ad02422c8c5c5890d06fa104c0eb8b2f1cf6105c5aa8007008a00c4560897d0bf212bc0468f0b1f3227fc7e28f73169211d42bb8547039203bc4778b2713da0344394872b137a27cc079876901563d744dd84f503160d140744045808a2d545a481170afa2452022c11716aa001c0228b55169203f45a884ad1dc23b346f58d5f121a045c01880fb1b5609e40eb8b2f02a233b40d680a51716114c2528723095e3d740038fc5043216543238dc1024202345908f0b0d960c9474281351dda3c0c50085331f320d0445481df026d03ee00380fa822f2d545a48281024a0a2c5aa800701f63d747e28b490aee045c73d82191abe3e6417b8b51095a3b847668deb0c8e3704486800b0df610fc20981d7165e105c25287231e160c943858cd91ae6074c5918b8b1d06063c7768f03140214cc4548f65139a0a3c30486cb1b562c82092c11716a212b47708ecd1bd6191c6e08d5f121a002c37d8e7b087e33b40d6841303ae2cbc20b84a50e462d5400380fb1eba2d2410c812116462e2c0c78eed1e060bb47418fc5011a3c2c50085331f3222a47b289cd051e18243658dab1641045e5aa8b49050203f64be82b880932c5457a811710ce00444be87b30c9604941b386c70fb21adc14c880b00921f6a06fcb1515ea045c523817f10ce25f44ff808706620d9c3d981250d8e0ac435b829910160e1c024c7c5100d01165aa857511122c540188ac1021a133c5a88b49054e01144858acb05fe12f40b588b4808b2c545608b5107962d2402480fd0aea011423788950272037c5738bad000a0a0c52483a1168623b451381ec82d7165c2cd817a821b05fc4338b151582021c5a883a108de0bec4a08bad0f0a10b449084bd0b121ca41cb85d3032204343d9416599b225a40e6414b91c612420a4cdab1b69023e00e8b51019e110c047829716e2227c471806500c62f4c43583690ab2061209dc9ff070d04066b98deb171606e41998b8919b2357438b8a4105960402097c5331eca3e6445440cd8f661b1c1a982b08133095c548407396a20eb42ea801d013201cc0668471067503364718b51075a361404c807305a6199c10e850512a602540c680cc81b3238c38b86ff01b225ec24c412199da35cc5c4411d9d0627341ee828e81db0f1c485823e80772e8401d40eb892a2bb2070c63307ba3b845cf846304c63bb4500872f01c1030e0c5865c811f222c1e7407d8aea0bda033cd73002d017e02b814b03c1014655e822480632d1c38b803116aa014406284af0b2a15d42b3865111de2702018c05f16aa01445a38717018a12bc43484a10b2a281c4168683023a07ec28888e70ca227dc1c48031048e286c1148a8280bf01445a38717018a2d54434800707b6140c50389c1023a18e4009405196aa01442ca84af10b611d45a38a0719ae0fcc6af82eb08262d2410c8f730e2e21a46f58ee1094206a41658d730602074c5918ab9165e019c7e2807d11c6030c785836d1382144449a849116a23b344858497038e12b42d78a991f3216ac35980f904c2017c05880af015606c40d580050bf2023c40d83350216209c41287df01da) (q (ReplayFast.packedGroup 6 0x14fc20981d7165e39ec20b84a50e4611d47ae810f10ce37040198001001e3f145aa8595095e216c0018ecd16a20094022823d1bd633b41748d731af614fc20981d7165e39ec20b84a5095a3b844d58f9900923c2c01bc03f0292073a019c0d10e2e26f40198ced05d235cc6bd853f137a11b4026403399b2199c5c58e83031e3e641408eed1aba067458e8608801f003c0188003008a2d440128b550b2a03ac00080731ee612b47708ecd047a37ac67682e91ae635ec29f841303ae2cbc73d8417094a1c8c23a8f5d092e124c245849f00da3c2c66c8eed064a25a4781873b03722804741853307ba3dfc1478f91139a3d94439838107da0b9c58f8f990645003e0188003008a2d440128b550b2a03ac0008073075a3dcc2568ee11d9a08f46f58ced05d235cc6bd853f0826075c5978e7b082e129439184751eba043c3238dc117c60404741818f1f32140c1408eed0156357478183dd02420bb414781130e760c7c0074001808a09dc5aa84af010e165458a817f074202dc01b81a70a6e14bc189831111c60f4c01980450062000c5a88025010e2d5425780b7034e165429b852f062203ac0bf83a100220eb4000812909d618743d6830b041215cc2b7821b043a2e041d3848080672eb4216894115d61ca45358a71006626ac45d894a806f0114018800316a20094043817f074212b47708ecd047a37ac67682e91ae635ec29f841303ae2cbc73d8417094a1c8c13b8b55095e3d7408785951b8203345aa8595004a03ac022800316a2021c0bf83a100220eb44d584eb061611ec2b9856f045600dc0968521083903367e28bad085a2bac39487b313561344445828111de35740248f0b03d2270412183250292090466c8b8b0a2e2c747418b8308420a3c131831f139a04ba05bc045004a021c0bf83a116aa16542f5851f0f7a2eb42168a6b14de2bac39487b3085226ac29284d111160604477806507fa252a024c05f02890096012804915e601143cb8b5501f6024c0038087020e17e40018b51008a219c5aa8595006212bc42d8547077a20ac406814d016e1eca052c991097e1eb44088664811f279c06240498062000c5a8802516aa37ac67682e9008a35cc6bd853f0826075c597823d000e3f142568ecd1dc23d7425784750aea04346d58f731b6a2e2c02484af0b2a2f042b340499e163e641a8810a804b01145aa80070062021c0248af301f6041c2fc808f008a2d5400380250092021c57981071f322c4458480fb1e16000c5a884ad1dc23b3411e8deb19da0ba46b98d7b0a7e104c0eb8b2f1cf6105c25287231f8a00c4087806d1dda3c0c19e828f07ba3a0c5c580a50e2e0592052c8e304ee031431089c10a2e3364199408f8b2a12bc42d8547065e0c442498063052614b406481ab09ba19742b34049804a3c2c0018b51095a3b84766823d1bd633b41748d731af614fc20981d7165e39ec20b84a50e462d540038fc51eba11d419280491ee61cec7cc86ed1f223dfc2998a011e063bb40c78b8b1b5636d2036ce7b1d1e18cc5c3404d821e33b43338b7106660b2c2508cd880930094785800316a212b47708ecd008a08f46f58ced05d235cc6bd853f0826075c5978e7b082e12943918f5d064a021c5aa80071f8a00c408786471b8205fc1d08f99085a052c66c8969039a2e2c741818f1dda3c0c500853311523d944e6828f0c121b2c6d5840c804b01145aa8003006200940498b5108be0ea42ca84af15861942012c031019e122c4de800316a22d543058611178212b47708ecd047a37ac67682e91ae635ec29f841303ae2cbc73d8417094a1c8c0038fc50b2a3d7425784751f3200940188b550b2a01140018b51075212bc13b80870916001c58a817f07422b9421684b915d61ca43d984291356023a012cf7310b601245c58e83031e3bb478182ed0e761bb47c88f7f0a660c7c14783dd00c600942748395071d01266d58db4804b1654257885b137a0c44031837309d22b5c1c9838d04c1000e0228867099e2d5400184af019a16542b04003808a03fc001808712fa238c52a80bb0e5201240128ab304e6143c2548923034a1ea43d640259cf637ac018810f008a35cc001836d19b225a467682e91af614fc0e68b8b1d062d5402a8e8f0826075c597896d07ba098c11e84170c662e7c12f8f0b14020c84770825b1dda25f452a8497017603444de84af01be03346e085470cce3e641408024809317e42f58ac0804b00946ae804c8007000c5aa848b0062033c4de80cd008a2bd4433897d070627fc471806d059626ac3328729001a1eb41ce82290f86297c3db400396aa12bc2458031019e26f4066804515ea16542f583bf13fe238c024885b014a000c00681970d42167a066c04510ce133c5aa800715ea01144be8a2f01b21ad452280cc81b337ac67682e9008a35cc6bd853f0826075c5978b55000e00c406c897d142a2c2415c8f7315ea295c087823d1f8a01547478dc11eba11d406d8b55006203644be82b9000e28542fc84af0a8e165403e88b50b2a295405d835b092e03445bb89bd07e9036e6ae807d1e160db466c8f9907fe2e2c229863114aa286c06d40cd8f2e219c04380f30662033206dc0ff01c2145c11b40d9808a2d5406c8ab3000e25f4517879715ea219c06d8b5501b2001c4be86b5145e29140468b2a81b708ec3aa86c70532) (ReplayFast.packedGroup 6 0x109404a803d88e214aa017c207000600040d78b5515ea003c003859512fa037401884af10b60cbc012ca550176125c0688688801f2d54257800116aa003c2ca802f09a1003e5aa84af16aa182c01880010b2a17dc012800900061d44007803b858602bc067848b05ae053a01ac5f7058602bc067801b0961009616281f08037123c2ca87510ca215ec16b400996aa000c0008031004a00d45aa8b49000200f400d8009000600040d78b550bee217418987a90b2a130c0738751000e00c447180af058613144be883716562954068826b092e2c3c076803a80372d441d6801a807b00045a4803500122d5401e8b51007e242c00dc5f702be02bc16181af0b2a061c00d85ab041216bc4f8821700fe050c24f81f2807f002401a800100622a8c01e8b51095a3b843198e8f1bd6357c4868ced035a104c5a4821902422c8c55c8b2f00161be418187091d9a12943918fc511c63c2c00189c119b23e645a884ad1d9a043c6b9801700d236ac77681f51e063a1408b403d92fa02d435a8a45165500d65aa8001000600c42fb84af004a033c01a8750807712bc5a481af0ee621ec09f809f16b900d6161849c8013000c0008b5500620024012ca270e4a165425785f7035e081c5a880491136212c161840680132d545a482810006000447185f716aa12bc2a380310b2a216c0578141169215dc07782c300122d540038fc51bd6357c4868ced035a104c5a4821902422c8c55c8b2f00161be418180030002058c74786330e12238c2fb84af0a8e00c42ca885b015e050478584751eba3dcc77084ad1b56080c7cc81c909ea042c1ad835f1d9a2ddc1b6883701a207da004cb5112fa27fc41b8b2701a2053a001c003008a2d5400482811691002600180fb16a9000e0048b550062000c5a880250aea00fc0864025801200d40128725144e07a2012c009000200d4161808700062d4401d80250e520d9c0bf895d128100960018b51006a002400082c3007600c455180af04ee17dc5aa87b3018a07a41c58bad144a0194575888307fa009201dc001006202bc0048b55000e0044045830503d208d402e403580062d440048b55000200c401a800910ce133a01ac3a9095e17dc2ca8aa30792016416180af091e033c2458a3506ae019429b88df00861acc04788e30c16056c21184b9025a087443b84ff0b62256c17e81851299000e5aa80350996001c001403581be00265aa8001006201440048595035e017c01e400980a22d445aa8b4900021654018806d00e61c9401d874d14f223bc03c805b00120dac513849b0105002602f80730e4a2d445a4859500b600240248a270ef2142c0b4803480db2d545a4828116aa001c7e2805116a212b47668e7b00622d240408d5f121a08647ae80010bee37ac7708ced154606b47478dab082618cc1a18be51b6a1c2459784a500da1c8c7768f0305da016478581211402080c2998e8307ba0a3c4e68f651f3222a201ecb5105f611bc5a48081058600f40a9884b02320982041ca4914d629bc0b7836680f323bc485891e80b72d24040805f095e06bc2fb83110b26029c2bc88490ed2016c5994073811a2d2202fc4af0bee0c2429a858080b30ea45d5405196aa2d241408b55000e132a026c0830382079a01dcb51169215dc3928007096e0eb42ea818911c60074024803b0ef20a9c5b982a1018e15a448f80c115aa257c5c740499412117c1ae4045810e047a01fc00116aa001c03c403799da0ba46b98d7a804b238c028815c8003011443384cf0001003e43384ce800716542578560800301140188003004a021c000809315e6219c5aa803f008a00c40018b51004a021c000811f01261e5c579886716aa17ac2ea83ad001e034401b814d053612bc5a88595013615a4238856f09de096201fc107007e12bc5a885950a2a18740078569178a0f8a01fc72905661d54052403790560ef2007cb510a2a187404d40019bd633b417480450062000c5a880251ae635ec29f841303ae2cbc11e84ad1d9a2d5477084af000200f417785751b5636d45c5800f16a2043416f8305075a064c04480a0801f003c5a882df060a0eb40c9808904b9003e7e28f99057a1e1c78581b4800311d47ae8deb19da0ba4018800316a235cc6bd853f0826075c597823d021e12b47668ee11cf6105c252872300023dcc00785eb1f8a00dc24b8493091601b4785849f1dda0c9466c8f0312d207345008b8b009900de00785eb1f8a2d540008f7300063b340188b51004a08f46f58ced05d235cc6bd853f0826075c5978e7b082e129408784ad1dc200dc068871719b225a40e68b8b031e00fc31984751eba33b41748d731af614fc2098b51001612b4766864708be0ea415b84571d1e3e64128403f9e163e6401f4037801e17ac7e285f916aa1654257800110b6000c766803116a20094022823d1bd633b41748d731af614fc20981d7165e39ec20b84a5095a3b8406289ab1f3213443c2805900923c2c01b404d823a1bf2024cb510067017c29e400f80062d442568ee11d9a00c411e8deb19da0ba46b98d7b0a7e104c0eb8b2f1cf6105c25287231eba043c0078fc50066125c249848b00da3c2c24f8eed064a33647818969039a28045c5811d025d00ce0078fc500022d5425785470b2a216c7b9800316a212b47708ecd00620094022823d1bd633b41748d731af6))) (q (q (ReplayFast.packedGroup 6 0x16545a8857505f6013c488890f0c4e159c16a8a4d0722064429a835b06c60cbc5bb805700f500c6000800b1312283c5758b51053a287c23988e316aa12bc13b89ab05760bc43d9842913f6222c018803396a2165442d8032803b1edc00e885b028216745b64031919a05da005cb51075a00040188f0b16aa00ec00885951d9a33b4174810f02ce3364012841303ae002c6e08647000e15ac181807f094a26245a8801b162e287c23986331d1e3d746f58d7312d2130404d80691f3202841408e7b1aba3a0c1ee8ed5007a21343ea884b036e2c7445586d7010628047b98ab708ea043c6768ecd16a212b439389dd064a022401a8b84807b2d540008167007600442ca8007014200344c48b51053a287c47182dd08e6219c332808f05960832018cb5500762d441d5801306622d44433800113120a7450f88e305ba001c006816708e60ed439487ad095e0a1404785950f1a09ac5a883b50002262400d829d02ce287c2398867061602342a7819b0122032c018809909da240201dcb55000e00044c48b51053a287c47182dd08e626ac15d83b5002600ec466809702fe0134081821106761ec43ac826f033e0d9401e403b96aa000447182bb00262d444c482f1143e11cc5a883b516aa26ac003800113120a7425787af02360c2c224834d069e1b9c13485d30076097407b872107ca06ac02b84ed01c616fc33a404b8cba2d442e0825d0092014c025826105f208c407a8435086213e443b81910446083a049c021003e006407884788047024c0118a9e814b124c2088220814302cc08440679bd6019a03dc07b044e19b204fc3450619026e6e08dc90c8e043c6768b691b561032049c20504c1023e0ab809504da049c47a808f00960582012c1ad102e009203bcb51012a055c2408077012627a204cc92501ae2272049c2cb0cc9023e04a8157017a14a2045c73f011d01fe74786330e1101f603f8ee9064a01f439d8a0100f22adc16d8f910115023e03c8f9105ce022e300807281130c5c39e40839dde3c1203fceed0e5d01f67768f048017002c37c40799f8a1ba2039cfc5063101760ca805c806300c45a5407180fa2d52027caf3009d01b60cb8b4c80c30bac1ff405f85a202a4412855c809b056402b8132808b16840d0403b819e2d440ab809513e601dc46b40359b56041200dc01b16a9009617087648037011402680010c2a006c58b82f2803700d45a88001008a013430a8af302da28f42ca84bd0ca2117c01281af019e0b0c00d805f012a17dc54b4035808a0134000861515e605b45228a43006a1c7442a8b48806b011402680010c2a2bcc0b68a3d097a009401a803a80bf082c0ee81d9025500ee0128045009a000430a8af302da28f425e860b0c222d244338797047602b457285f900761d42026c045009a023200dc5950ca215ec2b8848f0bc6006a026c05f009a2d243cb886704760094000888117ce00044bb8797160202e4072404d80be0004030822f009901865a4879710ce08ec02f8061004901365a4879710ce08ec559804c80c31e5c58085ed17ce039202fc025008a0d5c5a8403d86d20f444a74039858600e2012c0450002009430a80be804b0004012803d00a32c5c179403d808a00f42618595066d00f6012803d00a22d245598b01000225cc3d2805f0275014613e8044807b238c012803d0002011445c832d0522117c580897313fe143c3eb876302620d9201ec0251692219c0228ab311722c0413e8361060d0096022800116a200941a38213017d00962ca8001017e130c03688e3007a018438b8869136e281c155807110be00942228987022a04f201ec045011a2d244338797047600f400080730e520142039cb4910ce1a3201ec03d008a023201ecb4910ce1e5c11d8001007a1ca4028403d80022d243cb88671106222c47182f5143e01cc462894d0b3a00f2039cb490002011405f8b51076a117c08d88bf072e026a036c045000209f405f405f96922c04433879480bb0664366405b936e068c0e24059943e238c0ed4051962e2624139404980c60d245d8403f86f600fa022c31b0001010e5a486810fb900fe1ea8221036202c458b8818807b0f3c57d83bc806f1f9c1698199073100c60d3821f041100be2bb859b0696078a015cdc10c8e1322012c5510ad1003e2b7858b0ad1002654f82950055000e2ba8551027500065aa84af16aa165401780010bee01241638003035e039c3a88a4b00120b0c018885b0b1a238c1978037006201240018001035e2d542ca85f701ce216c197800f12fa009201bcb51006e0344062877d16a215a420384d909ae155201bcb51015e0a6c0218689084a0254200803d090100be5aa84af005e2d445aa80090002000c0d785f70b2a00c43a88049006e2bcc3cb809300a100de00085f7035e000c2c68b550b2a216c0738031065e00fc67682e90062003c01b853f08262d542ca800310b600040d785f701ce0cbc0ba84751eba196c525802f16a212b476680071f8a3c2c7b98deb1dc2242c200868901a22cf415f8f991b5635cc5f28db5165e01145038cd8807f00bc5a8800910ce00041618087000606bc2fb8b550b2a00c401f80d10a2a18740f5807480a3039c4338bd303d60dfc1308967077901260078009144e1c940f4404599da37ac13f86050132042a01fc0af16a20a6c02181551096) (ReplayFast.packedGroup 6 0x2e000800700c616844c48ae50fe62a8c4dc856c800f00044c480051abe243467681ad0826043c00d84751ee62d2410c8ecd16a23d747478a1f08e62d542ca857703fa001c00586330072010410a815900ae37040eb81ef1b5625e46f5812112de191c58b8b21031636d40138b2f0a860d0c66c88f50d96095402f807f00d23e6432885670122077c25287271e160cd476a83251cf622ac596873b0dae28044ee8ab7170a35cc082400b8002262450f8595000a2d2400d8577000e2d44239800b0e2e18ba005c57700020a74152400781a218ba002c00510ce133a002c00b000a0b0c0318493015e0882002c00500022624589800b00c62d542cd84af010e00344d58493044202c42a9800f000e13944e188ef0575003e06a8bad0ff222fa006c9890e520042002c00b1546000400d84751ee62d54005859b095e33b4174810f10ce3b347ae8deb1ae608f40078005085e055c006844f000e3c2c02d8cd9004a25a42608f9908262ae40158b8b08a612941a08e7b031e1c9c192873b00f20b6c03986011f222adc50087f50816100c01880d113910036002842f001e08f46b98deb003611d47b98b550016166c00084af19da0ba408788671d9a2d447ae83a31cf60034165878109423e6411c89c30a9600c466c8f0b004a25a42608413157200ac5c58417031e129439387f5064a280455b801d0115003603184af11e2024c00a8478800b003c11e8d731bd600044c48b5100360a743238dc108ea3dcc0058b550b3612bc67682e9021e219c7668f5d064e39ec002844f000e3c2c02d8cd9004a25a42608f9908262ae40158b8b082e063c74184a5001a1e04018807d1daa18243658dab081900365a8806311e211f4006804700920eba006c409008900165aa800113122d4400d829d00160c9c73d800f047a35cc6f58b171b8211d47b980630b3612bc67682e9021e219c7668f5d05ca06dc21b841303ae2cbc20b84a5000a0b2c3c084a11f3208e414089c30a9600c466c8d5d1e16005c58e818f1d06182476a801d00f900165aa8b510036002c031859b001e003425788f108fa00140238049075d001603183d5036208140008b1705ca262414e886704c2240408880050322010c13287df090e11e4421881f0aa601bc426806b024500762e483290b7a00b2007c001162e2d54005859b095e09dc4c4886716a2027c007800714c200740ab8341003e0b2c4d587810cca1ca43dc87ad0a2608a40118497144227544f987b7016200a200fc06311e21704099401d80022c5c5aa800f000e29844c48b5100360a74005827710ce0c9c00e82cb1356199439487b90f5a144c114801f144227543db82a31372207200fc9ab0e520b2c33287b90a261e044c48b51053a12bc0be801f02b2274c208824f1149007e2cd801e803b00045aa801b16a212bc005809f13120a7403188f10b82013400e402985462072011cb5102fa212a00fc85b113d0076031859b040a11f44788b51013e011413080230222051c17c85510096032c0488028801f000450f801d00162d5424388ef000212bc2a58573001e0b2415a898916a205f400f8095090210e4019401f90ce00740058b55090e000425789ab0f02007a019c43316bd007e2cd837b06f20dd40ea801f117a27cc12784111145007e54a8b50803b000450f800113122d540058b51056e1954257809f00c623c42e0859b10ce11cc00e884d007e134200ec07716a212bc04f85c1009a018c052804480330cac4f5801180220352005c00b11c6000450f8b55095e26245a88087003a006446680af007a035428e844d088e113c0274019803a3b3474786330002059c66c827f0e1212946f5800b058633b4174810f004a104c50f898911c60b745a8847300362d542578f5d1ee611d42ca8031006a00ec7858f990066006400f8021085e028c0fb872300ca357419280610e762ae403c8b2f05b601cc3008f91156e28043fa8069006e019a019cb55001616540d7803301f1013e47b81ca807b0ed400887ee806f1fb401b403b8b2a113422784d2806b0eb45a8401d810e002c16188e30002287c5aa84af04ee262400e8035119a03540578bad0e52147457582f10f6627ec01d844b08a2072c1108597157e05cc0328bd702ee0da40fc88ff041e1e4c3fd86dd00b100ee0008a1f001600d400e8989010e0354471851d06ae2d4201ac00116aa2d4400581af0b2a287c4c4847300ea00ce1618001143e262447182dd00990076000800b0586287c4c488e305ba2d442398b55095e00744f580110b2a18ac29b804d067500765aa800700160d5c5a8400b803a00044c4800b162e29845a8801b0c8e33b4174810f02ce3364012841303ae370450f88e305ba18cc7478b55095e3b347ae8deb04fe021c5978d730e123e644b484a509822e2c03483a91e160cac1b38f7308ea1654018807d1daa0f7474286cb1b561032018c40b080610242a3885b0f11007600089890016283c58b8a6116a2006c14e8ced05d2043c0b38cd9004a104c0eb8a1f08e618cc7478b55095e219c7668f5d1bd609fc0438b2f1ae61c244b484a509822e2c0348f9900621ca41b38f7308ea00d45aa8001162e002c530808700621ca41b3859513122d4414e8a1f08e6238c257886713b601c401982cb0cca1eb4114801c806b3c2c21580351cf63a0c1ee8084806b)) (q (ReplayFast.packedGroup 3 0x140e1808d169201544338af500260cc43c6805d00da000a003cb550c2a12bc2ca8568800b00142578b54800b2d440028b4911c62d540408577000e00044668a1f1312025c25c8473001a006431781ff12b62ddc29e4007800e12bc5aa40078002001c5118725000a2d244c48b550b2a15dc3174007800e12bc5aa4007800a2d24003800916ee08540ac8b550aee26ec0c580630b42159c1b880c90cb90026003800516922d4400d85a1000226245aa857703fa0d2c00480210ca2159c017830b04960d1424b800f01a217040d581e5162e002a007c157004215dc03181f712c627cc2388469056a0b2404e80c301a5) (ReplayFast.packedGroup 1 0x169a000c5a78b4702ce0002001cb4f00062d2a000cb4d169e00045a54003800200145ee8005000201445aa80070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000800a0000084400000000000000000a0008000000410040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000800a0000084400000000000000000a0008000000410040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000800a0000084400000000000000000a0008000000410040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 58, 87, 101, 103, 174, 178, 183, 205, 207, 219, 234, 243, 250] 0x40804000800a0000084400000000000000000a0008000000410040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
