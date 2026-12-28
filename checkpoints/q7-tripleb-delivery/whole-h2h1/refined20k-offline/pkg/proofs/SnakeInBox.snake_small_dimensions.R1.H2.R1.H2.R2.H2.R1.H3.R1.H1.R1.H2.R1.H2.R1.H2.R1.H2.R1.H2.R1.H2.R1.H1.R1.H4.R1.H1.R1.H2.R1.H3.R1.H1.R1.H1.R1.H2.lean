import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021842f859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb8569236)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1161ef)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x124898)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc8589310)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe3dc024e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101e9)) (.fork (leaf 0x1021e43b859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdd5b3364)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x122894)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x420740c815)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe65c5388)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe05b9370)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123896)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3544a855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e460881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x103145) (leaf 0xba56d236)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xda1341680d)) (.fork (leaf 0x1111a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xca58d240)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x128820)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdf5b724c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239464869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xce595242)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0xe21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc6d8623e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe2dbe24e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1141dd)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd5da4246)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xeedd63aa)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021842f821) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb956b236)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd85a9248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x120890)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xea1cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161f5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe45c124e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434859) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11718f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12689c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1181ed)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd159b244)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104159) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1c61cc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d80a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1b1) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2444788b) (leaf 0x142854))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb035e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xcd593242)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c7250)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12789e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xe21b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x104139) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2c45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd4da2246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb5563234)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4748b1)) (.fork (leaf 0x10e18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12581a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61b435863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcb58f240)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdfdb824c)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a8a4)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x106a0b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x104147) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x16e2d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcf597242)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x129822)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21c434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758730c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d459835) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1121ef)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd65a5348)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x12b8a6)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb8d6a236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd7da8248)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10817b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2d452895) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10f1f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe3dc037e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1111e9)) (.fork (leaf 0x1021e43b839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11518f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12681c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd0d9a244)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe9dcc252)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d412815) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbdd742e6)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c6785f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x121892)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2dc53837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe6dc6250)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c428831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59833) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe0dba24c)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43584d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd45a1246)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xeddd4254)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20238460881)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10c145) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c456831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd9dac248)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x10e1d9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcad8e240)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1288a0)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdf5b736c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd259d338)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a824)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239454869)) (.fork (leaf 0x104177) (leaf 0x13b846))) (.fork (.fork (leaf 0x101147) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xced96242)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c728e3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe7dc838e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe2dbe37a)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1151dd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd5da4346)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439855) (leaf 0x139842))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12b826)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x102145) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10716d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd8daa248)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba1340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc9d8c240)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe45c1380)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdedb624c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c244)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x110197) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x5602c)) (.fork (leaf 0x1662ac51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11d88a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101b1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b124a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043f871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcdd94242)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be36c678cb)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1161a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc658523e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101153) (leaf 0xe25bd24e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10e1dd)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd55a3246)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21d439855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee5d53a8)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xba15426845)) (.fork (leaf 0x1622b448831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12589a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcbd9031e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x115195) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe65c5250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x123816)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11a804)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1e9)) (.fork (leaf 0x108177) (leaf 0x128649276))) (.fork (.fork (leaf 0x107147) (leaf 0xc0d7a2f2)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b324a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x122814)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0xf21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10317b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe35bf37c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x124818)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb7d68236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10415f) (leaf 0xf05d9256)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa62273c3250c46198430d44d783ca0a7226ac77b1045134e14e8a85052d132e4158ad1105112ce4ea8822896306f450c44af942a024c15280d8895b102c28884e8895721f44428a328937144c4f38a1a891b20c4246449590d2218c519446588ca203c246c835063d0cee19d82fc8913286c2888487813e0902242ca1b144e13a4031824088f3043c088830e88eb286c1258a6f048d11be04f89d91435119640582bf101d118e50a83ed0112035222cc3b307620bf222ac3fb10b5113e1c78395061d11267618ed287730ee4683442787723412211c3b91a0510861dc8d00883b0ee467f40f581ea305220dc0f51825101e07a8c10880b03d4607440381ea30320abc157180d10060ab8c0487ff055c60143fd82ae30021f9c15717fd0d161a28be887e30d145f343ef868a2f921f5c34517c50f9e1a28be087cb0dfc5c443e386fe2e1a1efc37f17090f761bf8b8287b7077c5b3437986f22d5a1ebc37916a90dee1bd8b4887570dec5a3435d96720eac1ae8b2a87ab0eac59343cf941e18ca1e6ca130bc90f2e50785cc8793284c2cc43c7941e162a18cca1106310c1650683048277283409d4055942201521e2c76714450f0619185c50b7d0eee68d87831a390ee667d800119f90df60dc8a1886ef28640288a1e86eb022403f435f917e2304181435586c601041b5434597ba0c945ef415797f62ff40aaca1902aa055c50d864114490cfe5f58a6917d90cce60b8c1903f7062450c40f598120ca460540e581ca2ed2005c00b178a2ed40fd800b06da0dfc5e280f516f22e245cd800b178e2e945d741fb971a298c5c740f5976a2dbc52d8b7080170ee407a837f17160db45be837d16da0de45ae81fb067e0d141aa835f0666002c7688ecf15d9002e0058afa86670ccc584435f86ea2c4a1aac35f16410d161aa8b30867f0cfc5a041fb86ee2d3a07ac37f06da077c1bc837b173e2e845c68b8f17122de45bd8b6f16d22d5c5a480f506ba0d145948b2b164a2c640fd8b1681eb2ce407a8b3287732e945d943ab87562c541908b1687570d1458c437f96fe0c9c5c0436d83be0df45b541df86fe0eac1b6835d068a2cec59e8b3516522cac5928b1903be2c5a1d5c37b16950dfe1bc8b5886fb0df41bd837716990df61bc8b5a86f72d0c0018b4486f32d441918b5286ef0cfc1b68b3e867f0d5419f8b2e86ab0d7c1aa8b1e86bf0dd41af8b1086eb0dd41bb8ecf1d9a2baa1bbc00b15f10dd61998b0686db0cfc1ae8b2c867f0d5419f8b1c86ab0d7c1aa8b0e86bf0d7c1b68ecd1d962ba21b6c00b15ed0d7e1998b0486bb0cfc1a28b1a867f0d5419f8b0c86ab0d541ae8ecb1d922b9a1aec00b15e90d561998b02868b0cfc585834506aa3b1c7628ae286ab002c578434586662bfa19fc33f068a3b247638ae4868b002c579433f96020cce5088afc80172834577400980122aa4005433180122a9c005432f80122a94005432d80122a8c005432b80122a74005400780122a340054005800a290c0034329800a29040034327800a28fc0034003800a28f40034001800228ec0014325800228e40014323800228dc0014321800228d4001431f9426283c517430f942228345164303941e284c51542fd941a284451442f78016281400442f59402002a179c9ff00150bc64fd800a85df27b400542ed93d6002a175c98d00150b9e4c3800a85cb261400542e39136002a170c89900150b7e3cb800685bb1e4c00342bf8f22001a15dc78f000d0ae63c6800685571e2c00342a18ea6000a145c74d00150a2632c80068507195c00342798ca6001a12fc651000d097630c800284b3185c00142438c2a000a11ec613000508ee30880028473183c00142378bda001a118c5eb000d086e2f48006843316f400142118b76000a106c5b90005082e2d78006841316ac00342058b06000a0fdc57b0005077e2bc800283af001c2bb8004836f001c2b98004836b001c2b88004833f001c2b68004833b000c2b580008337000c2b480008333000c2b380008323000c2b28000831f000c2b1800082d7000c2b0800082d300242af800a82cf00242ad800a82cb00242ac800a82c700242aa800a82c31544004415f8a9e00220aec54d0011056e2a5800882b3151c004413f8a8a0022095c523001104a62588008824f12bc004412588060022091c3330009047e198800482030cb400240ff8652001207dc327000903de192800481df0c8c00240ed86420012071c2f3000103461788000819f0bbc00040c785da000205ac2eb000102ce0b58004816305a400240af82ce0012056c165000902ae0b180048153058400240a782be0012052c15d0009028e0ad8004812f0564002408b82560002042c129000101f6092800080f7048c0004079816a001203bc0b1000901d6057800480e702b4002407181560012037c0a9000901ae053800480d30294002406781460012032c07d0001018e03c800080c301cc000405f80de000202ec06b0009016e034800480b3019c002404180ca0012016c061000900ae02e80048053016c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10d621a8a24886710cc5124431886228920b6c32902d90cb619684b4837706ec50c41af835e285a360c1a9142d01b6001806c834b069450b46bf8356285a0d6c1ad142d186e192861a848b091450d4247848e286a174c00705d109261248a1a87070e0c50f46bd91ae288a35bc8d9144519f633e8a168cff19fc50b46798cf2285a35ac8db14451a9e19889f887170e2c50f43818702287a004c00914051a5e4ce8a268d2b1c7450e469391a2288a346c9a5144d1a264d08a268d0b267c51344eb89d6289a341c29914390a6e14d8a1c89a7134c50e4553864616fa21fc719143910e638a8a1c87df00242a943df887210fc518437b87de0dec5e98bcb1792045c50a437b87be28545d28ba906f62e3405f8b8e8d0333341598cca834f069c50b434386820d0c17e467b9432060c0a6837c8cef2154569885a8a5f14bc51146478c8e2cda280c5011d2d19d62808e9487bf0f7c5df46298c522d8a153c2a716e519ce4b389428cdf00ec02e83648cd339c44b78e72872f35bc1cb8d708ccf327c3798ca08cc336fc41b8dc08cbb327c37a8ca08cb70b5444486098c12041232cc36301fe0d9232bc7b910ad195667082d519bd194e6568caf193e32846498a891915194636f8a1a8c9f285406a8a5d01a519364358867066e0d8a325c5fb0e29192639387168c7b054c219458d86d6291c1b3458580fa01ec1be41c1838228622adc2d51432127c028837c8a3f053c50c442f906620bc51943e3942a037452380d887b7286c1278248873f12640ba8470870f1984334830286ff27cc2c642d585aa28621b6c55b144d0d16072859e867f285c07282b1034d077e1c38a1e82af19ac3368302827310bc51240f586421612072c1390a3e285a070ca1b0c7a1bb437140c99ade0e7c6b8400b867e192407a815706f22fe41a283e307b6002c0ef836d06fe2f645e48bdb171a2e940708b8d17922d7c0648a1481c32d9c5bd80e5171a2f240708b6e81cb2e245bb8b87173a2ebc0728bc087b70f6c5cb8ba517590f8e5d283e3175e2f0c0058bda8c930ccc611433f986e30d43248c25067e309a324c37917ea100420d83f1866630821bcc3f10c920f7c5e1837907c62ec2324cbd707be2ef45da8bd5179629945e443df86f22e945d6437b86ba2e4a1bcc35d07b62e621aec3df0c92192c1bc837b0c8e0d72325c62916c919261538b748c8f2ccc0298b348c8b33b40038cee8c8734a40028d2a8c8334dc3dc8d388c6737ec4448df88c6318c45118e6712c239a2318ca171cce120c734450194463a4c2808e908c5b3acc1988eb487cb3aec0048ebc87c70f6c5ce83e5054e0db45bc43db87c618b431483da8c5b0a9c5bb462996be285404a8b608667305c1998a1d0cde30621ddca1f1a3a346c1dd83171449187e12982270c3b023450a42418482286a138cc9f04e2328230cca270a862672153cb6f01422dc20decccb054e33320dcca190372028c0de42ab94460aec15588d08c2f392c21e8e4c875f288c46b8acb11b10e961d783a5061d185650d814b0b5d092e1258a1a8c27019c03582248c2301e403a82248c1f14045114605943e113c18780470a4917be51389d5116626722f6c8ab115a0c0a0fdc1fb0cce2872280c9b10a02289a1d1c24f04a2095418783a1074628c20f4c1e703d20bf22f5c9ad11462692159c72f0566285a2f4c47308ee28c22f2ca570451178e50b8175142e04dc0e381ac8bab094409b822a8b9b11e4187803901bd172e15b80d8874711cc1d1836a80a7014c50c45c18182030c17e45bd8832105c17e45bb943e0e1c526838a8b731d9443389ad101516de4078acb102116d651280a5016610c22d9c44f06c90a5614a829f15161c822d8c8d3144514d64168535104516be12882488b5b090412380a50b57094c18745a98e5e28541f685a7812603522d1ce4b121e39322d0c9510f4224fa2cfc22514a608a22ceca1d0596166e0b884d28b33043418f800508f1098664f82611941165e6ca87f28b2b1a2c3488a328b27286450f8561093215341c081b901de028c187459193aa276451285051435162e3cf88568b1329ac0df4583916e22d41814385870a287a2c0cc5318d115fe64f8257194115f63bd857b905a2abc4134579905a2ac4415453b852a2872121c2430a7515de32f85758c4a186a2b9ce7b065a39f229ac2310a6915c6166810c8adf221c265456d94b2041a2b5cd911b4d15a6703832b1c11157e74e855e8acf228451145658596041a2b1ca9b09e1158650f84990709152e2a58ea68abf152c752455d9212241c519455b89e629fc274455991fe289214bca1d052e29f414945578cca250a2aaca1f09220e1a2a8c62b063d153e50f8499070d13be27f81eb09dd153650c84990961152e750832f1d45151e2488a248a8b1aec35c83028a871adc35a83028a7f19944a1453b847219e20e1c1c314310c6618c85398f06289229ac2df063d096e64f825b194114be3b289ad11a514a650e86650e39149e14b8a1c85270a4c50e4525943e0e24548838487130e2450f45238d62289a290c32f0a51147e3188a22814302842f18a1a853b2874165829c8a3b0a7450e451389da289a285c339066a0bf2282ca1902a6124c1be433b867a0cea15cc823057220a2281c153085513ee50d8147049513de3428689091913d650e82a503e6) (ReplayFast.packedGroup 6 0x4cc0b784088fbb17144df874e8fb7258450b47d98cbe15d23a7c7650e9d0b7635b82dd0b611f5e45288a706051f563ad86e88fa71c9c33287208fa30bf40f4812c8f9f242c486831e8f9b26bc3424589942e072c01d81a8896328642c484b08f9719944a989468b4f285415885a68f9328944eb8a1a8f8f0b041678a3089df13bc51347c58e76286a3e1c20103fe0bf23e0ca150562021c06a47bf82e205dc21c47bd829a10223ddc41308220bf23d9c1a514e2069a3d8c1c703960c3a3d7c2c5055205c414f47ad942e0ac409981a68f57289c4d688a90d091ea601a818b0d891e762f985528f3722bc45883028f331edc42a479790d6219c50a847b007a0d923a7c86710151d2e7148e408e9338a471e44219c3637bc21047479b8a37623a1cd9b1b691d066cd8dae8e7335d46c4471f8776357a38dcd491abd19166a48d648c8319143204719994a32ea38bcca519811c562f38c8e8e1731e4647470998f23252201c40318d10cce1998c448c9330ac6224631866630fa20ecc2b187d0ff61fe87471b610ff61eb87431b390f5e1eb87411b150f5e1eb87391aed0f5e1dd871f1ac10eee1dd83d707fa107468843bb8776352a1ebc63107ae1c6c66946318c5a1c6465e462d8c1a1c5c653460d8bce1c5464845e78bce1c2c63d45e788061c24635440387e6100c62a43f386660fcc62043758646004c22c837486670f9c1998c2c831b061c50e8175031a192450b402f801e0034190804d0a1600ba2bbc32511621ae42bb45a58e9216922e7c8970b9d15064f489228a7b27d44bd451b93ea2482254c9f50c190b6e4fa85e682830b6c0a040578952015a1d5c5410a350c762a0831c84eb150413a43078a7a0c1a1aec35d17720eac3188bd087cf0d741f3862d177514063a585008ae715cc3a747958e961d3a3c9ce491cb11e467238e588f1f392472b478d9c8e395a3c5ce231c6d1e267118e348f0f379421347859b76374a3c0cdbd1ba11dfe6dd8dd08ef336446d447779b2636a23b9cd6b1b011dc66b68d808edf35b46c1476d880e3552321c6431aa91dae3218d568773331c1dc476999920ee238eccc90e391d9e64e8cb08ec3326c658475f993a32ca3abcc7119091d566398c868017002c63047538016317a1aec75306ba2e523a9cb9117550f9675583e488373aa41f244019d563aba1f8cea91d5d0de61bc8c4887ab0de4623400b86f2002c625437b87aa30ba1bcc75307e2106c200837b06f22fda3a9c3d518651d461ea8c3087cb3ab41f2454b9d3e152a280ce8f0a011d3e74685008ceb3a2c33a474d9d1219d22b9ce650ae51d2e73185728c8f398432346339cbe191a314ce5d0c51109e6fb8426884737d421145699be615a43198e008ad315a470747479b321d0e6c387419ae61ce66ae871f8776351a203cd17080d190e68c8406880b345420243ff9a260ffa320cd0f07f90eee20e86410c8634341dd8d1e8c87190c69646418c8234ea1dcccdb07711c7666e83b887d733641f5465599ae0faa1eeccd507b9191666883d6883b1c6c20e8645199e195467146458c8a33c238dccb90e33328c38bcc8d0e2b31dc385cc670e133144201cc3d07e70ccc61443e7979e0eaa199c6310666100c1f98bef179a0f9a199c333183518c65db862d97222e9a153cb25054d112659182a687cb11241f2862d1d710f961f28ec088931124318862d1d6d18c61f28ebe8ae715cc73c86311cdd15ce2b98e828c8f191c73b86311cd9191e2b98e808c5318a473a86311cd518a62b98e7e884f109c3198e04884f15a47094423884618cc70144238ad23842210c4210c6637fa210c5691c19101e20384210776349a210c6431a69101e3208d42880b101420383bb1a49101e3218d32880b19046a043ff87fe10141dd8d22880b190c69843ff8c8234fa1fec3fd07fe0eec69043ff8c8634ba1fec6411a790ee61dc83fd0caa33aa1fec64519f10fae21383eb0caa33a21f5c64519ed0f7621183dd0caa339a1eec64519e90f5e21083d70caa33921ebc64519e50f561ea840706f62fcc1ff43d58666307a1d5c3ab080a0ff41f58bf087570ccc60e42a787ba0a9c31483d707560f5432345c3807e28522cccdeb1bd221aa1fdc3fb143d0e8e12983a2832f178405085d90b3106560ca8197015e16ca2d6c5ad143504b61928183029a04b22dfc3230b8616fa2e3c3230b8e16fa03fc323010e01fa383c3230172027c03f45e584a204dc2f285d48aeb0c942ba45eb8bd6289a2d7ca1b028e16ba380c3250302053c09646ff93aa28944ec89db0a06286a37ec337143d1bd616a874285af0b5416b44d7943a0a9426b44ad895a289a279c5fd0d460f0214cc857156a217a0d5ca1d0a7629cc14c41a9942e06a453381aa89db289c2798a8509d9090e1218a168adb15b408540b7864e02da278c4f1144d13a62748a268de713cc513442b88562892371c6e314351b963728a1a8dc31b8450d46e980021d52373c8d514451b7e47d8a248db7240c51246d991fa2892197c32f13e11b5e47c8a248a93240451243318662152236ac0d914291b3638d8a1c8d971c5c50e45f1864e17c21e6c0a107990be600082f888130c94096432b86561022363c32300fd034e0698a1481bb037450a40d581aa285206bc0d71429036e06d8a148d8b0c8401741bf837e286225ac42d1449))) (q (q (ReplayFast.packedGroup 6 0x1ec5088a1b07b6095450f8921066e1532097c8570f7204bc50f49fd832205ac4fe8a1c9423275c512855b143d05ee0bd8133141f26dc4d34a0d80a21582505c86b10ad27e64fc8a22923f0fec48f47db8d62286c0968a188a9b039451186e70d6e0f143ed858c80bb287c50c804909320e1402e854c9413011c2b64a07944626b445189f8940b27cc50d412f825e00f42278366812b025450a4a03942e11ec0d34a01942e05ec50a803d08f61eb24ffc8b900060c3a3e4ca1d13f61f2450c49fd8e4e198c36549fb8d4a26cc4d349f98dce2adc35a49f78d62275c4d349f58a3e10220d3c03d034d16ce19b85b293e704c4128859e93e300e448049ef8ef61ba24f6c499143d1f5645787d48efb1dec3be42459436092452c8244837f28640df8a4b038127ae09982b1044527a61f687f88fab1e7c3ea477d8efa10aa1cec39d1461276e42a87990f6a15124e9c2b70445274639780d3007228524aaca1d05aa0b344aa87e6939f050c50c49c98c02270406e47c980f604b40a787c8938b0b341be49b793b227544db49c3914627544d349c1822228524dbca251302286a395c7270e561b024d8c2ff05f926ae08380690205268e4ea89a6934300f423f83628ff717d43fd499f944e1bc4344499d93ae1a5a4cac0d500e2035a4c8c1a701521b023edc47b0fb5263e11180ab044d230e180836a9103044c08a8a30828b04c40a28408903b285c31789530cf10c5e18b8a1e902b22741f3478790d60fec42f40a3944a10ac21a80a310291d463cd87d48cd319a4461437b8cd230ec50c8a17184e21d41bd8c4318ad140633488808893112428045998b321e1a210c81d0b321082314c4490c5115a62cc85688c8319a43a843bb90761902153c66910760a9c1dd8d6487ff20ec1ff462d8cd20a9c3168cc0880b20ec202476d90761db21eac66907a92636334837a86670a9c334833286f319a41bc471f854e19a441d871e87af19a441d82a707ad1c5633482a70e29183633482a70c190ff6153883b0cd20ff2318c2a70cd218c24c5c2a70cd218b465d44038cd20a9c20143f38cd20a9c1f943e78cd20a9c1f3435d8cd20a9c1ae45e78cd20a9c2f38c948eaf002c3ab475580161d523cac4490f2915ce22485728c8f11243234633889218ca3c5c81d0f151e2640e87888847166421144278b32379c2134989903a387a4c3c81d1c41261650a8111006e03724c0c151081125fe50e82c709ad25ee0c0818505f925e6512897582a609224b9c57f195925c606d8a450da925be249814f06f925b60dd8a75038525a664f826f1941259618b882c92c70e5401c83688c8720ec2cc881d0892286c645857f0e1632a438b8cc507d61c7420286431aa21dcc6b3856b1afa1dfc6c787871b461e246db878d1b9a1e546f0854b0846232c710855f1c621d347218e530c65258651386b113b21a5a4aac6b11435252e2ec88269293287415281aa926b0394317822a926728740c382c5053524b67298e550b4638ec71f49299c9622e47264683943a0b1c05e8682924f392c7268911122e12aa492c2a70cd230ec201492386ca24861c883931461247e50f825304a2181448dc44f06220e2a482c093012a202a481c7a510ce215a480ca1501ae294c06d48ff811a094c11545a7942a00f41f685a691fb287c1cb8d7c91f7313443a868b142d23e61cb8d7891b7152c3a6855f1195236648784471449235e1fd838091ab25444a248d3826608aa468c0931429233e51189ad0ea71d742d8400b8cd21d4c4678c39119a230c00548cf87aa002a466c8751849207670a84151c2d19a65f580e517d911263348a25103a2862153c2a70b861122465ceb107c9230e1bd8378917b17d42ed8552917701a403386d4808712442154031808600c436248b99236246418f489f830e062449f459d943a02f42ce44a38946124c4a2489d9796045c5e4489b818a215a273c5f50bf20c0a026c3030b0618fc2734033809a00ca402c8a9134d00ce01986c485770aec4024297943a061c1658296913328640278a19093e054c0c2837c912f0c4c17c489381620c3a1ccc399061d020604d8080852728741628292912338fc727488f989a0774627488d993e1bdc650488b98b2222661d841c86bb2e941ae4883807e0352440cc3b07aa286462d8c5d10ea310c612837a90ff35e443dcd4d1ac521e66268687189d21de725891b1c9900b636a802d01a921d662681cf189d21ce5128139152210ca438c8350bae20a2437ce2d1c7d1be637c831e90cb324c42ecc7518f9216664f86f91941212e4ab893e9093204c11b880a908f288c454876512a20a0a0f8c42f105907be0f781f105f9211604e80b6908701140dd46f193aa145c5124231905a08c441146eb8dd61bc2090c5c5060504765e58bc9023a048418748418c360c0a41fc2cb02051bc63788a32907b36dc6e6408181021b1a41dcd09078a342a149c18705250c5618a82f8841719e4105867e907325344aa8a32904b0e1c49f481d9ce2128c739481587be0c3a2ceca1d05521672377c6ef063d204663e8c92901f17142a9480585be20aa141c5b105061ad23fdc5dd0aa51fe623d803d06c51fae1228a6b048d1fa650b86590f621b023f3c439157a1b323f2c2c5053d198e331865f060510564618a27082a22e451247e382661f860a784088fbf) (ReplayFast.packedGroup 6 0x2852092c9b90d4d036e50e82b300e710fc56386ca804b130426e82d9098213740398223004a0a9450a402589ba130403b8613143a17ec300802507f604240858a4b1431009626084dd0c2601dc50e85fb0c020cac26e84c100e6088c0ac82650c2601dc50e85fb0c02057c13685fd0bfe2e9463a89690c2228bc1298a1b19121a041598a3510be21ac06d84c918c61d1c0128a311baa36fc65a8b8d176a0d742808c6f1902325c6128a1717922634199888b18da31f42a38cc30caa10146498ca9197e0f741ff8d53124a1c2c38c83bb1a9e35a41d686451afe1d5c3b083b90ed61dbc6c28d8f0eee35ec6c68da50f0216643328e9909be3a1c6d581251b6e1ce46e68da11bc236cc2118dc9130e37743c58569131238cc50f8a4d021a0b5434a86ad0a9a28dc3bd8a251c76185c721878f1ca615cc712854b140128de02b8a22865704240858a4b14310b662cf8a1485af37246d58db280af17b402ac75d0dd1009626e84c10c22094c03b807310be21ac309815f04460564132826d003200941fb8a1e804b0424085832b00a6009452582d705b2015c490805482bf057c0ae8108875335c41d48d6e8e8f287430083ad0d0232d44b48c75171a2f246128ba50bf62ed4492870b0e320eec38d8d5a875b351443341259ade35c409283ad146110863a38420946b28742fd86010bfe17f450e87b5145a287c18186ad0d2a286416a8051021928be30e84dd0982088c1588a14945b1ed40ab4a2b943a10fc36582d5158e091a514c73b143228860288104942717fc2fe8582942319ac45b893c835b285c0d78a490359283e18187b510a925c64b88a14940b18bc4a985b0940337546ee8569131238b471f8e4f0c8e1d342af88ca93fb088c039822893eb286c6448667136f324c6544815942a2e9440a49a3930e108c6f08dcd1b6e368c6c788fc93370d7c3da86e8908b11e442245ab84a216aa4adc921136d223650a803d0562034a257ca15017a12ba3d2c82d1056028455880b704a6286a3c1c42b01f610ca37dc7b510ad19762ef85528a3f147c2ad4653993e328432e86fb14650ec61d882ff066a225a1efc113022a0f7c23c4547995e194c6448c928a7327542f54317911a216418f4237888628c20f1ccb7052232d20f0c3170a7104d61b38a8f06c9016e41b85208083010402d80d2825f04bc42d40ad83c2078c51840ab817202ec17e407d80fa288a045c3e9146101f645484e1099a136c29b8a1d00fa285411b8547015626b405680e500f626b419285ff0bfa022c1818a1f026a1ba449585b08cdf196433740ad944a039403d8a1f066e21cc05686fd089e0c3c01c8783078a258c435885b07f618123c1c3370b62114c4958a0b06c902ae4d68a1d15b627dc50f833700f60914055844f1432287c50d82cd09320144120856103be275405083fb0f06208a337c66f061d174e4c38e308a8f01f429b8a1d09c2136c50c89ad025a114450d8a2515b627da11bc2370a8e04cc0728a23142e257c297458b8e52256c35345478a6e287411b84cd09b6266c27089ad134628942288a18846f162c4fa84cd09b614dc50e899b00fa0c94270899713fa1e9418182370a8e288a11bca1f00f6288c4518a2510e6124405686fd08560c3c18b80031172174c41382370aa527f64fa886710ad151e45185471449162e4fa88670b1527d629b8a1d0bfa0c942ff83030f3e133426d808b13ea22bc51149f58dd2287c09a877b0a3e28924cdc99b0d62286c43389d70bfe022c2a2879f0dd2287c09a877b02a228924ebc58b10ae1e942a249cf812616e24dbc4730bd222041f483f706551f860a88872825f215c1fd812e8fb72894249842a8f93289424984328dfb111436cc90f144915362ff85fd0605151e2288a1888d3040c52e810488a3060c3f04409943a17fc4fe43a381ca1a4a03ec07d1152288a03ec4cd0a6e2874192807d0bfe17f418184db0116287c1d187b50dd10e8e09a877b0a3e28921aac6b102f727644d341358efa1dec2a3408b8bfe0c942fe83030eba288a03eca150fb601f409a83c5011627e450b41358fb605ec29b84db09c204d40c18a18826b287420489f502aa0d54512412f8f720172045c1350dcd01f63ed817b0a6e287429585310986136c26684e101161f6c097807b00fa1f6c192817b0a6e287426684e1139e288c4fc875d0eca151418189a70fce0b5450882410142154c3fe88570f72287c227854c825f285c09a8a230dce1d9423d812f10d61bf43fc408b94021f242cf83a3139e022c20489f502aa28941aac9b713461b643bd85448117022c228846906aa291c1b3844f143d0e8e50e8a010f92219c2c58545134e26dc0fd8a230d961d9448289d286ab1024228845b06d60d541d1830f143603bc4fb842a8f931f2420481831431273e29b8a1d0986136c26684e1140a273c4d389d70e4e04c436581fb0811275e4f981311436167c4eb80a5016610cc22d8408940b1a943588a048fb726b4511417b82f626b4511417b8a6e287426d84e10fb61a944fe817b142d1f6e0c8816b0a6e28742958531099a138426184db141e14dc26184db09c2285450e86b1143627cc50f8903066e113c2a687da941f05ec50b87e70cc61b2c4d38a13141e269c50e87e705aa01f403d821304922842507c46d141d284e4818a1505660b54111822700fa)) (q (ReplayFast.packedGroup 6 0xf2602786c485b3289c3db835f0d2d0b5e45489ad0d190ace313861a84ff06443bd805684ef26f435341e383e60a9411341bd8d3e05ea0c7ca05144502fe2e2865c809b06640c7869b009901d605f8a14804f16643c4402594320b5c42d83fb10ae1ee450f84dd0982009403a8a1714ce082403881331b0a132474c8c631baa137c74381bd05ae216c1fd84dd0982009403a8a1714ce0824038804b03c602ec5d1802683c7221c08541bd88b236ac6ca888700a209dc0858105196a019416682fd1912038c1c084991cb61e8c6a2827e804f287c1cb81bd03c625a463a84dd18c6047403a8a17184e009416b8857079221d462b8c6d18fa30ec5c783e7083a16043848ca9197e0f741ff8d5b05b231bc6408c990a8e330c32a84051aa6359c47e87570ece1da43b5876f1b0a363c3bb802702e6216c02583fb0982299c3a3820900e203946ea84df1d0e13243d18d451a9a358c6bc8d8d0566396c3dc8a1f1446285c26484c10a6214ac2b08453126e24ac1c983910d820ebc0e48a3104da148422186d8856738943308da50f0216643c483fb023a25a40de8c751d32221c1598bb5020a0f5c1668c88879326345c78649174a0f9a16ccc270cd2263450b8c5b18ba21d461c8c4285af1374260802500ea285c533807110d61874446427f9c4a19846ad8a1f072e31d43ab89690ec206f41dc876d0ee615ac3bf85990f1214041bd8c6f18da320463e8c970a8e324c6618ca90caa32fc20283dd1aa20ffc6b382d884ef0b5c13f827713550b5e0388209020a0a1408542b39c4a0b5a03ac07509ba13041598071054a2852159c2b300ea02f450a42d79b4236e46e68de105ad0ace03a81a1054a2852084c109149a0432104c06700d6089a0d0ca15011a0f8a03ac4dd0992130450e892d0d021cbc1598a1b00ea10e42e5892d00ea10e426e84c109922874340872f0566286c309884d143a1374264892d0d0200944fe84c110d61cbc32785c30566286c03a84390d5e089c132826d0342288c07289530cfa221c44282090a6214ac235845d07d5082650f893f128217b445082e701ea2894029820909420f242d289768c27268c42a45cb9346215a2d2c5a513050fae1fd8a1f12420e140288a18875b3894511874b1caa15cc2a588cb0abe1d343238e4f1ca2168c71d874880eb01d450f415f9b9205764c48ddd0ad101d60de8cb512d231d426e8c63034230942808c6f19021304264892d143a1a0439782b31912325c6568cc30caa10145c7811d174a0f9c4c68649111631b463e8c93195232fc1ee83ff1aa6286c39d8bb5124a1c2c38c83bb1a9e35a403a802513fa0fac113806b14322804435864f075a19146bf87570ece0ee43b5876f1b0a363c3bb82d504ca09b450a8dbf1c4a039474c8dd509be3a1c02881050cb605746d583f710aa19dc0af877f1b2a16641cb8da30f1235e46db8d8d1b9a367c6f08db3084637244c38ddd1c6215a44c481591cb614ac24c85e91256184c2c280cf0b95280642d8a1f00a2196a340ca1d0042006421f86cb05aa2b1c2d6809d1435068626e802513fa13040998a67034201c41598a1b044e01ac50a864f01ba21ac055885710b6000450f83fb0f6e1a024fec08d14290ace01080190b56089c0468a1480eb01d415949a38f6e1ed430042d78846261c7188159131215a416b8ddc925b199450e42d99a9a0b623f5c0210032286c2d5809d0fd521164888e4c8acb01442b247a58fd6286a3a3c07500f2089a038c07100ee089a38ec0210032286c16385ac8d03287430087e705aa28a2309c7b906d6248450f46118bbe19743f884ca8c031abc35683028b97170c01a867905fa01942e5415f90aa00940af8e5b126e24ac07283e082bf06f45d2815e8567287403c806f05650fae50e807700d20ace11382b314550f863ff88030b610cae144831e85b3389450f8d5b11fa0e5c6b18d8f1af2368c6c68db71b3e37346d98de11b92108c6ee89870ad238c44c481588503008400f801907c106f634081bd1439057e33b8d4518ea13746318b8f023a0f9c2808c6f1902325c4c68649111631b463e8547198625a46498ca9197e0fac2028d510eae1d8438e876d050236ac42a861d10d6008400f80191b0a132474c8dd509be3a1c1ee815f07fe165c6a683bd1ad228543b784790f4a12bc1508d5b11fa358c6c787770efe166416c83bb0e321c2c4928bb50656286c1f0c5ab10890cae50e873b0fce1abc35687b706050b666a28a1f1ab60e5c38d8d790e7236346d08da51b7236cc6e68dc91bc237742118569130e26243c58e3302b10a066df83e11b810476010801f023a28520afcdab0cee35144c68b8f12d231d46c284dd18c637541f385010c92222c6378c6d190231f464b85471926330c6548655197e10141ee8d5107fe35346b489a31ab6375433b84dd0992137c743815f072e287a0afcd4512d231d4631898d171e0f9c324888b18da31f46498ca9197e0f741ff8d4d1ac636ac6c2850118de320464b8547198619542028d510eae1d841dc876d1ad21dbc2b5877f0b321e2c74c8d791b1a367c6d98dc91bba15a44c48e3302b3288c7128e2d1c8a1e4c3ca854b1196157c3a6892d0c65009626e84c113fa009450e82a51429009626e84c113fa05640128a2f0502285c50d89fd0cca036a0acc4c109ba008400c85ab0b3e) (ReplayFast.packedGroup 6 0x9ae64f826b19412496193831e8e9b1d342af4815953a20521d6ca0d0759056650681588c87361450686428d671acc54e89248e73361439c42a78d662a744f382a68c5b2a74359862c8ef336143bc456b9b0a15aa199ca9d06651c7e54e86b30e3d1c5654e86b30e29183654e86b30c190ff66c286b3153a279c1fe4631953a18c24c5ca9d0d66262a201ca9d0d66100a1f9ca9d07e50d7654e835c8b031acc2c045e78d662a742f347578d661d5a005c6b3001631c4643454b941a152a2afca0d0abd2bc66c28d8c95df1acc6374a838d6631b2379cd851b1d07360e682e88ddf289c3798a8309d51bb637686ee91b728342b988da95db1acc54e8c750c1a1c5c3168aeb8afe3222057c0af04512ba652f832711712b9e511876504ba0c0c106874e84bb08f412e85b095cb03943738add07452b8e6558c750e152b664a98665127d069e2418953034e285a56bca5f09692b5638b83dc95a7120c49f4acf95260d82566c30f089e0bec1b44acb92a6250a564c951115224fa091c123016702cc1874ac18e761f4e34c87d2957f02bc1154abd9152235255dc765151d28365068a251d32278c74d4a0d9d32145c74d47558d6631bc3aa48f59932151a366c1550a2e23d44394287941a287a137c2d5050e1b32135c26f04d60c3a4b9c17714311ace63181ed18c907d650d8c8b192e25ca0f6c1f5143a1acc0f68a1a826b00ec1ca81349573174c7214ab79446242c35a4ab58e320eea448c64702ba2242245c337124228c4245838a956331d42bf8c7d136d05f6163817d055202f429b829e955f0ac447f4aad858a2872555ca9d176a22741f94aa98dd20c0a553ca1f09320cdc1c04aa58b56092a551c815153b2e3403a8b8e8dbf31fc64986de953715a46b34a998422209a3d3c7a10f4e0c0a54bca2312a21ad254ac6a10d460c0a132c44f04ca2482547c86710251f960c387e4951b0254049880c8e031eec38045598cd6186a2a4c55915a21522545c0e50b610e966b783a51ae12a261ee8ca9197d2a1e057830e950301dc1874a7d94fa1a5a1eec9e707b90eee4f383ba8cab279c32a476993ce1da21dcc9e707711c7e4f3871e94fb2b14346453b943a07cc152853a8527287429b829294f7054c21b4a7585461f9247ecd6911f920fe028883e94db22b4159485d995a151c333885c94bf1bf446c830e93ff21ac42b493393c2177c4114293943a24cc52f82928d1f31343478c4e8dbf15fc65446d791b227fa195c20b065619fa10dc835043620aa198c4fd06610e6651286d715b61b7a064cd6f1ae203241cc4a6b935a270a4ebc9d70d721532534c7250e5a28ca532ca4d06891fe643588670ff1298e002831e93ff1bf44ff4a6180e2068206fc08d01bd296e2ff890294b3286c1638247014a0902021ca2500861244053843494af12344aa85d9099529562a289c28503023414040438086289238ec09d0e390d66528835786b20d5c529c10f011a034a528ca1f089e153a3edca2502a61f6a526c255049e28c2525c329089d291604e8108945f1edc5174a43943609440a582449483287c1c58a4d03bd22467168890947f287c24f8051070128f650a82a51477285408781a094730fd40454a219442186a51bc63f0c3528d62fe8156940b28145124a2f8bf2248a515c0cd01960da2514c4a70896250a510c1550c7e2864512849f0855281624f817e9403094c04681e28907120c5118953142d27f651388a9112d279e66682b719950de61bc8c3b1885129e2538a1e90831e6c42049bd8d262b6c2d849ab8432096418149a383ce103c4c0499f94f60882281ca170e4e20720bfca250a22140a019c17f006517de50a83ed007a193a2f9c5f30bee0c0a0e6c1cd039228c20a8c8a90a8a269a09cc013001e28943dd851102a204e24cec30f0b56024405bc0710e8e082405b4059928a2afc49e4029805201640dd49899b6e390c4c3cdcd07d6174a3f2c1e50fc9260e0ae89798cc237224b7c37706f925b6049822292ab123418f8775105924b672786469247221c42a48fb993e09ac65048cb8f6a1edc2a1453b943a14ec530829a912f26b43c548258e7610e23b3c95310491d7e3b3875f193e328464b8c8b15123222445c7b7127d20ee15281f3053d0bbe2d882ef0d791e2e513868515921a323c4c5e912450a5614a86ca8b3316643c54427884e1e2a1ffc4270f110f761ee83fe87ab0f5462d437986f231723c5c9870f15149e4c38e32880f149c6e28dde880b101441d84071aad164e2028d528ad310146a845278ad22622211cde30845129e2538a188a2f279c28b8a1a856f0adc50a40c58a9a287406282cb0a4d017602e859280af066c02b475183361d423f3ca2703ea267213fc19b04fd1f8e288899e8f530b2c4aa479d93b2286c4ea86f112f100ce05d80328eef060c4b7476b8d4617143ce463d82de1f8a19ec33d0f51128651285110c790dd6006837486830d04250404d833a01321d8c4110761185e7258e4d0c2e08da228c40f08a11cbe4b68a188db31f9c50e442d944a03bc08f842c879702541e54305878a0c12362c8fb189d19263208648817f1a7405f46818d561aa4334c7b70f6a0c0a30ec9d50d19184e0858a610209172e1658a208b4b27643444501881e0bf2260c9ad144d1286206889687d7378421143e78a2e1a321ebc5dd0995)))) (q (q (q (ReplayFast.packedGroup 6 0x3164541448b8916287a44bc47712b513b62768a268be717cc50e40d9856e0362157c2af143921fe5818a2682fb07f40be4825943e0fec0288384902b064402b480f912e289a3a8c1910ea11a6e453869a805f02ec01747a795ca288a137c07504dd1dde2418a288eab1ddc50c463f8d5a229c31f87d88277039409d43cf81ca0f3a38bc82515c5048e03c8122840b08144d544ed89fe1164276408b894e28944bf808b0eaa1c5a022c0370222072c022806c8ed705743a18dc88eab1e8c50985ff0bfa28443d347179682022a36fc9cb10590cc644083311461192e0888a088c8707e404382228bd7021c383454981ca2d9211cca250a9208e41d745e59b9a36ac6db430d861a0be2247c479020d0f7615b82a90d95022e0458b111449022e512808b144e27542f58a228777285c0b787ac8133177c40740838132020a1bdc17114e90dce0b9816f05f90dbe4c583ba8117287c50a8a1912fe28940458a230bfa01d450b803d094e192c3dc8a2d16b216341c782b11476113c3d886de8117288c50b8a1f12fe285401e836f0f720dcc3db87b51baa0e5c50c8a4f1ab6309c4c683790eaa2bbc1bd8a8319061d7c6a28e39144a198472d85a301162da463a8e87056231f471288f5091e356c50f83971a8a309c4c683790eaa2bbc1bd8a8319061d7c4bf8a17007a0dbc0458c7518fa23d43b4876d0ee6286471282b1144a168c3db87b51baa30ec43a8e390cc2396c5d2881516921c245a28cc50caa15a46b38d7d0de61de41ee897f06de1ed43db8601144a1784443885b10d627f40ab85c70c9d0f765da889d15da0f7443f8af11b4a1e04013878d16ee390c2e983eb1b9a36e46cf8d95012617da247ca1b191607ac64985e5110e205442d8b4910d6258c524838f16c6365424745e586f62a0c63a8c7d1916324c50d8c27131a0de45778c8311ea389450b82b1072e1d543af8d45176a0b341ae8469169202746d586431b2a0fb42f2876a8dbf04dc0d2464b927a09fe13f8156891f36ac321436f894e192a045ca250b4625fc6ea8a17143e0dbc01e83971432123c2528a4f1ab6309c4c683790eaa2bbc1bd8a8319061d7c61d88751a8a38e43308e5b0f721ed43db8373174a20545a48c7f11ea1da43b6877316f6286c645808b0dbe331432a85691ace35f4379877916fa2ed444e82cd0e2a11a438b80a11b560f74279877f10fe28b457889fd1b4a0fb46db8d951b9a367c5bc4b7d92fe289439c8887145a216c43589fc96f702fc516869b0cd12de61f58db3084e37243c6815d16162dde2d18b691ca62c567438b1496eb126c57b4b738d321c825b8c24100d609225b7cca915a9209641286de87430e842d54b6d9b5636ca5b5c0a109952da62a28a6a96cf0c7c00285aa8c5b18b41ee4b65944625443b285b093fb129c49e8b590f720d8a4bfca17143a28640b889fd12fe28525b1c5e509fe26724feca19142e286c50a8a230b3a27f25b0c88710c11e9e3d3875906052d7e2c0870896bb21ac1f685b68baf06dc2eb4b5b90ce1e8c42f44e7910e139c42d4b59890628a45abc8a114452d563da827e96a70dec5414b519af62bc25a7c5fd0cd12d366a68b46904b1c64654476b889e29221b7c03d07ea12041b745f38be620922edc5db0ed51c663338c8a84c31c641dd425b835e03942d8408b84b609840454b37859a040a325c94510ae120c59b42af8e76192a0e4c1c9055d2c2e2938e428e3318a438c469b8d362c2a5a5cd45143e356c1cb8afe92ff287405e897e9693309c50b8b2b943230ec43a8b2a968f358c5984b4595c615fc6544b4389c2130c1114b4190ce1e8c42b4b3f806e06ba59ec88112010f6e50d82c107b52cee66186549673392c52f8e4c966f21ac1b74b3582ae17b44a14b3398ae2a0a1b7c36f06c52b764a08add1279230e1c788c29647289c45488968b8b17145914b319af22bc2597c08d089d0dbe1b783608ba317442df4b2d94160d8a1d0c3a114992cae20e8580965307dc0fc82fc964f0fec42f408b9242022a592c4ff1b290dce1fd837310b621ac524408b81162922591c69d11792c8650e80bd12fd299e4b1830e844b089453382268ceb160463f46298b021c2a2afc6290cea157a58fcd4f1ac52c766bc8af11b3d23e647c8af0952f1d9454b42a3942e0a8c0b881ac862f09ac0028316963704dc2274ae398fe32244fa8c9315c52c666d9815e962f26b44d346c7997e0f72041c0830d8d0d9e01d839506cd2c5631988da91ab228446a4b1390fe2bc2524c36b14920da2588c8a114452c3e3b289ad10912c367258ae91c9922462e98d9f1c8636cc7298dc91122236a157c2af0d812c2e31f82b29613286424c8a1e8097012c05d833c86630b0c083402f806a00ba15ac2b507ea0cc2583caff0e81218643387a310c12c1618187398bba1daa38fc71f072e1ce2581c509160313e42784aff8e361ce23acc75913dd2bf634d869d0605175e0cf848d0bae15ba1fec3fd0cc2108257dc09d061d1f9e0f981e50fce286a57cc6250cd12bde0508822929720d44a54af5943a199436547cb91421f2a579c1ed03fa1b2a43fcd5b143e35141cb887e925b1e342e9892c91f3356c50f8d4f1ac623e244ac89500112ade127824a953b36cc1f58dc90ba60574496ce431c5a394c71f892d11b528365118763156d279e37885110d19) (ReplayFast.packedGroup 6 0xc841a980db0b7a021c3274485910e17ec33b885b10d621a443188550472034455084190de21f1415a840b144a288c20a8a1b090a221c2fd86771a8a08e40688aa108321bc465a8a1b0afe2a8c32083790016322c3b0854b10b621ac42a87c5072e19846d58a23081628942d18e251c7210546ea810d1d0e0f1419180870cca11344a987b50f6e19a456d8d5b0c4a31d43b983e10b6232046ca860f192e15ac656877f1676009c2b4878d1ace35f44bf8db71b9a0fac2e98e431ca6236c3238e4f1c7e38b40ae8dc91b66367c4078d4d0d8e2ac42728c25056200f42ea861f0b6512162de8321006a254c332844d0f6a24c456d83650cb20e541c983910b562d74284850f0972126c5188345000e20ec1d74239866e199444382390bf621541aa847d855e1ab435786688473286c0f5888700a217ec086885510b619dc43588b9171a08e4011802101da294211cc9fb072a00e41b2847d090a288c0018a1b03d60f142eb87cf172e0f5c2b780a1173208e2242ca25140a14440a984ad016a12145c249fb821a286c0f588b9110e17ec1cf82b510fe216c431885500a212642d5897514462e1c512850f0936175c4fd8a2310d2218c1e2856f10461fbc0f081df1242001c4988937107627e25cdc1e103bd20ee41d855c971b0f0c1df84ea970f13c41b685ad0786033c0318b85860a0ed418383b69173221c2fd867710b621ac42a8a1b03d60f1424c8b8500060e5401c8365144611f45cd8a25094228145cc81e1014220ac41a88b8970b286c0f58499170e221c2fd885b10aa01441e28b85004600845c64b858bf614dc3da87b715b624dc49585d710c6286c0f585ab14462d7425b849b068a167c35e85b105de241c3e787ef07ae15ec44481e1056204dc5c24b87944a12845c38974917322e45cb4b9b9446000c50d81eb078a175c3e78b9707ae15bc0508b990472288a5ccca1b0a22054c1204b9794461fbc246862b0d252e1630f8a5096bb286c2d785ad013a0c3a4baca1b0a2225d256dc727152a1b2a522c9b714451f160f681eb0f8a1b62503c0ed01fe16ea4dbc72d0e4a15744a988a10cd2251c4fc8967136a29a223bcc7d136e1b1a1cfc47b073d0ad623b82b493f717744438239120e24243e7888992a619a44988625041629a441dc73f00111396324888912b508e64a9866912621edc2c1823889c718942d8433d83a20ba2086c10d01a228542058a25144627dc50d805109ca106427180ab0bd60cf42de46f1830e2e12247c1b9091d0d5629b80bd1075043637880750bfe17f40868b911445043619b8a1506aa01441e2849914360b343d489fb089e209451189ad140e275452a84d501422e3c0864a078f36128450289f90202078452f86d708f200e410d883516ba24021c6c0ed01fe0e323d4c10f14891bc650a86f114461ac44d687008de30d543d48051143607ac50387eb021e027414085110de2041441b8a2507f620b43bd8a230f322da2503c499066e2e3c1aa87a913f62e5450d81eb066e288c5038511097a289453586a515b60fec4ed4adb80a212641438381089e02d44f980aa940f126419b87a9143607ac2d7844f104a281c51189db14d5281e5128153048203e430249fb943607ac1e282510b5e1e7428884bd144a281c5118adb135a27ec1a289530b612e560288479061e041c01c845510d624025c9c0ed01fe0e0a5c8c6b10f362d125c7c0ed01fe29025c6c0ed14a12e2e50285eb145f02d417e4923942a02ac17e807f00be263c23c83e28ff7286c0a98249171614121aaca2306aa286c2fd8a2311520f144a989ad0b6218943fd8a23135a17ec4918a2f0f6a29523fdca0503c21da44918a2f110e0e9c33485450ff617743f8882a971701242d54355915226b41aa4b8983060bf241dc187059620ea5c3c1010b552ace3658ab30d292d5e6548654842b120c5ab8944840f081c10a8512960315a45804b858b8220ea555ca15174a2aaa5c1cd7d0de52e0655a866713952dfe4e587150cce2ad20d6c1c703592df650b82b114052d1e2f0882882f300f40bc87ac901f287c6ad8397168d1006513879b101d0f9620083e496f71e8c4a04b618bf62d82086c47902191c6656a87190c592c266e484228ea3164c6b34707806e06a21a6c8670ea10806100870686970d341a5864e95cb13f457249f7935a27da541cb0915052de62ff85fd0a9a1f5c5bbc75d13dd2d2603a8a3a8c43188430d441b8c1e26b427543f187e2106a5a2c9ad02f52c464fa86c68be3171c06a45c98b9217642f84b0386ba1072580cd6715e335f44bf4aef969a367a576c4ff0126089a572c4f911012a0e50f808b093e286253ac507160128a645686ad0c4218e42ac49d78846109a3a8ca6b13ae1e7c3bd875093071d0c4c149f7914627da508c04700d9282663a8c7d0e122d124fecdb91b99261e6dc8986939731d43068ab515d60dba4d5c2010911266e04e8468874f221c2fd885a874320d44154265949a0e9c1d0426384ca098c490448994360b3424447799c961b5c726470193b22012101c3b108c60bf20acc52702b1004e10180130e01015e0c880568ed306440cd899a880b1da420243b9877210123b6c7690ed9152e1dc876c8803152c20043f18a960fc2379c6f30ef1262e3798da492ff1bcc6d143d587aa2bba1bcc37915dd1956662865492b7)) (q (ReplayFast.packedGroup 6 0x18f2018c16108d600c20e9c1d30659060e27288cd166501ee27c8b870a25010e2fe854d0cd21ba2018c161144608e40868031142a012c0b08aa10a6e014424c823f171e010c1fd882507020d3c1a980b50cca036c32780870126023417e8305089e060c0fb8309028a0872021ca230932058429b823f008618fc028885b10aa21ac19e8b9b126619a2018ca15143607ac2f582cd00962a840288499171e00c403d8a1b059a285402580750bfa1ea41a880b505fa0c943348b7880f701ec1fd88250702119c05a85c680f712645c78a1b059a07ac50a804b0a562a84298805110b619dc435841b016a1f4417e807b02621144233856107ee03e4120824b0a12093c2d580390f11171e3e8813105f9119e1b8899b089d114616687a91729106e24c8b8f14360b340f58a150a5614c40288aa703be0fdc1a98393072a293420d80f90b5a13ec284844f12420234156864e8837286c1668a150f520d4650d82cd03d614ac29880510932077c528834f148a14242d7433d86a6199406d87b50f6e19a432786010bbe171a07ec263067a2482069c5070292110421b4043944a08fc50a8161154214dc028849906a2010c1fd882507020d3c0694043944a2854550853700a2126442d886b0836216c4358a1514ba289402880fd008602d43aa80aa8087289450a852b154214dc29880510932077c1a9866501b6193c046844f008616d40a485070862248405882e888370a1c069838086a3058411f835109322e3c50a804b1542288c028810d040e15842a7882508aa07842bc883510621fc44a987b50f6e106c300845081a70d4c06944518cba0c0a1a8c499171e289450a8aa10a6e014442a885707f62094435838106a6081c069c0b50cca297405580db01a6060c0fb8145165d08fe51185fd047e18fc33488b8847f058411f885300ea285402585371542288c028810d09322e3c10385610a9e07842bc8835106220cc4178451064a197c356841b16ba25741a844518bfa19a214ac2951429106e05a8a1514460f14192865f0c4a2d7417e849b03f2021c03f851301d6183c1f18693056e0ac4195435192b2277c5198a690e6a1a5214ace4b1c9a185c36b82ad1691036650a84791202170c01c8679061e023406c423f82c217f42ff8075142a012c5118051078a12645c782070ac2153c4128b270f0e078405a85790f2e20d441887ef12a617b45548a23064a197c31282fd0d2607e4043807f065603ac06c4207944a28542958aa10a620d3c1a98a451202141c23c814908821f22004c9070e4a1c0c38287d911d2238c4168009085d00c650d82cd03d628945028b9912ea144405a809d040e04b40558a2500a212642508b8b02a6062c01888930389087618e831882c305840688419081628541aa804b015616f419181f90bd6286c51283c5043a218c511863f082a199423389530cd2251c5bc896b08fa036c4db8ac7052908765128a23143618fc0e8c66916f2215a0b0c337142a375411c8355196a22745d2810d06da38945da835d0c820de400580511d0e12646d5866108360e5c15a839f184a13943598c8318fe1d7c64c85471676101441d886710d635142b48771043a199423881831ab62e3c6b38d7d0de61dfc01383510156000405a82ff14822a9c6ca835307220e541fd816101fa25fc13588551b6e1edc6e68adb07d631d450485d30d8e35344078d9f1b6637240ae8e2d1c8a1e4c1d684210e822d2c55a870b1916322411f80db0a121cbc327878903a2023452843518932043450a841b06aa20ec10e847103061994435804b06da126c22880b516ba0bf441281f9010e17ac1a9835101a9114650a8499021a106c1aa883b0cca21ac02582b506da01445208aa706a60e4c1fd8161120221545228ae50dde14242758a1b03da177c06d85f086b71b843718ac714350d4606d8a1a843b285424c8351104a0d6c43582b506da126c0288b8f0ac2153c1fb81e1016a20b43f9830506120c7418c85070de22e3415680ab0c9e07dc228821d09d521164228e4a9077106c50a8051093228bc41d835108e2060c22a8b96945f2854025841b021a014424c8b9d06a211c40c1885708aa1bbc1c08323145d2e7624c882510b52e5e05580b5070120ee24c882510b5106e086836d0932288c50a805100ea17fc2fe804b1076106c435884f170e285402582b50936014424c85ed172e0f140f08b5d064a2aa25cbca41154e0584522441b8bfa17fc5118953078a217c1fd882507020d440f080b508e220542f681830a9a0bf431281f9083616c25c6c35113f605842b04b878a12141c50d88b914492e163f785b096bb078405a882305fa028459ec1f900fd291650a835307262cf24fdca1506b611cc59e48b98c7e2de241dca150096126408686ee8de3143428385e88ddf285415a8a2312a60db41e28665126e19a419286250b62183c20d86ef03da07e450d8a3705fa289405a850d0a0e2904490834f06a6044c48042398472285218dc319060a0c1c18d461f8c0217ca2aec0ed01fe077a05bc08d016d12b6156833c890b288c43487ef0aba27e223ec665144618fc36c843f0d5e291211cc5fb110e08e424288550cca0b2c23e448584720b3450d4239866e126411c888701a22a8420c86f1081628942fd885b10d6121439d85e113c21b64028882309aa1abc3008b9b0cc6) (ReplayFast.packedGroup 6 0x12ec4c745398936141c41480a100850e761ce85390646012c2de45398cca00c42fd888710b61fe442a839d081628942eb88630a71153e1c982648a73288c4a985608a5f1cec297439d954600c42fd888710b61fe461284e510aa0e5c511854f0aa2286c645853902d6066c39c83d716d22ac43f687ef0b2e3a1c166839c8a7300c42fd888710b61fe451188550a9e175c332895310c615821cece251baa19846d580ff1a8a2a8c320837900161394641875f03ea1db432a85690ee215ac3bf80271446168c2fd8539110e22846ad89f91ace0e746be8e3912fe1e346db8dcd07d6174c7218e5311b6191c7278e3f1c5a05746e48db31b3e203c6a686c706aa32d22b0c887144622843348625075e242c483890906561f3c444855993ba29a22a8c63f0bc215bc3f886690d5e22f22a7c49901fe00c42fd888710b621ac4b18539144a1544332855906aa153a2acc8870bf6215433286690d5a0d541574551943605fc2888153062216ac122454f8336066435785f288a3373454e43a39446289c4d6831914360b34028886704d228940a987650932153c0f0831306221f542a68545060611543f1832308d21f2406980a1013a07142df86d701620e8c23c89a308a1049e09383de8a9f0c6450d8a25144e1f6c37f89e70d121aec3cd4315862a126c416439d9732239c4758af6873705d4138c7b10389099e64f8ca104e209ac133839b073914e60f987c48a5f1abc36c450189960fec4128aa7089e0784413849b0b5d13c6393862f0cfd1376511862b121a0eba243cb670689098e032826288cf07842dd44518156041a20dc735085d1006166867a877f22945bb426d856e09b21dbc737085d0db61b68b7516790ed64f0894a828b05141d0c311061d0e3651187cf0d6e28342a8433d924217a41b54031866e00c205bc5ab016e0c3a196ca2312be1894458852e8633289c35885a4806300c450a42d783aa0c3a080c10105ad05061668486806300c40a0826914450c1602481de847301241c24141828200c45138a2502a60b340258239082a034418c89611446027c4d681e913ce090211cc04b02820b340188a27144a126451189ad060a08e448f879d040d08e624c83c5006205041968239144e012c51189ad060a0c6c11fca27144626b41668051144a054c03a85ff0bfa1ea4200879b13f21a1434689e70a8a1e74439823f0efa247c36b80a107410cb644380310bf60c6c511431d8e1636cc55a8b4b1b410c6e51389db0f550c6606885008617288c4a988a90b610c264888a6885830b0455b4307888610f45184305944e07b40f48689016a1bfa16bc0ed096909b64cf89d284d314e45134239820203b40c5423792d628ca103c2d7144d074e5188a4d055a089a0c5ca2502a610c20a0c031144e286c4ec86b10d1226b451141298d4a29aa086c0ab091d02fe2fe80be81ff221c2fd867681e3221c2fd8ab310aa1a8433440d383162e22067c15506f901961368269061d0186433832c8087220451882c3021100c619b849904720144069838d142a00c41df80cf060a0c1c1db810d14460c2418e80f1076a019403184c909ba08fc0308665093201441c68a1506aa0f14553856103c20d3c1a982070c9e18fc450804301b503c624c8051071a033c07f8a15056a014424c83b503f20194031824b08d2042c16982c3022a11e419889210bd203c207fc319154d03c621d81d281a7034c51280f104720fec01883bf019e288c0288499171e0c6c182834f06e20c1c20d83b70c7e0ed4191866911722152069c499047200c41df80f1154214ac06984dd099237545da835d0c820de40058a15113a2e94199818319061d7c1aa8cb500960e5c3308dab1b2a033c7128a2300a20434743866508a603fc433886b0f2e077c6a28365184a03b42a585c30d660c146ad87730a0631fc50483070ad632642a386c7076e1dfc59d8d4d0b260ed4013880f11fa018c6cf898b130e0d4207fca2312a611b41fb83f9019e01441e28499164e11543da87b7126e2e3c03a854d064a189417e86bd00c608fc300863f0ab205541be81bf10e60b0c094823681a70fe450a80cf01fe0d3c1a98371060a0c1c1db83b500ca291448080d308f103c601883bf019e014424c80f1063603c450a82b5047237541fc83fb176a0d743208379001622745d283330306320c3af8355196a012c1cb86611b5600c41df8d95019e3894028810d1d0e12642058665073e30943598c7f1932151c59d8405067a35142b487710ad61dfc013814110d6077c07683051ab60c1c6b383b71afa0ed44bf81f900c636dc1258dcd07d6174c1a8806513f60d920a0c3fb0062217c24c8a230816254c33283bf019e014408683c50f6a24dc42d8b8f0a9e153418283250c4a0c2c17e85b10d7a05040fc80610c1e26fc278849b12ca20d4418832b056e274c4c7813a86372e3c18d854e86a335147128a230b8600e4281826b18ea28243638d4d101e367c6d98dc902ba38b47228793075a10843a08b4b156a1c2c64482cd0a22054c2d5824c867b219c196c7a310bd03c650a82b507f20fec01883bf019e288c08680ff069e0d4c1828307076e0ed419181f900ca018c522890108f203c413484fb0496289431f866911722152125c40b14e9049e0938441066108fe50d87a50ae204442d5421d94360b345cc416183ee))) (q (q (ReplayFast.packedGroup 6 0x11a404e82630a6214ac42a88250726113c13285af0a12083a131ca1b059a07ac24c82b510aa2094125c393072a0e3c22785ab0b5e1424287820f9242220425641d187f621520c6ca1b059a014403284cb021e02741fd8104828b288c3f687ef12a616c2086c07514360b340f58051006211a42b883fb0f0e0fdc1fc811310be219c19e8b8701b309541234065943607ac24c850080c7018c06c8145109a288c02d818d00a20fec55381e110fa22144f0863f06aa0194413883303a2228449886af0db62bd44838a6880cb0514511805b0c7e177c3344063873a0d5424c8051009603641fd882507260e3c511805b031a2a9c18980650a62018c31f81450d5e19a2031c6d900c607ec086414594460e7402d80d9031a12644128395071e09ac02883fb154e07846ad887d110a27dc74389e10b462ed41ae864106f2002c1aa8cb5113a19846d583971c4a00c40a28e391baa215c43387f91a8a2e9461286b309ca31fc6418c990a8e1d7c59d876d0ad21dcc6b38d7d0de61dfc013878d041e351465a82d5059a1b646448ae30d321b1c63a8d4d0e16203c55a898b169636dc6d08450841f11a405088270fda228423e873509090516511839d00b603640c6805107f62a9c0f08499104a21f444289e106aa01942148857028a028441387ed08da156c23e41459c4a288c1ce80d907f6016c0c68051154e126441280651baa19846d5885710ce35145da835d0c820de401887f9184a1394641889d174a1acc63f8c990a8e0d540a286550ad232d43638d4d11fa203c4c58db71b9a0fac2e98d5b072e002c3af876d0ee61bcc3bf80270a5614c4093804b06262ca4212841f08160e3c4fb8e8708d20b0c49084f90a42144c1de8d950cca114c1a88b2c831b214c45c40d981b2288c02d863f10aa216c0c686af0cd10636511863f0c2219a20a2cc7f141227d434c82cd031a141206cca2300b618fc2fe86691171016e24c8a250816051402d8a251c760e740288dab072e288c018849901b20fec4128aa707260e3c18980650a6214ac09386650a62012c59483fb176a0d743208355196a22743308e251446036c03186b10d5e1ab434c8ac71d0e10fc3968725174a249c199818315da36546ea8d5b06ba19041bc8c75190231f464c854700161d7c59d84050ee615ac3bf80270f1a2d0422986691a8a2cb42b4803d1ace30946be86b312fe28246db86c71b9a35341f5880f1121051650d81eb02fe0b34288815309120c4418980d30ff5043616a851f0219049e1c7839504c5018e06d8b290d9610e439382d508d21d5417e80ab010e018c1f18ae512450196025831316520e441c9835500a21264332812706aa1264205866501b6012c1898b29072a0e441c980510d62019405c80ab01a605141ab8470824f10e409382d50eaa02ac4548064824f012c594835508722d1416a80650eaa02aa06cc05b10aa24dc1aa8a2300b6216c42a866512a6036409387f10f6a1edc33486010cb9049e1aa805b0932288c512840b12a6199442d80d910aa15e415081e110c6288c3db86690c02177c2a986cb087220a43fe88010e7a126c4e689f9061210d206cca230c4a1ab421c87d90d9e1b4441487ed1709016e51185ff0bfa17b433280d90a5614c41ce8bb506ba19041bc800b113a2e94199818319061d7c1aa8cb5041e049c4338d450a960e5c01887f9184a1acc63f8c990a8e2cec2b4877110d6258c42885fd144617fc5c88e87144a37542058e3b00a219846d58e2504960364107812710ce00c44358963109e289403a8a230d5a1f640aa86250a5614c4205839d0062114c02d858d0af20e4c1c881e10a722882125c54d0eba2aa46ad81e11ace28142aa8d7d19122b8c1c8838f04ce1bcc363877f1a9a009c407898b1b6e37341f585d31c861e4c1258e5311b6191c72784531c7e193471685c302ba140c6e48c750639092e586819f052903662fe8a230bfe17b424c8a25081619945118953056a083c0938867006221ac4b187f9109e21442fe85ff1722012c028824b00ea289451186250d5a0db41d787d90af205540f08431088a111c06c424b8a9a00043ae8b291552092c0f08555154e0e4c1c8838f07f228c444082ad058603f45a4830e841f2894205804b0932286c0f5817f059a054c2448311062625d43e885ab041e084c01c89c8824f0e742fe85ff00ea2894205804b00a2288c24c8b9105a60fec4298825154e0e4c1c881e106262ca403285310a560cc403d8b870bda17f42ff8075060e289419286ad05fa1f6403181550216049c3e443078a9a1d7455442d390be19941698937073a288c21985310a5612ec51286250d5a1f640aa8639091a000c02d42d38bfa19a2032c2b504960cc428682d307dd016e295853100a2288c018849908a611b403089530b1a0df41d78391071e0b0c490830709f20194283805a8977288c51285fd0bfe01d420580510af207841508555060618041c983910c4a14e449b8a2088670e745118a250816012c24c89530cca0e7c21984bb126e0db225dc5fd0cd110ce512840b0cca0ad42fe85ff00ea01442bc81e105420c0c3008555154e18941c9839107f214e449b8a2086db20c441a85fd144617fc5c88075144a0c9431286ad075e1f6419581550c720adc393848d1692000c36b8431086607841888313061e2ca417e808706da) (ReplayFast.packedGroup 6 0x24ec21c4033944614dc50e8a15143e04a40198017025e0bf4192854d0bfa17fc35280c70eba19a43b4881f10bd04be29b8a1d142a17f403a85ff0d4a137c2708a23018e11bc03f4129866e287a063c9af0f36269a057c9af1385010650c81750932099a00bc4c309c214dc29585311542005c1e280b5018e0bfc17d8a23135a010451188a9002e288c29b8a1d02521a9405a84cd15422d1450d87db14310106020880b012a089450e8a19015e00f450a40af815e1ac450d83410a9e287a057ca19015e0d3c1a040af943205d423d8a1d142a22341588071015e03543d8830f00ea1b04114812e868327b42dd422985aa1b62020ca2308f6287443588670f2e28541a982b10082023405785b3143d02be057813708b608a412885b513ee286a020ca150562263c112888d00822a0200bcaa109be14dc50e84c306821384511801714290d0626f8a250682287a00bc9f71436005c00a834d0252287c23d833b061a0d9c1b7c2b10b5602dc09b859e86db257409241e983d2289a1acca19093201442004357856e1c9c2fb8a1686a3287c253837707020cf6549838286632b8449f432d94461edc33485ed09c50246048874707a10cae334829885532874154859a863b25ec1e441838c82286461d8c4303050c6e63e81f51932217218ac1fb15950c260ea8a18860f2a5c51142f9954619046218b3318fe179c38b82468393072450b42d78c66236a169c953127d096e0508828806f285c0e5803704b5048631381208587183438c42c199160dba15ac09f166d0ab65da889d0c610a864438b46852b31346278a19111e0b5a081c0a10c0e040a04bc097015206fa143c6b10d2d099e0e580490961099650e82a503ca1a0a131ca1501260ac42fb424b974a28545da889d139506c671783ac815f04dc05781b0824b21a40924247954619046218b33083a16045048c750c1a18b45758ad4847f07842154009866e0022071c5fb01c5083e19b8008814f2894028849902a615b432582cd094214443c1810f08d2029c18741e98a22144a069c3110869029e04f80d3014d06ce51389ad0f361a12083c107031611e2041c08305f9062e0c58286814f02c405381c481072ca40558082831b0e140c5c0ef070105a61888436824707841c040cf85aa033a086ca1503a211a207ec06b0735038e39d8b7281b317ec560406591462892031ca270d0a1a340f6879c8063013c17e4009942a012c5118009144e26b41348319144a286c0a982cd00621054207840d0d1a279c0f480e305f900c65118009144e26b418c8a1b04d228940a98a1500ca012c018849900c603f45118a27135a0c6450d8269003a0e5441280d9072a209400e8a23144e26b418c8a1b04d21d9411f867681b3258c435885b0bfe08fc2fe875d01b103f607e8a271446257c1968a5b074503f607e824f04a6095412885ab089e1e0c188858d0a2a062c091889681fb288c51389ad0632286c166879d040d038e237824081b31e6c03dc5450d0901960048a230bf6221c18d4063944e07b40f4868906261bfa02dca2312a6228426e40438ad61dfa004ca15028a0e74031800914360fec02882cd08d20a1c04e810c801300241ce806314360b3402580510062010c5508417083216f415a80ab013e19dc42d857108d203644358113022a0fe419e40438012018c50d839d00b600c4032852b0cee216c4358043106e0a04086807a808714ac2988a1b059a07ac028818d014211a406c83f7067a05a412782c100861e940a680ab09920c52032c065073a018c50d82cd03d60144511803109320ad407e80a1173211a406c83f707f2038c1568113049e0ba416087a509f606cc0aa849b08e224c41cc81e106b22e6a07ec063073a286c15a800900b601440188499031a20dc140867710b6083c3f68a1b106e0a0441782b503d60144511849907ee0fe412383f907ee286c16681eb0726113c13285af09f614240758a31055a03f2123cb9b0b1a208c259847313ba21fc518800711421212107c10d0709051629582b4821b286c16681eb049500262fe80650cd20e740318a1b021a027c004852b154214c416680750f52019442981eb00960144018832505fa01ec1c98391089e083c50d81eb089e0dc40a285ae841f16bc284833080f7114c03d414589920be2086c0090a5614c41ce806510a601d40318a1b059a014401884690ae203641fb8113124217a4030858c80130e74032885300ea018c50d82cd00a200c415a8009014211a42b883f707f2044c06c80e280130e74025805b00c60194429807514360b340f580510062063441b80090b7a027c2f584690ae2133c1fc89c1022616b4123838f04aa225c030858c801317f451185ff0fae214c3328953073e002433440d9943607ac28480d881c724842f4807b80c21632004c4dd091a20bc4198a230c4a0ebc10589070e5a15640044065873a018c50d82cd03d6014424c820f00c6286c1ce82cd03d6288c02d804b00a2126403a85ff0bfa2de43d487d7033a0c943128b6904c614c4550852b021a028404f806505fa051442f8b27104a2a9c08383930722038c089807b1461098e511839d00b62de4312865f0bfa17fc3eb806314360b3403a87a90096014415a810d0142027c03285bd106a20c4419882f12a60e7c1d7890706561cb43928a6909562774004420f83a2)) (q (ReplayFast.packedGroup 6 0x287c1cb8772834b129c1bb84b1070228641c280ef0f6106560ca81a483df04dc2ac407f83de01fa367c8b30fcd1b0618d8b3a89a30064010899c8383070450c4371882a12b4268837082ff286451284a102fe03ec31041618826058235fc76f1ab6359a35ec05109320e0220ecaa308391a6e50c8153138904060a981008d0f310c59940d5902621ac06a42c9812a273a15ec2bd059228c2341c9bd144519ee3348a1f064a0ec417e4677992e32b2331c5ed05a516fe4a885be8cbf26b442346578e6a1c82297c68f0a5d1946435885a888330ec50c8a17184e110231ecad90c7e19a231dc7a311a914fe4a9853e8aaf254c2ab4639935a276c4024307944626b4183462d942e1844236462b8f720cdc56e41c1828e071c0e04627817a28522dfc3a3090616fa310ca1b02a600ac4ba8b9900d6147a239c473144d18763d389f90d6a120c22d4611890611ec4a1460b8e3a286a2fbca1f062628fa2f4c5e9143117c650c8051029d17ae3348854829f28640a785e9893e0df22dfcacf0b7d179e0a98a188b970c4c52045c9829a1f7a2e3c63b0c41073e0e78687142d170e20a844d15a5152650f844f093e08e42794209889e0c440ef4071841201c42e542a38046007c50b81370f620a8a113c2270456183c2a444a58a1e12941f745a5871e16922dfc48307460d8a064ca1f1ab603243b945bd8f46254419845bb8cd61a6a2dac9dd0e7e25ac44a43ad875a0aca28ac515144d16ce253896e8ab70e3c1ca899c888321d4123443b92ae156a0accdab0cc236cc6e68dc907d60574213815887bf0f7c21d8441110104d623d8337026916b616a81ba832706ec0c9837c8b4b0c041b4459b80ea2152236c46d142d15b60108023143e0cdc2278311092229020c7ca231142063a2b1c6ed091a172418f4561916a1d622adc7a30aa9004606180350021070650c81c1149e070a2acc1eb0b3d1556332833080fb17844f0807c8aa3153c1c385470f6e0cc22a7c8b50f6a25122a3c3870b06250a29ccb411ab6351454d452f90f2249414a4521812a154a28ec1fb0cca2864556851c8a2b22a428a451f883205241874519942e05d45be45178126090228ac9af0d0914161af8a268a0311ec01e865889f738e44728e3a81ab203404a80d489e7246c18744e980120e7c50b44e380d21e92239c9d508e62b1434b44e185aa0b2c1d943cd879a208a26fca1d04ca29dc59044d593b222a458b44cf82aa054c32844c9942e198c33c41c5859a01440e240a7942a11e4053830e8977079415288fe896728540558a3a895b145c4f18a24836f0f141b1419f833e06dc246880c880715fc42c8a1a87ab0f546268379131a309c6128a79189d045e50a81170c150f1e5128a1b13ca146218eca15007e0f1a02aca2d00a90b0e161824685f3100c17c401180220c720bdc40302f506f645281bc81cf1c9c073449b8a5e28721cfc337073d085623d8214890b129c4bb447d882607fc4c0440d944e158c27443b3881a28721b8c9a5144d02261d9808882471ee41b8410385aa040a039c3fb0245004e0398a1c801f003c00944738c3a289a238c01d00320a52237c023003e0a52236c03d0f59015602a815688cf00fc06a445b8f66285a229c4231b921982228c8a30c39019624d851100ca269a143c287144d10de50e866515b510ce4bc84228857129c4a1442991c2208a212cadf0d2d107e01489d080f701ec5134419838200ac5434417943e0e24527838a871b254c1c6440f944a10d4537843082db09440e3816c87b705d450b434f943607ac1ed4079869e2892037c07900de0932015c1c100560df2206c43f158610e2198c3311281100606783c994e206ea1d6c15506f908061008a268747254c01e8a16873b01d42d3439b943e127c028833d147d0e664548ad886332a9450d420186322b7c4b04089811208021b8c1e107010d4e51287bb069f0c44502434d8cca212a1a0c665142d099e15284ff03e625b2120c1f309fe263a114c467104d089651285110fc1083e71d85271c8606c20dec75b13dd034e23c83df01a5035e43580d68317287c5c7838f0b19035e50a80390222035a0bdc2f90d8d03a61258ab512d20a52073c2b711a2088a06ec2cd0f5101f644384d4802f005c50b8537143a287c1078a1880bb287c5218033861e113c1888a40802f285400b80330986138403e808d13d5005e00b8337143d005e00b81751431005e2708033142a00f426182b1002e137c0558a6100ba28540178a1e80bb0bf4043807f01ba03ac07380e900b904be383830e825328643d8830f029206fa07ec153059a093204bc0970d7d00ce0198a1e814f023c4b840339432029c24c80330a6e287435284cd09c22a840948a25136604bc4ec86ff143603b40a989d91436126402882cd048203f43ce412f934e24dc45f88c10a9a2152094ca1d0d4a02bc51140a78a6e287435280a7015e288a053c3fb110e014450a80170a6e2a840538997132614dc50e86a5100a288a053c0a7015601f451189af037a04a2053ca1d0d4a029c50d817b135e288a094ca1b059a266a019ca1f0066285419b87f8818f29b433440338066216c50a8887018e00cc511885710b6005c0558325135e14dc50e86a5100a19a441084f2818f00cc32b885b07f6215c29b8a1f143a1a9450c8175093201440c5848f05aa) (ReplayFast.packedGroup 6 0x1ec423c809d0f52041432d859b08aa24ac341864c9173221c2fd87390cd22152458cb4f16f120ee2fd8887127621523c9ca1f142e0022341c3c50d051cbe50d8c890cce1cba3b0c04f1075025e50b830f0f62025a08cc61702321de21d4c89d176a0ab43b041b18ba638ec72187931b92057449681b10c2e10841d48b06914732d45988645174a2dfa43cc8790d1e228a2d0c8ab0b41229e227806d061d22966a7880e874b008c01083a48bb7006400d83a4867b17ec2ed8a2d067a2152352ca270d4a1452451ca63052921b63d1866515ea17f442c458b90da162a053c301014d1ca61d887a0805f05cc01741258e52253c09248978cea30ec318433d943e0fec19e88d684ff28b413f47af8c4e1eba44ac40b073d223e4478c928dc7286c4f085df0dd61b8a138cb7104e1224e6b1888091231bbc6cf476998861da2387c70f0661223e32488cd0ce91cd62a581f5111221d461286490e690e3651188a107190a7e1628627053d02be35280ae911319d439a488196621c7242ec0750c4e1b2a42cc9510bda24fa380c9af0e0121461fd8a0e909f0b9c242484b8ea220023a3c1e10e8d1f166a687c4908f19d45af453591be14d2421cc7d0e5d20ee0a9849f06f91f1638d87c4906f32d43fe48358cea367c5888b1290630e5c5804821914e0aca406c6271969202e0fe8a5880df01bc140479d943616ac3ce40ad89f202b2401cdab0cc236cc6e68dc913ad098650d8c8b0afe09823b6c76d1c5920061cb8af088ef15fc23b47fd8afe2a223fdcc750ee114362868507146105060a08a1a8ff3008400f8019056e1c9c05b8a1489c701dc27147e78cd624fa3f1c7b907f621523f0c49f14311f7e3dc886b10ad01b60e5804900d91c5e6a687168fb7353c32247d79b422bfc4338d448863289425a8a9f08611f363e68a268dcb286c57d83188dc71b9420086e28b13285c0ba847b0b111f5672589171c991f461cb8a1e8f671ecc37947c9984a1a723e2c7230f67356c6b1405780ea1ac450d86bb0d7219a42fd80570f66287a02bca1f14321ae435d86690e1a17fc1af893f090624f42538a150bf601d43588a1b01ba288c16983bf0d62286c5128153142a1aec2ff835f0d7215343348a17056200f4511845b01ca04dc4d6875d00ae1b9c18789e703c2111425a47b3942a192c0888787007224023d6c2d314451e9e15882a5142e0d3450e47a59b2a200a3d0c01105f91e7e5988b6f10f5033e37280cf06b51e264738ad68c8319044ad8c3b08390df61be8a188efb142428789208ee32d7c54486c70edf15fc39b476d82ba19846e441b99432014416581b88ed32ccc466835c8ec318a4466869c8eb702844134759894e12644a147558792285a278c4f1142d1d1e246882683eb1c2c0fa473f883a18a239bcc890c511cd650d8c8b0afe1cbe6498b5686bb0d744ad8c3b16050a26324867505123092360c7570d81064e0c98a18875b229c1d640d381a62892199c54b06651c8e6bf897e8e3b35fc4c546f39afe1bca35fcd7d1315164e2c986be8e37164c6b445698ad21afa38bc5691ad1195665586548d8f32ac36343d587aa3202005c3d500150de61bc8c808e170de4641470986f2002a359c6b30e111a76359870a8c931acc63f464195461922310caa30c810d761ae864881e31ce4078417f82fe286a28fc621143113ce2798a1e8993147c50c42f98992289a161c2f9058511462288a2689a3007c26845579152155a2c5c9bb0b15004619c80108b9329f45134129825228622e3c8a70b8d079e0f385c88ac31e842b040998d3a02620dec79f03791b063af86c10771152e1ae864089cb286c645857f0ced060e0c1898d06f21c5c0c1898d06f2002c2a58c7519021d7c3b6831b1546139238bca1b19161c5c2bf876d195a325c6418aa309c91c6650d8c890cce19da2c0c31303bd152e38c8a170a9622740c1898d06f203645da835d09ca1604641876d11ea31fc5d286b28e33060c4c68379154613942c08c830eda23d45958c7e8a97060c4c68379196e152c2c08aa309c9060e0c18a188e2f322c50d800b0afe1d822c0c00b19061d7a0c1c717184a309c43a8aa30c820de4005818319061d7c3b6831b03ea23d463a8c7f0b0230ec06c8ba505591c5e551864106f2002c65b854b0ebe060c641460d87aa31d40058c810ebd0f6e00483da838705bc0a681c28583183416045b386ee129c50c81bb14e216ca200ca1905aa055420046bd8d7a287a30dc09309fe07dc4f5419381ca28dc30d8a1b02aa0b340c942c197020b021dfc5ff0e2e288c1df8b68856b014415a47178bfe288c3da8b688e0f253433947058e8625e2361c0e5012a1b0c4e9470385aa0b1436c46ff817a0b1c3d446f7817a192a0eeca1903ba1bda1e4ca19093e054c34d82cd00a20f2237bca19059a210a33cc03f007a19e214bca1d017a0a5a32bc6990e46195a378ce4b1c9a246437e852f142e0a2643a8a1884f309e414483ae8ddf2d446ad871a893b1bbc0f58a1a87df0fe424e83ee8ddf07b451184d48ddb2ad418bc4710d1e0c5a34dca1900a2127c34d45d5944a0c4c5024587943a1804157412982ea008c00f801b092604a22a1c2b10ba913264ec85430d2d064650b819102d6257c2c384c88dc301d431384388db71bdc12b8a1a8963129c2498adc86fb0f241be43819ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x250c0a385b281b3025c05f87b50f6e2a543dc80a70d4a285c28187270c5e254c278820b01b22894450853f01ba17ec2fe8853169e0c74536858f11e223b416d82310799037604b86a5014e02fc3dc87b50f6e285c4a984f101b22894450853f12d61c1c393862f04162a5428187210516049421780dd0c0e15ba06ec28b0dea1d141bf831c81b32a54393885d143e014450d82cd02a6127c34d81bb03ba075406c85fb0f5200ca06cca1f093e286c2888153059a10dc5798181030a12245b882fd089e172a05fc0d9014e286c04b80bf0792287a06cca25012e22841698a1715ba0cc425380a714360b341bb85b302aa051c06c88b10d42208206cca1f059a0e8c42b886b0b7e21540e8888708d22e4c04e810481ab02244d840c794361c0c57a828f02fd02fe50d82cd0d4a14440a98add094e285c393895315b213c41988415115622b40ee84a10f061534579824516e202ca053c0c701aa031c0538a2d017d029e04b80c70cca309c4c68b530e16029c43a8c3b174a107433a88f50cd619b40bb86990e023a1c3338e5b1a8a060c6ea889d0cc202fc0ab8a1f1ab620541cb849f0d3601443b98dab03c23224397833d0736324c54d8bb507f621445c1871510be1c4c3bf8b6f196a35345898b7f1ac61c743eb8db702b1035651280dc818f04d405f866101aa2e9431080a710ea30ec6218b330e16025c34c87011d0e396c6a281831baa227408b8d9501b219a46d58a1f1ab629b41cb8051093e0f243b9815519121c642b585e90efe0b2c65a82af018e2cec5da8c2715362dfc0bd8af111f2043206cc1171b2a227433080d5174a188405388751876310c599870b012e1a643808e870cce396c6a281831baa12c450f839700a20f24644871901e20b2c313837d02aa29b46ad87731b5615ac3bf80e300a2036456c88ab0a9a074409440e3984e107433a872f19262a6c5788db7029e17ec5da80e30e2a2dbc589414f80a221540e88887025103c65d28621014e21d461d8c4316661c2c08b8d95012e12c450f83c90e3232240288397113a02fc33086990e023a1c72d8d45030632d415780c716762ed4613856902f615ac6a687c511461e046cf8db901e104d651285bb026a19a405f4135944a025c198894f15ba25ac4b38a1f13c216ec02888b110aa074432b84e1110e0d44234842f03c21d6a094c39b0622123a08bc263014d041623c88a682070d5c42e40d5812e1a640538171055e287c028849f017e03546a28183196a2e9431088751876310c599870b055a19d447a8b3b0ad20f245888d4d0e361ecc3308d950f8a1e0444e8c89072e2ed40638c271146367c6dc80970d321c047438e5b1baa038a078cdd501c5031e39384090d2a17b420080c705a5035613180a7812e285c07880a7012e285c50f80510cca1a6406a82cb0bd2055453680bf0cd2040a078ca25114218f405f40d5942e199439386990d9603c42fe8a130c79029e04b8a17014e228431e80be814f287c04b8a170e4e254c31786650cf2127c50b80d900a21a64393866510ba254c317820b09e2207435280f1059609f405389bf017e040c3da87b70cd22cd418e8a6d1452163c0aa848d095214f40dd80d5109e1a2c3b182f7022e158a081ca17024a02fc4df80510d321c9c332885d12a618bc10584f112822b6417385ed0bfe1f4c32b885503a21cf4217887d09560e6c08186eb139a0cbc48a874681e3285c39389530c5e199410584f1103a1a6420486cb0d2a0c742fe873d0b1e17b429e884f1285029e13e81850302080a04bc6a50096025c5128493081604140ba8a1f00a206c46a28183012e28940828a1f112a14dc65a81750d363224333862110ea30ec6218b330e1619dc59d856902fa20ec34c847b066e124c3328c27155619d45888d4d0e361ecc5da803d039224e400b8e870a5614c4028889d1baa2e945bf8645101e1c740ae812900a20cdc23d803d02ea04d41d880f1014e09bc0a780aa82bb365433080bf00aa367c3c08b4b03c236e46d588030e0a1d040ef8dcd02ba108c21083910a4e083c30b878e8363286c0a98511059a01e42ea87c304e105f66a28183012e28940828a1f112a14dc65a81750d363224333862110ea30ec6218b330e1619dc59d856902521a6400b8e870a5614c41cb847b007a22746ea82af176a2e9444b8b111a9a1c6c3d9817d066e11ec01e8175026a03c442e80a682fb3654330800915e2309c0e4878111462dfc6cf8db91b9a0fac2cc8d5b169636ac3a18e250361029e1f680a713d104366db80e2820b285c50f800881c736546cf8158812f287c19b84990f2605d401e847b00a2025c50d85bb01c60adc39580bf0cd2062c5bc87b110aa215c443886b0c9e019c13f84e10219038e04b8a1b01ba287c3c98097143616ec34c805108f605d419b849901c6217405f866903162de40e884e1091d03c639382b707da0d5c04787e881bb02fc13f4097943e01440578a270f2611ec01e817509320b344df8009012e19ac49d883b04fe2de435183c10142043204bc097056e2b0c395899114060eb407288b911620eca04bc0af144e287c3c9817d012e05f4078409780120b3423d803d02ea0cdc24c80410382041403a80dd012e062a082c2cd00a21b2c0c586a10d46025c23c8669013a074408243b382fa0b34028847b007a0cdc24c83b30316) (q (ReplayFast.packedGroup 6 0x356c3dc832d075e2a6c12d8b831b2a1dfc5788027107a0fac55c879100522ce40598e5309b62c5213bcd5b1a8a38ec6d5871916762a6c5c1877f004e2bc441e83eb15721e440a783e5026a18cc729828b0de220d46d9425b878a127c1f687290fea258c1ba8829105622ec0f08116847f062450b88870132198c05985f910b608de435802c845b17e43cc41e9801e02fa0c2ca2311561d4a084c109011e287405e808f1291048e5128823099e08fa084c08f03e62872081ce2510dd03c6519842f139a0a82070c3870cc5026620a87ac80cf023c50e82cb017a019c15284d280cf023c2ce80670212287429b81890132288c50b862f12a622844a188df075d02660478a1d01c202640c48a230f72287c0478a1d14361bfc084852d0a6e019c028859d142e02f431789531142250c383875912d60454069827d01e2048c5cd811301d6113c3be8102822b21a4399827681c3023c2ce8a1700ce042450e853703120cc44a98a228133023c2ce8a170132254c5114099943e023c50e80e10dfe042403389e10b3a285c02685370312014419886690132177c42984cb104620cc4178a2306621ee44f088a1022a1d6452b8a4b17350386047859d142e03844a98a2281c3023c2ce8a1d0212019c4f08a17009a062429b83310f6a1edc3348afd0132177c42980e114ae132c419882f1446045650b862f1142082c4a187070e621ccc11b4109811e287416580bd09e903c6165856502120fec12d40d3856a285a033ca1f011e287416580bd054a134c0c0818501a6023c50e80bd143e28942ce8a171446254c16582a509a606140c484f50a5a14cc0f98355093e0144078841500cd03c649f888b0f721ed457e8a3b00ce13643dd84bf06462cf4043866907c615d407581550a9214940dd8127015208b2069ca251436029c05f4067811e167450f8a1d017a28941aa82cb09ea0a942698a231ab60e5c033808f143a02f450f8a25137e0b2c15284f50a5a14cc08a805110ce2d6c3b283fb120a15941a5811301a614941c9850c80cf35140c18773020a38943308dab030a060429685331cb637540f98e3b176a152c612835d0e16227465b8ba500ce03c447a8b3b15362e0c3bf80270f1a053c1f281350c66394c55c83eb107a2bc435f8d95162613fc22c81e916210ad6217873109ee19fa033c49f00a20b2c05e8e4b1c9a0f7c223810907c6017c03387a10a16113c2c040b3944a054c28884a10f0602ca08ac0bd07ee04542b2428f8cd21d9a13ec82d104e0fec13e41ff8e8207fa145ce3b1caa38fc3b6408f811e288a13ec0a1107d09c6466868684df04d41f2421f969e1974334420f9b661f4458e40dd86ba233406e4203829e394c1f88633026906f671681bc83ff372420341dd9886256a0eac7491ca107262938e448387174c3c741bd8ba639120d8cdb91b9d06966db8784832336dc6e7417f8e121d7a005c00b0ebd05f63ab875e82f73a143ca415d9d0a15ca0acce850e99053e7438794829b3a1c2b941359d0e1d32094c85505c2215a092c3fb05aa1822090c0950aa5045e2568788821b238429a4107859e1292082c69f0e01040e4058a1a802303c4359400d801a004207fc84b143d03c6320864881c7021c2e640dd86662cca069ca2507be127c069814910e503662418364819f15ac3c040c7944a10442ea40af8f462162047c0cf018e023c16680d9019e0b34063808f02ea219c07f8a1f00a207041ac87a3015d03663d18a1f07920144512863b0b7a06f42d9817702ae28d40a680ff10aa0c8c1fd8469013a142c0d240af8932215c42f807507f60ad41a180ae819f287c063808f00a203643d180dd144a033c13180c6819f127c3ee80cf12e62d042ff885881bb1e8c50d86990b1618ec2de81bd094e259c4b58a3502ae1b8c43e885481b3031c50f849902ea014404780cf04c6031a067c7a312a2286c34c858b0fba26fc3b28b5b0e9e2a3c5a0887d110a205c40c881b0bfe205406785ed02ae0484375894705ca237206ac5fb0e761b62063ca170e4e18bc0478665103a1a943d1819112be036406e843b16f621641cc8ad901aa289425386a30bfa1f7420a851115e6031c20640dd942e287c00440d9942e1c9c317808f0cca20740c88a1b01aa285c50f800881ab1c9c332869910ba1e8c42c886d0bfa19745058095054a220a057c3fb020d025e0288a1b059a289404b80a79436054c4d5409786a6286c51280bf02a6144424f816f03fe09c2047c0a71436025c72d8dd5011e1994335866d142e287c33080af110e17ec39c8a0e815f0f2451285a3015e3a1c5d280d504c6365205fca250f76175417e408f812e02fc50f87b50f6e2a543dc80a71436396c6ea80d9079228942d180af1d0e03742fd808f174a365433080d481bb025c0538a1b017e287c06c83c9144a228401e82cd0f6a1edc54a83dd01ba2c141d38a6d10d6055432785b30a7e184410f845a81bb029c50d8097017e287c06c83c9144a02bc74385a30f6a1edc54a87b91cb637540478d950cc22e9406acd5b1a8a060c50f83970ee615ac50d8dab0efe21d461d8bb50a96310c59983c91c722274156873515362bc46db8dcd07d616643c682d71ca6390c71285d2811f0b3435280d50f52023c08140d5807a0fb42d2808907922894450802f00a20b343d881c301aa0bf42df8963159a) (ReplayFast.packedGroup 6 0xe1c578883d07d6109c58f8b1d1b66057c5858791029e040c1f842db804e0fac16d440795720f021f9ca1918760fca200cb0b0f22053c1f28103826a040c02642c3907a053c1f582c307c90fce43a89ca85b72ae40e1826f879a0f0413742c395720f0409a41b19b6606c41f58ab901c2053c1f88135009a0b6c43742a785860b046a782a6822b28640c0811480cf18840338a1887bf28642a5876882bb39540ae414d9caa0532026ce5500990f7672a8646879b394c0a643c19ca601321d9ce2f1c7d0eb6716874a870f353c38d437f9cb6157a0a7ce5b029d05ee72d817a86f7396c22441a5970606921bbc6f303490dd62b581a486bf2e0c3bf43598de61dfa1abc6f30f010d46377871c86971bbc6d043439662368219ec2b7054a1b2a199c46714290cae1958a1885af1c7c50f402b8056287a084c109144d0a2614482d68407080c50c40998816026206ac0d514390b8646f82e085130374144432f81ba30ec318828914322d7c4668010838b127c0a9897b03890cb67268779118e2122053ca1b058e289450c869b1132029c0c080be8493289c4d489c70d1900ae50c849f072a0124015824912f50cae50d81e5058a054c00283190f3a028415c41f5803207d2184ca1b058e286434d8899093e01440a981810492050417e42f98c16017215ac2b51431037606e8a1885ef1ee452042e79a9a224a170c2f105ca1212167ca1918760b3a16dc66102bd0b6650c8a250ec202fa16bc7fb10ea08b2167c8750e7d023e51389d9084a023a0b6c14702d90ad64bd869a856721d450b42a182be198214ec8ad0fcd0a4e5b681b082db04dc0b6428b996a20341bd42858db61be210bc969042d09f663a8c2519121a7450d8a170dda272a13dcd9f045a2d3213bc881107909c600c801b0a91096e50d8153058a14445b842038292080a124ca1f06260cd40ef4209943e082418740338066287a11fc8cb05b108b663a8c250c8231f450b801107e62a244b48c750ee22a2410bc40310f100ee1ca803b00d9080e18481ba83eb286c16381e5003e00843058a6f0dc907265ab876f0ca906764528d9e83371e7c6cf418f8f36269a084c35f05f1041671781c881c3070c3c885a31c75023e51389d90d1100a60478a1d01c205c401482c5017a135a014ca1b0052289c0828a2281c3042401480e0821300a45138a23135e042420a86850052289c0c786ab0d5219a20c7c18f142e288c4a98109082a023c50e889f144a054c1628029144e26bc31786b7143e127c34281ed0d3e172403189e700562dc408b83110991063e0148a27144626bc084841514361a7c3424109805203845128029144e288c4d78a171152254c084808f143a17243e6878b095a07b435586a914360b140a9824916e219a425187830831061645482d282472ed444e8010822b0b2c2f84109811e28740c48187142e00a45138a231152145434082d281c3289c459847281a705641f2409b9572396c101407d817a0a72033c2710c81013672d86328053023c014859d142d00a60338887045a00a403e8ad1009a06740cd87b5116a1ba41958a0f0fda180c2b7404d80ce00a4443804d03320f5c27387ef0fda063a026c02900fa019c047804d110e28740fe8293045a0c0c3118887045a026c4a98a228137160c2a388df075d01f60338887045a00a403e819d03361ed445a877b0afa026c195407d811e2874033804d110e07f4149822d058a00a406985dd0b060c0c311807d055201d442d8a23137e254c0c786b70a8e1fb4470857a80fb1774070807d12a6288a070c57b01c2254c51140e18b060c0c311854711c20eba069c067005215bc069819909ce1fbc3f6818e81a7023c0268067005215bc4438a1d058a034c154807510b61fbc3f6818e81a7019c047804d110e28740fe8293045a00a42b7807d12a6288a04dc7ed155101f61818623070e160c3838547022a25ac069404d811e167450d802900ce285c026888700fa171411683028103237c214405f830e06241984029811e16747128a23011e28740848dd50a6e396c5428067110e287c5128cb7142e3094317895316b626fc0c2822d1a8a00341cb81830102356c0148773050a0a3406087bb0136286c4ba80bf042e1ef2014c08f143a00a402f8a1b058a135a04dc98d0c821c2c1cb8661144a04142e283030cf630ec1928d95083a02fc13b408190aa17d4070405f805230944c6808f143a042429b80670c821c2c4438b5b1a8a060c50f8397045a288c50b862f12a626fc0c286611c4a375472d8cb7020a171457e83870606198c2f682b318760c943dc832d075e055420e8d5b0ee6017c03385e1011e2874084888716b6288c5428a25143e0a9412d405f9b2a09dc16284d68053023c50e81090a6e019c4438b5b1a8a060c50f8397001a3094320822d144626fc330898d142e254c3178e251baa396c5428a25093e38ec6d58cb7030229cc13d8029011e2874084827b03020624612898d0a6e019c320870b110e2d6c6a28183143e0e5c006822d1446285c3178953137e06143308e251baa396c5428a25093e32dc2f081050b8a2bf418186630bda0acc61d8d5b0f720cb41d78155083a1dcc12d8d9504ee144405f86dd0da6208c438812303c2136421880810dad00a650d81f5173225d40a980bf1676028404d805f064615a411f83e30bda))) (q (q (ReplayFast.packedGroup 6 0x375450a800b04620d0463a8c3b07aa21d4612898d040210740ee831b142e1a3c6278c4d039e12346ca8071004221e4201808f144e07cc51186f108e219846d58a15054a1a4436285d900ee183c4dc89b5044612ac0728b5b099635140c1823480ef21d450b8071004221e42ec834118ea30ec1ea8c25131a080420e81dd06361a3c6278c4d039e12346ca8403011e289c0f98a2312a61bc4712847108de19846d58dd5142a2aec6a2800d089e060c15f85d90682100c1d28005144e07cc4a98dab142a0a9463a80e50ce224d4111825700ee083c644881116ae15a402180271ab617642018dab191220445ab8a9b15e220f41f582a10386057c0a78db307ca2c7409a887b07820c5c55c8cb71c7238ec4f083b511ee0d6a15fc235053e01da118cc8b10222d5c20282ab1142017c6ad80c91a8a2a6c021829f089e2bc40138331128610ac41e87b907d62094118840c8557023c0538a26846b0e945138a2312a638941a08c75144a38ec24f831104522044644807902a610542188ae9075d08a66ea8b570ad2010c013878d029e0f9409a83c115720fac41e8af11536356a107c23506a601e406084c5167901de45089e1066210ac3dc822880e30d040478a2703e621d450b82011446254c3788e2508e219846d58dd5142a0a94612898d189a313c348868f187631d41ea81cf0d8a0a54135852f064e0234195807109762804072860f055612342bc850d143d01c6644867700ee0d0463a83d50cee1f4450a8a2703e636ac6ea82a5131a183c21d841d00e22d6c0ee8a1f1ab61dd46a28811099e38ec5ab8a9b06be009c3c6814f07ca04d41e08ab907d620f457887a508d501c61a0848d0af2287c1fd888700e101de15f80e5126a099c03b841d091a0e340ee8abb143e356c71d88111a8a06842678b57041e203418b42bf83e6288c4a982ab09a613fc21d82bf0af1134e1558a23091a1d8c2bc869310262214489849488d70d04152885b00ea298215fc2df057e1a4a21dc34107f6221c0388a1e86570d040f98a231436096c25d8a01144a039430788a105b9023e50a832b143e0084237844f011d0cae1958294846338e471d88f311de08c2047ca23040228541528875142e0b2c05e843b0cca07ec047829e887721d450b88791152254c2378471030a10ac3dc80331482209451281e113aa08c2047c4d3011d0cae04682a5017a043c1f1405f942a0a944ab87a30876219c198805f11360b2c14f84d30d9e289a15cc9d914350a7e33281fb00f9023e0f681e5011e286a0cbc197057101f6152807c840308041aa8a1484030cac50a82a5053e0a5c1008a22853f286c0f2829e8657285419583fb143e14dc513818710ea285c3478c4f189a073c23780bd059601442c880510012123426f8829032e286a195c46b143e1af429b8a271446285428a8a2710ea285c2388311052a14bc10389d9143614341954515944a2754103450d910e1bfa14fc187053d140e3588804888f1f142238af0856731d41594447888e2dba236c8a115b20cc4241846c89ef183c1c644dd963a1f42243ca230f9e137424383ae850b01ac115425784ae0a1450d44f58cbe288a278c847042d138650d851114850a1e51389d9050d12c650d857f191631d42a5837909ca12c226cc0a9157d0d060148a14867b0ac41a0833c89930a942644195890625444a983a30329133e6a2839703061dca159c21705660722264c2b7056214a450b44bf83ca1472258c35d108512a61e7891d0a3618d208cc3270236046210bcc7516ae085c0e4445b942e0ac422d41a9942e05d40d4445b89060e8c22d42db8c8220440148c748353285c158803d08f611b44c882db035112964b98ac8832b285c1b2844f026e26440ca822a81b325143c380d8879b2ae41e644a3963e0fc2211c0ff1ab50fc61cb888087df0e5c1af43cd879a21bc1f842d185a20fba1f8c3f1084512865a589828853010c2144493819e27f401383eb0f1a2ae40a783c1084704d41f243a1944622bc467419b82be18a40cd4029805228621bbc88106ee10dc211432d82960e8206bcb3901ae0cb2161cdd50ee603fc1ba883d0585123e6ea80cf13fa0b0a19dc11106750b0e01382c289130f8442d433b80720e5450842db867619ba107cd950f8a06441ba82da832336543e2887b1b2a064410741b19c4a009c51181b0890b19844fe431795120c5c23943038c021744181400b87aa002a169c17105a511ce42384498ffa1122233ccb5106e112639b86c6888f0e942ed826a8337066c6d94437907a1982200c3eb080109be4408d4516960d2c137409b9c4a033c04d4429907a108a200c427080110966d98ab902be07f2150c1c3037a0a82161c78d07d60b0a04dc0270135108e01383eb01a510365118e250b46070c161cab90543053c1e0813507c907f65118e250b4607f2070c105144638942d180e10819069644081a5004e1e3433082c284df0a4c1f581a51b66009c150826e881b0f041d6840c88131f6c44843578cc20d5a04dc83d07d6026a069cab9038605ec1e080d284df070c0de826e8137288c71285a3013507f64378e4f009b1e440268408818f286c50c82c503fa289424f80c700f225ec28f441981ba223a206c37b1c9e0dfc1f2440986fe0dec1f242d383120b4c50b43f19c9e0f721bbcdab06ed026e3c6809a8207) (ReplayFast.packedGroup 6 0xa9450d81eb031e288c45489ad16ca07fc50c82c504b625d402c8a1914362854118825680b3285c4a9830b075e0f141308a1b03d61444162861512ea054c12d8a150186030450f87bb093e113c02c80390b56297c0b4405986d21ee402c88e5018d09864a484d7097e136c169831508561ee44728a1f12c602ca118c0bd142907fe50c8e39144a288c45489ad16ca07fc05e8a1483ff30ec12f418f944622a44d68b65142a063c0ff82310482286461d8261031e288c45489ad0462090450d8a19058a287c0f9851104b61854227830884c3289471c80bd04bf287c1cb81391b2a356c6a28cb7041e31d41ea84e516762a6c5788a1b0afe322c00b8a15099e002c6ea8e2504ae1884612868710222a2443d8357163a009c24283eb157207f420e824e84af0b14154424f943e0e5c6ad8d45143615fc544887b163a31d41308b4b0cc21daa120c9d91196269a118c1ff031e07cc00b8a2311522864117ca1505a601f2102cdab0cc22c620ffc017144621ac08d8a1b040a288c08d89ad0f6e1ed40c7815113aa07fa102c39910ae285c1df8a250792287a0ffc0a7143d063e00b886b143a063c02b86bb0d7219a442b418f944622a44d689a703fe063c50f8a171446287408d83c9143507fe4ea8a24831f005c5118a1d0236286c4d680651152269c0f58a1510d6254c1cc855707420ebc50f87b705ca237c1768a2503fe131c261820500ea17f40c7854c840b287457a885b0e5a1c9425541ff943a005c511866503fe26b445489a70aae254c1d788df144a10ac1cc87b70f720e8408d8a1b00ca07ac50a8a4710d6081411785fd1692210402e81551392084c122422f95ea216c21c87f907f60b5430a8230840b287400b8a230cca07fc09c89ad1152269c2ab8953075e237c51282ed05e20b9421583990f6e1ee41d0820f0236286c0f58a1510d6156411188ff04a202542db82050bfa2104019825f00061192102ca1d15ea216c1718a6883ff285415882428273285409c8263142e083c00b8a15012613fc51180e50c4a099c50e811b0732286c3db87b5169e09b42a28af482730fb400b8a2304c6285c4a989ad041e13fc4548a1516ca0c2c1d083af078a093c00b8a23135a098c50b830b0fea370450a88a916ca35140c183c512a60ebc1d0820f18ea30944c68379012613fc712800b03e60a940f182411baa08143dc87b7143e356c1cb89630ee636ac0ff8a1b191613942bf84d10ab6267452f8369006a04e44ea8a6b143230ec343841d102218a41178e3909f623ac54c8550845f2da41598b6f196e2a6c1f7887b04c2009c440843715fe0fac1a58424827328541528a2507620c4409c84590b820bf425f807f085608bc218424f943a046c1cc86650aae286c50f87b90f6e10ac0f5896302a2237c5128243049e13444ce8a5f0622179c2184205944622a44a983e1135a285410281851136269c28e82b8840b288c45483a107c224fc1028856849f083c50a809309fe288c120898f143a07ac1274243802e288c50b83990f6e1ed42a287a30aae19944a988a9142a0adc19e84c9077e153417a87d90c4a090c105867f063a213c29e858e849f046c50d4231806607be00c801d0c0901360ea804c816f070c08283ad0782393c1bd837f07c9005e00b8a148083002c65a40179432005c14b80411436288c08d4041943e285450c8231143a07bc51283bf0012285c0208b41041e08c450e8009142e0ac41ed8337093207ac00b8b7d08f60e7c09b84c7016e08d42c68a06846b07ac1ca838f02cd08c650a82a5002e189c3f28a18831f1ae41688a2312a61e6c3128577031e0ebc0aa86cd088a10f42218245049e16ac51c81ce83df07bc50e8a1f0816005c2748a18841f00a450a42018f72078452041ff919613520f7ca1906aa28520ecc3450415073e08889f083531d0c219418f935a063a0bacd950cc207fa0b3c5ab056207bc05b416583da1ac4521412f856205d42f1812e82c7289c454828681b70a9406d411b935a2764281410d942e06a401e8a5281e3061c0c48171030a285a051c95308b5023e2858a1e8017002c50c407791422892038c8a1115238ec2474069942a289408d8069057a11d2005c0710042023c51381f310ea285c1008a2312a628543478c4f189a073c237800b012a024c50f848d0b6e218c434844f00a20a7c03b88a1066210ac4a187b9109a25ac5cd86df0b2901de43a8c25068231d41008a150016024c5118095142e1a3c6278c4d039e12342db8ba500ee048c4338d450306023c61d83d5131a10740ee831b1b2a01c4010887908060e943788e250cc236ac71d822880ef285400580931446025443a8a170d1e313c62681cf091a16dc4348863143e01c401088790d221b1444385d710e20aac4ef80f080170d040388875142e1a3c0478a2703e6080450a800b04ce03940108a2312a6313462781cf08de287c03b88a1075e0a7c22783310856250c3dc8825021901de038802108de11c4512849f00ee1ee4019407780e22894188849f0682001443a8a170d1e023c51381f3142a0a94576825704ce00846278c4d03b211bc238829f022a026409d8a05027a09d4139816302ca059c28380a28017287c1a08c7518760f5443a8c25131a080420e81dd0636365450b8071004221e420183a5011e289c0f98a2312a6389423786611b56)) (q (ReplayFast.packedGroup 6 0x288c4d68037143a01343db87b514a901a65128b9912ea054c2a480a107f6154c29086510d86131c20f80b2806f285402c80e5009a287c51188a9135a090450d80050c4a19a4191803700d22862047c98d0d0e20446ea8dab0cc210740cd4069944a00340f44037942a013451188a9135a090450d8037144626b43da87b714a900de01b84c304c900de00b8a23115226b40268a1f142a083c02c80e5093a090450d88ff0b3e09442278223000a28641628c3b0c4a19a419187b9006e254c03484cd017a0c2471c825e80d3287c50a81ab053628ac06680cb031225ec566842b016a0c12026c017142a288c454800512a60e6449f8a1d143207cc14f4037802e288c454800500b203941078a150f460b2456487a7069a2d0c0fd853a800b288c4d6804d000a270c5124005943e001424f8a18800b28540028a23135a22a402689a7006e083c4ec8059142e12b43dc8069078a023c5128a1f0562039450d81eb11fe017427081ef12c60d9c19d83f907ee0fd423f80ad14c9023e51189ad009a270a034ca23135a01344e18005143e1ee451189ad115201344d38a15041e285c158805901ca276450d81eb11fe12b4512806905061ad404b820f142a285c1588a23135a22a402689a7143e01a414186b5011e21ac02c80e513b2286c0f588ff095a131c0618003014e123454640a7942a285c01e82b10c9d025e11186430ab22a341288097018608243dd804f1431025e001848c811f2854107805901ca276450d81eb11fe12b45118139135a2124482881304460b7c263831f0006030a034ca23142a016407280a31431001600b8a231152285450b805901ca00144b9893f01462862002c017142a288c4d688a9009a269c01b820f142e0ac402c80e513b2286c0f588ff095a00f40d381af127e251450c823b03961ec40028069078a1d744e18059002e288c4548a15041e0ac407281a7127e08ec50c8a1b144a11f40a98783085a104426d84c7018a190c4ff82fd14920ce450f40699446187414182e505da297c46f84a8806f005c50a820f142e0ac402c80e513b2286c0f588ff144626b445487a305922af44a88765094a0c1c11382231432129c46f8037098e02ca026c20f00b2288c09c823d009a219c27a85b9161e0f3c10686370b9e0f2a026c059047a07b400b8a15142e00f410782b101ca288c4d688a900d2286c47f804d143a1aec3348a19014624fc4a2897302ae015413f84a7035e1d740f08a250f6218740a986fd0861013650f804d1baa005c50a820f142e0ac402c80e503da01a450d88ff0afe31d4613898d06f213946458d450306266409c8d95144638941cb8661110e0b6c5ab8569011e32dc54487c5019e356c013887b163a12141f58dab10e236cc3bc815f016e10843a08b4b059e2ad2047c05713b501363308a1f072e083c63a80691916309c5da835d1022351400b8a15030612c42b4889d1baa002c50d857f142e04e46ca8e25174a2aac34e8b6f0f8a033c013808f0f6e1ed46ad854510f632dc2ce8b1d049e30e424283fd07d603841d681050099023e50d8017142a285c158805901ca288c053808f1642069c387408f91520b4c50c40699432005c511811b143a22a44d6824103da08ba02cc017144622a44d680590482286408d8a1d13b2269c0f6822e80b3063c00b8a23115226b45b28a15143607ac02c8a1d011e28640348a1f0672025c00b8139144622a44d68b651436016450e80691baa35146ca8cb5041e31d43dc8399184e26341bc84e5167615fc645864110222a243e28a1f072e356c43d8b1d090a0fac7128a15030615a438b8357004e21d461d841d049e06f40fe83c91c71023e50b895306160e64332855707420ebc1e28a1f0f721edc215815112c6237c5128a1914360b343ce815300420c4408b404d9c760132034ca1b144622a40348483075e023c51188d902da2862047c18f144622a44d68b6500d2120c2d883c5149211fc2408059143a286c1078a151432287c11a84bd09f2130c50a82b1143607ac51183950722113c1c785ab0f8e2d24047406980d201d451189ad115228545b2803d031e0d8c1e285b106ca196410782b100b2287450d81eb143e0e5411a8391072616ac25e84c309fa13e40638a15026e028c50c40c7889e28643e3808f811e1e741fd8638811f0e4c1c88a1b0f8e041c27181cd124101a650f8a23135a22a450a8b65007a063c1b183c50dce0d9450d8395142a00f41588995089e297c0b68a1880b3063c51188a9135a2d9450a8169142e00f402c84830c4e1f0450f8069011e19641b2839502d2285c1078a1b03d628540b384c30f5e2862034c179142d01660b48a1700b2286c0f5818f002e288c45489ad16ca0e842d883c503fe288c45483af074205a450b8059143626b4034866d02ae28640a88323058a237c50f80c705b2104c5124069944605a44d68017115216c41e28a83075e0e8450a8b65142e00f402c820f054a286c0f5818f111624fc50f854502a21ee4313806511be29244b1836313420e3c11a84810b56131c27c80c300d2037a0ffc9450f721edc5248a1f02a228641c78395058a1e720b4c059143607ac0c78017144622a44d68b65142a254c18583990cca155c1d083af078a287c3dc87b7085615140a8896300ca237c17c8a248187289452f8873065a10d202cc017142a) (ReplayFast.packedGroup 6 0xbf40508ad9144503de2d288c3006a02dc520805507da13fc0498301071e0c4407b8a2507a2116419286691432026441283a70fe60f5a05bc4830b860cc45128311081d025e180838f012613fc30d803d14920d843dc833908fe170c22c809707a102c63328a19142e29243dc8855110e0262054ca1f07da02a402a8a1f07da1ee43d185a5118600f450b86650eee105451188a100f22862054c0b7094e02a418080b10cca2a0a05bc4a71432126424f8a250c76288a050c415044a22845114097812613fc0f583d307b20ef4050809702b604fc0e940b195ba288a054c44b08be230a04cc0a9001202a4332806f00aa0e3c04c806f16820e3c6ad84cf01520e940108023113a2ed42bf80b08133289403c8311093e0bdc04c40b1968235146ad866500aa083c63a854b06f230ec1ef831b0cc236ac0288dd51446389445089530a7e2b643ac87b917362094019885b1c722e941978b5715360d7c01380e307d620f45788d950f4a165c3ff882d11be27e2054c055041e31d45da854b06f230ec1ef831b00de008c3308dab1baa0e94010817f0afe285c61383c910ea2c0c5128e39108e2d5c20280a909322d0419b847b031502a66ad80c91682351401e802f153638941af802701c60fac41e8af11b2a022430d83ed0a162b3417e406f80aa083c63a8bb50a960de42bf81eb00de289471c8a1f143230ec1ef8dab0636288c71285a3016e35141cb81831baa043402a820f0162287c511806f144a228405b8dd51a8a060c1cb8e2518ea2ed42a5837918760f7c18d8a191b5601441668e39113a254c6ad8759099e02a433086ff196a2cec54d835f004e00240718ba507d60ab4120887b04ed043650b8c2705622d8c43a8b031b2a211c3308b571ab615a454d804315e2009c41e878d07d6038c0c28355040a119c57740a98b46083c63a854b06f230ec1ef831b1b5628642d5857f052a0c3c0a3837d037630940548b030ab2211c27f8d950012001205bc7a310ae219a058ca1f00aa083c63a8bb50a960de43328b53063605fc2bf8a19142e21d461d8c271606211c5ab840503d607542d58aed00de289451185a31c4a36544b982cd1c7201440e083971b560c3c330809d0dfe11a441b8d5b03a224ec0a8406f943e01bc332875480df38945118055041e16ac50f806f0162215c4358dab1ab637545da889d03d6074433088671a8a133c5d28397029e027404f830f09c2036c5768d950086009c086809f14320e6c18980b6821b32d40a58a19001204320a7c0550a2207ac2d580fd1431052e3308dab041e31d42a5837901ba0c6c59d8a9b15e220f41f58107040a0f2413d40b180aa14440f58b39013a03f450c406f9432052c65a8a1f1ab61e8c26787b50f6e0154288820f0b5631d45da854b06f222740f5849f02a60b34028897500de036c3008295061e30ec1e481bb15da10e41ef8a17184a13640588d9514463894369831b00122c0c12580951c96198459d8ba50482067410f842300e21f620a5ca1f00aa14442d581eb058e1bfc187814b049a027c50c82b5093e01442088313037602c453d40b7838a1e84054800e80ab015450c407b976a2274123405580aa013450b86651446029c0a787b70f6a01ec06240ad943e0c441c7838280ab287c0268a170011013650a803d14320ac40b18065015a19a442b886b0a46286c05b8a1f059a193c51180a70982081c031881f04260154051804d127d058e2f78163143e0f2451241639436058c51141d58cca0ac450b408f98ea26341bc84e50cc236ac6ea8a1b0afe322c20e808f0d0e07a4314814d10222a6c223883c839721ac1d341b583b628e20d3c237074d035630080d4832f0ac40e58b3e82730ecc09c8e2503aa0f720bdc811062d03060da81d7032d01fe060801500fd057615280290a2d04e60d3813902b9046e0d3811b02f5001633080050451005e0558016834b0ddc00281a484b711b450a422f845e2872097c12f142d095e2a68302819b05a4066424f82d218620f7c01b03dd061e0c382d2839f073c50a417982d205e2121c3ef143d09061448a18847f0014276423b8a220f9a03ec07d143908d620c8a18846307ac002887e83c700a40f1422786820aca0ffc4a3143d07f601484ba825b00a413340cb868204c409689f30c1e032a0fdc02918ea18841bc41e998ea13c20e6c6c1070104d63c68af1023620f41f283eb080e04d20d8c78d02360f040d3c13507c9066e61d83410c19063e61d834118ea0f52014c029142905660148a14826b0564002813482cb059451340f181e2289a0c2c005079905e611f8a2682d327645134167800a124a0afc0050361054600282c2829f0614513414d800a100209cc0050299040e0028102823700140a74117800a09ba083c0050541026e002809a81c7001420640df8732289a066c79d144d015e02b8a2681970dc451340c7935a289a062c9ad144d02de4ed8a26816b001427740b3917e289a056c6bb144d029e4548a26814300142754097800a144a034c8c1144d019635c8a2680b32c74102404d8012146201bccb5143a285c61286650be6092a00bc2fd0106038a002ca15000a0ac41528a1d0485001600b8a23115226b4002803700b218940268669143a17f435d86d905aa254c332842b15ea090450d8065142a083c072849d11fe1ee450c85af00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x189434a820b14321b4416a831f00a2030202ccd9500b1011e2b4871710f60d441ac8078807700e408880470072044450f87e3072a288c01d862b0cca043450c404780ea240201dc047072a129c1c28dd5066e044401c8047022600ec71d839508e2286461d818f068201b463a8a17184a254c06f8ad9131a0a7445586870a9a0c6c42a8d5b1b561984085841d110e2d0465a8847039211cc6a284cf04962a6c43d824316960fc41a5883d01d900ee1ca88a10076129c1c28a19066e01b456c8a1680771f2c50b803b1431044e0238395003a006c00c87b90f460e141b28605094e112c51288a1143214fc086c06d142d042e05e811100722402082c0e10c96115443581ce81c3001c037404d943e01340288a18809b04fc1f68d9512d2008400c82b116920234087804d041e04340378c8918ea2ed42a583790cee044c3da8a1b0f6e180450f8b411ab6133c1cb8d45007a047c42d84550cc222746ea80e1027e0fb46ca8969004200641588b49011a043c026820f021a01bc6448c75176a152c1bc86770226287c5a08d5b099e0e5c6a2803d023e11543dc8661113a37540358dab00862e9451d80dd101a02ec4088b3b1512286461d887b0f8a0ea458e883d156a08141f58b4b0b321d0421081050216288c2fb8a251c72168c3c68138821712cc59488d281c3042c3098125101a2e9437086d91676286461d893b184e110454d88751c4a0fcc1fe82d7054e1f1420489830e860d5c242814d1612009c0708e3a827f0ac4046803d0c9d047e435864e8227215c435888c821b072c4464101942e04dc0d640fb87e6102207bc87b034903be0f58723110236541d285db16c503b6102814c81b30d7c33040b79436322c23b40b3902202a2050cc25142e190420e817a80f3009c03c409b943e0e5411c40818f6a02040bc409787f6221c325408f8cca0abc443849b0d5a17aa045ca25062610c2044c9730cca06ba03cc989036101a6059806900f102060b5824e80f3153402a405b828e0912027ce39000e01bc02a84ad16c2072c04480790c1e13fc25b8081009e286402a820f03d62abc01e8a23114236546d58a1f09d2016c1078c75184e26341bc8a1f051613a41cb8d5b099e35143308b5306362cec54d8af11baa026a040c055041e01e45118b55114213f43078089000e01bc44385090a1e12b450f85ab03d60c3c04580810116039451188a116c2072c1588543010e28640f380a30f6205b4285890f0d6a0f144d08a49072224843e3811305d1020650b895314321894004853f051e17741eb80810d6a1fb442d405b92a62b640d18a8b0f7206da027c055011a288c5aa88a1000e01bc2da88870bae287c2d581eb142e199402d8a1900121c1c02780e5126a18940fe82b7051e10fc1b683b707ad022e44385d70652013c50c81371446228405183af121e05b2027c955144622842da8a170cca254c50c820b075e00243968725120e013c29f4079800e01bc02a88870bae12b450f820f0b5607ac1b7834500f2015410781eb000e0dbc50b86650b560d1403785d70ff2288c45089530416121a03cc30f1446228403c408980aa001c03788870bae12b450f820f0b5607ac20a84b906de0d1450b866500f20c3c3fc8a23142e10544a9820b090d01e650b86650b6a0ca44aa8a19144600244a987070a7e082c1d7872d0e4a013e47081f0800f022405087a3143e013c50b8055041e31d4613898d06f219846ca8d5b099e36ac0218007071e351404b83a5143230ec5a9807910ea0c6c0e58a4901162e3c24f8e39011e1074423408f9c4a15fc5ab8a9b15e220f41ff80e31baa0faa045ca250a22127c080404f943e028404b80550cca286402780790396022c50f87a3071e309401e8a4906ca03b45ac8a408117287c045807900aa022404b80a10f46001c50c804f011e287c1c78311093e2902047ce39187619846ca8d5b099e36ac02180210bae21e42da866507f61e8c6a287b50f6e0e9402a820f10b6023c43188690c02278439d85e10e4220a439288330fe210bc41c821f116e19ca03cc0991431013e50f80210046289403c85110622127c0a98415041212d4511804f088a254c1a983af06462be2058c7a31a8a2a6c578883d07fe06c455c8dd507d5022e50f80970162001c50f80a10f460e3c04b80b7152203b4512858d0116120c3328567085502de50f838f012e105c50c40b1831a014450c40a995122dbc65a800b0c51001e02a80a10f4605144958937143e0e3c04b80a9142e140423d8797007a0fa42c6885b14460f1407683fb140e124422b845d092e1184512823109162df419f800715160ebc17789b9120e12aa054ca1f00122862050c0970142287c1c780a9142e002450c40a98f2e215a050c097143e02843f08b41144a129c50f80a9071e199450c8a170116288c527803d01da228406c83888143025c05040a995ba288a050c0a90cca2864058886107f6028407788248163285c50f838f140e292443588568153287c05480ef01da03ec05b858d1432209443040a981420fec42a40a1943e0e3c1c540978f72287c42a8a19110e0262044ca1f0152022407d811f14821f8c1c180511431022602a8a1f07da083c5a0838f060202c404b8a170112002450c408980aa083c50f83ed01522d041c783010162025c50b80f700aa1ee419c83350112) (ReplayFast.packedGroup 6 0x1444508a150f7218ac1988ad9094e028c0c98a16816f127c02e403b8022013c00c8a1b03d628545128511093e054c1a7803b00ea17ec02882450282095405b864b0676073c1fc81b4816f0c3c1a98339041100ee512804f0032286c0f58a150082087405b87df007502de138845501f221ac0e7404f8032286c0f580b708de37541cb8019041e286c2bf81eb191631d450a80df1876063c6a28d5b09ca060c3b9804f0bf62e94156806709c236ac42380a9111238e4330871710f6090c440843707d6109c071404f9436094400d804e816f28942888a4280b737546d58661008614e40138134809f286c50c801903d6013c288805a816b285433281d5142e25cc080404f9436286450a804f00b502ce1078c7506f2139459d8a9b144a38e40718c3b07d61a1c41e80b705cd02763ef803a811f0fec0f74083839e03e410e404180222854003830e803f287c00f8dd50e2232d400c820f18ea2e943108379142a17ec44e8bb501ba0c6c59d85ff0bfa17b403a89530a7e2b646ad81cd0f461ed45a78d450c0218941cb8a9b1436322c05b83af0afe21ec27d81391102015c58e83431b2a2d2c2d38082803f007c3868dd51c4a1c4465a8019041e31d45d2862106f228542fd889d176a037418d8b3b0d8217fc2fe85ed142e309c1588aab0482164c0208943127e356c3d187b5169e1d446a28601047a0e5c1ce887b1436322c1d78d9501de051458e857f0d3a13ec2428ab50942053200fcc27142e1c346ea8e250bfe0e5c1ce801f0b422544573401f8032083c1ce8d95142a1c4465a8c75174a18841bc85fb113a2ed406e831b16761b0455582410b2635143e2808d011e027471d85a3003d02762428019040a0532047c20f07e61022046c661019d020e3e48ab480af1214102814c80832e942fd8bb5142a22741078a1718ea18841bc80dd06362cec4a888c91c9a0e746ca83971a8a309c50b8019143221d461d8078803f083c63a862106f2037418d8b3b0e2e2bc436085931b560364330883d004e0fac08380fb0409004651180110033015402b87aa8023053c50b8011144a356c0ac8c7501be35140c78c3b184a263420e81dd0636006454d801f167500660a78c25131a00445128c3b083a07746d587d1142a037c6a281831ab61dcc6ea815918ea38e44b48e250cc2036401380e307d620f457888811b2a21ec27f8019191202ca012cc250c81007e02081e88033053c50b8011144a056451189530cca0c9c00c8a1503d6094c3fc81d9020500460088a1b0a2207ac3f58a188023053c50b8a230cca004403a85ff0bfa198c3da8b4f10a6287c300801e8023287c0a78a170cca004450a80db004a0a4451d4025829e30944c68a1702b231d41bc8025174a190418d8a1510ce35140c18397013a37544b48e25023a008400c8cb5011e2cec5da806f0702356c1168c89153621ec34e888106ae2ad40138b4b069612141f58205020d00960a78a1702b219940088a1501b600940468a3b10ae1bec42d87b90f6e18041fd8a19021e02ec02885f70dc2127c0418b2905aa04942c28284813b053c50b86650022285406d8a23013a0a44299852d0232068204eca23108a1f540a78a170cca004c3968725013a053c50b8a2312a6199439e84390d5e1ab4334894105e6215204ec4950956216a008c011176a02d428881eb04a6027407e8a18816b286c0a78a170cca28542fd80db011e189c51d4011841e004450a80b5196a0a943138a3a8023053c612898d06ba1c2c4b4811d18ea0c6c5ab8ba5002102d60a78c25131a0d74385817f1b56389433083b901fe38ec06f8d450ad2045c05a8d9502c6010c3e2883d07fe1f4406f8d451446168c7128dd507d6070c08d83c1037a081458e887b1ab5045e0a78c25131a0d74385817f077203fc71d80df1a8a15a40ac8c7512d232244088a890e2e37544b4814f184a0d740ac8c751912204454487d101be351461d8a230b4636ac712811d1ab621ec0ad81168207288c450815912a6285427b848681ff053c612835d12d203fc05a8c890206083c4328a888207286c511814f142e199408180750bfe17f43318b4f10a6287c356801e8207083c0a78c75191230944c6835d0e1605fc1dc85931baa36ac4b4811d0cc22e9434e8ab5070e2d046ad8b4b1a8a090c58f81ff0696057a05aca150a2202d41de828081ff058c6ea820f1b2a2e9463a8e251b5619840a78c25131a0d74385817f0772164c021802714460c9c07f8dab0cc2053c612898d06ba1c2c0bf83b90b26010c50b811d0fa21a3c61d82c10206356a07fc92903622ae41f5883d01fe356a0b1c11d029e083c5d2822c82b72e9413e4157844229fc11540f78ea203da0a7c04d1429044e50c8a151446285c1588101026e05dc051833081bf158406f8112829732d463a80b7062e187c55541478cc217920a2c0ef06ad04fe3e280ce81b336ac06c413991020d5a089c1570f460cc44a88a22821b21ec58e80ff02cd042e1f5810681db2004021883d07fe06c455c8b0909ba36ca06fc5fd168103066a280799baa36ac330820f18ea26341bc8641063605f42028a1500f6164c02180270f8a20f41f58107040a2c7443d8d5a80db285415b82a505621a5450b8a1905aa254c312849f00a219fc1018032803f28a44568a15003e0c9c0268a3b147a285c15b89530fb2)) (q (ReplayFast.packedGroup 6 0x2e9420e88470392043403d85fb0532001c09488691912194c054406f8a16014c0368051003a020a018ca15142e00641588041143e0044018832502c205bc0998a250202065c06f825b089e0c3c3dc8b4f171e014c02d8a48806300641078a151c4a063c63a8b530636285c6138c3b0082011450f80110a1600c40228a1f0032083c50a8e25031e31d45a9831b142e0ac41cb8d5b0022006c47d81370546040459c80a3196a0dcc0b98b3b0d8201bc3db8331144a38ec05f83b1191236ac6ca88110cc22a240a8406f942e011450a8019041e0ac408083730002063c5a98c75054632d40e6831b1676004400d8b391c4a21d46138c3b0082287c1cb8d5b003e161c3008bb51606211c224875100de287c0288a15041e285c1588101026e06642fe87bf05aa0df40a480a5144a055c0898095043d01be0578d4510f604e4440806f073a2e946ca80788063113c029806d003a00c459c80770f463514524805b142a0fb46ca8875072e083c63a85fb083a2e9442381c900f101de00c8a1f010e004400e8b3910ea0e5c1078c7510aa17ec2fe839d083a2e940578d95108e07246a28078809f285400c8a17056201040228a1f003e013c03b8a150032287c022804f142e010400880b500a601b400e8051010501de56e87a30f6a1edc3008097142e28540b0816f00ee18b204bc097026e071c08080a312862cd445085fd00a228943df81490b59025e0208045143e004450a844f00a601b4018858d1492120c59a85fd00b5021e2ff87b710a901be6a28a1f00a2083c09b88fb0046006c7128875142a0ac463a87bf00de0b54644837d0c5205240528ab5144a38e40ab8b4b01260d2c6ca848507fe06a407140838022287c2278041003e08240ef8a2503c224cc13f4031943e0bec018855c80db00f450f88a702220c3a02dc86b10b5014e50f844f1049013e50b803d0f72142c0b083bb042a2892020c045143e285425380410a1618ac3328a8314320d241a383ba8083129c50f804f00822862027ca170a7e2284512849f143101062538a1f072e00641078c75093e21d45128e390b46228461d818f0a7e309c5a9831b1c4a010450f849f144a228406f8a15007a0ac4253801107da1694029804f0f62201c404894315160222020cd95174a107402d8847039217ec020405b841e2854712818f18ea2d4c18d8c27143e356c06f84cf187621d41cb841d108e072402d4053894e287c00f8011093e289406f88a1009e153c4a189450cd619b4300821e809f285401e848301462c6c1b240458646287c00f8019041e31d40088045142e30943328953131a0de40248a251c76013c5da835d0636014c3dc87a30f6a1edc3348d45166a180451484a718762c0c0368003072a023c03a406d942a060c1078dab143e389404381f9072e31d459c803300da11bc47d898f108e2c9400240538032083c63a8045184a26341bc804f176a0d7418d8a1f003e0c8c50b8049144a28546d580b91c4a38ec3328dd5010e07e41cb8d5b0022198c56e85ff1206129c5d28aab01b6074442b8d45099e048c10b83e310d62a6c088833301b22ce407080f5004e322402981b1015a2ae423c826b07d6263c05484ff032101d624682010af1013e2fd804f0032083c0228a170cca285400f85fb01b60c8c0248e251c7631d4612898d06f2254c0438a1f072e356c00887a30f6a1edc33484cf0b0e17b4312800b0c4e30ec320841d063607a40d38887167212246ca805a809f221c42a404992a618fc3348554808b00641078c75142a00f41588087023e0e9c5da854b06f236ac05c889d1c4a0c8c50f8397003e00445d284630c9e261406e8d9516720c6c0278019041e31d450a803d0562021c08f83a7176a152c1bc889d174a037418d80110172261459c84631b2a36ac7128323143e0e5c00f85ff0bda0114332895315b202bc21587b9169e28641978d450c7e01440c18a251c760124104404f90ae11545a087df01c21edc51686691a8a32242f68183102201144a9863f0856289471d84f3009323ec0024045943228545d2820f007a0ac4043811f074e31d4613812315562ed42a58379113a037418d80110172261459c84631b2a389450f839710ea089c0208019041e31d450a803d0562021c08f83a7176a152c1bc889d174a037418d817f184e2aac0918227080a004405c89851672118c6ca86611b56389450f83971ab638ec22081508083006406f8c3b0181007e50f801f143100ee04e8a14803f013c50d801f008201242388a150076037c6a281830032083c0c784e518762284008844f1baa0e5c2bf81eb191631d40228a17184a19944a98555131a10ac6ad80c90f721a1c1c288110cc201d43138a1f020a072c0e740759b562d5c65a84551536090c712886b004e020c059401f8076286c50a80750bf617f400f805116aa09fc2a685c7016e000c4e08097091a2dac2b840b7807617ec50d8a151b560064107857f031e13945d28bb51916227461d82ad046a2d5c06f8d4518ea02a438b83971ab621ec44084370306164c06c8dd507d6109c05b85111c72038a05bc0110076007c2fd85fd1436285413f8b550a9a02ec6d58019041e15fc0c784e5174a2ed4645889d18760ab411a8b5701be351463a80a90e2e0e5c6ad887b110210dc0c1859301b237541f5842703d602dc71c80e28177) (ReplayFast.packedGroup 6 0x6402c814c801f285450e81f3143202f44a4400d942a003450c83551439003650f8397041e13fc50e81f3001632dc0c78c3b143231d46ea8a1501260a9409683ed03c600340178415010a02f40d586210a6614b4343802b024e356c0e6831b0f721e8c59d8d45001e00bc20a8a1d142a0a9450c81f3143e00ac3d18d45196e083c63a818f1876002c310868706362cec3dc81cd1ab613fc04981e3001a04b4042845901ca0fb40ae83971c4a288c6ea801500fe01ac0ca83af0b3a01f400b8a17184a0c546d5801d083a13ec59c8010801f1e843dd80d1144a38e45248c251b56003c20e8472805f285450e81f3143200c40178a1d03e6288c50f88a1144a0ec450c849f142a00341f6815d054a01f4028811512f6116403f8017015a03ac2574031817a2522017c4ff142a024c50e81e30a5a287c299812707da288c01587b90f4600b401587a30f7228742998a1f14322854006820f09fe024c0f183ed02ba04b415281f3005e05c40c48181051a04ec2158459047e04f41d5803102560fb4049806b0466173400e8033078d00c603f897b05fe0c340488a66805f287450a8a1903e601f2016c48307460d92015ca1d03e628641178a22802711ec0048013143e0cdc0c54023943e356c00d401f9446393446280d680373514418401990020dd2009ca170f6204ba008c47301ed003e5118e250b4603da003cd5b021900165118a190082287c00f80070cca254c00d8005144a228402487070a7e17f4357896b00a227842ef865d001e1fc441788330fee29a4353841b0e41003e2658073104d0016003895300462b6414e88ab0a9a00ac003802315b222ac4a9829d0a9a155471d800f0032389400d818f041e31d461d801f000a009418d8c250cca066c02080451ab6287c0088a15176a07445818dab013615242fb8661167211bc17e87a10156211c0f48321006a32d4009814b080a0e0412585a90ea22c7c6ca80ec8057221c42a40239c4a006c0c7820f18ea30ec00f8005004a0c6c61280070082356c50f8011142a1e8c3da8d45099e008c2fd85fd083a15344298ba5009228a46ea81231c76085c6d5802b00060e5403a402b943e0e5c6ad8a15167200cc237807b01ed008e50f8a151ab61e8c26783970032003c022801f000e1ed43db802301aa1e841d88d951a8a083c0c78c7518760014012831b0016309420e81e915362bc404683130c02199439d86e101b6389400d8041002217dc5208dab01e60e5433081cb0bc21b5459c80b10242012471d4023804630ec0028c25176a2c0c50f87b5003e1edc300800f0032006c0c7820f18ea009418d800712a61994020804500222854456863f0c4a15d41d78e3b02aa00ac3308dab143e28546ad87a3099e35141cb820f18ea1b4c3648c89194220440548b570ea2090c43d8881086e38941ff8a1f072e37541f5805715722c740d88d951672023c244402b8db21e84165802b14be022a011c6611b5630ec0028c25176a2c0c50a8019041e001c00f87b50f6e180450f8d5b0f46133c6a2800f1c4a063c63a8025063601141cb801104ae1de443c8ba503d201ec54d824310f6220441e83ff00462d2c01b87a100f20ec46ca40239b5638941cb83431b66114c0838dd50409003e00c8e250036063c1078c751876007c00280250636309400386650082287c1cb8d5b0022285419281f700461e8c3da87b7169e19a4267860104ae036c3bc8879005e199450a80db0c02287c008873b01aa22f4370800f012a04c4029805100b600b4104402f976a04540288b03196a1b6401b8dab108e07a422482d5070e2c7c0ff8b4b0cc2177c1218585107a0d0c09083ff1b66088c22984ff02ea041a011c325000e2b64455854d0046221c42a4023800e254c3328019143e19841928ad9115615346d585551c76083c0fb8e250036063c63a8c3b003e0014012831b184a01046ad8011142a2ed444e811500a207445818cb5002602b404d8549167607345d28295167204c412082c10ea22c7c0768d9509fe039a00dc18f0032083c63a8c3b003e0014012831b184a001c4a98041008a356c50f8011142a1ee42858ad90aaa0a746ea88ab144a38ec2a68dab10aa3894330803b083a0fec4438b4116722e945da80991a8a048c44e811500a232240c182170d3a32d405680a101d2011a002c00712a6011450f8019000a1ee4285855502c22892002c875000e19940c78c3b0082287c1cb801f0032083c63a8011142a008c3d8806d003623ec59c804f1c763894037802f0bf617fc1ce8ba5015e365403382ad1a8a0c6c4238dab03060012017c01f143e011402080070022008c3d88a1500da00c4027806f144a0524017803d05fa1ab42fb866903a101be51281490bfa1abc01ec0510b5a00f2027c019041e2854008801f0082001c011806d026e0ac44a98a1f0092155431f85fd0d5e014401e82d506fa02940ab8095043d00f636c87bf037100c650a80110082001c011806d0f6205bc0a181be8047010450f8011003a008c1c7805300a2010400f80110412077c51281e112660122003c18f187601040228a1f041e31d40088a15142e2d4c18d804f006202d40378a1712e624bc00c820f142a389443a803d0562309c50f83971ab6007c63a801102c2186c0998a251c723654044819701be168c4b589670f62351426786611baa))) (q (q (ReplayFast.packedGroup 5 0x2c0098037143e000450e802f0046003412c823d095a097435b82dd078a258c1b58369149200fc33e82eb04f2002452f80c3123a11342a0894312fa0b82004c00503ca008450c82c50065001e0038219002a288a003ca15000a066450f8d5b0f46133c3da8dab0002287465b8007009a00241f6886b0ca237546ca84e707f6198402186ff0dee137c0fd84e51676006c0a383eb0b32003a004ca23003200140038a1f000200241ca838f0b5600440028a1d058a2862008c0251431003e5118e25003e2ce471d803a8013001c02687a30f7200c4511800d000a2854512823b001e004401c8365011e0022008ca25000a000450e81e505f1003e0028a15143e000450e81e512c60be2005c02d142900260028a150006120c1e28001143a00a40f282a500561ad414185b10422083407282bb063e067c04982230785001e0078a22800b286c00e8a22800328640008a1b00220104027801680030004512801f144500060138005000228540258a1f0ada00242c48a1502a60b3400881ed0dca0c64024809f00a20bf2000c027001600042a68006804f001c2fe85ff1446009a018ca2300620112003c00700a9014600380ca809f001c034404d800e0202024c00702c9011e00380f0808b001c2284041800e05a201ec007085100ee00380d2806f001c1244035800e0422019c007019900c600380c6805f001c0d9402b800e1a12013c0070365009600380628047001c103401f800e09a200ec0071645006600380c4802f001c34b4015800e1eaa009c0070a0900460038522801f001c053400d800e1302005c065000f287c0038a19000a002450b83db09320cdc50a82b1009a0404009805300c1001e50f8a19142a001c2ce8a16800f287450a8015001632dc61d8a19041e31d40038473083a16746124007801a198450e800f0a6e2864003805f142a288c6ad84cf1a8a168c1cb8cb7041e31d40c7801506362cec6ca8dd510f62c741028010802b28740058c3b0c421a1a008cd451c4a3754011813f0526009c0854007802a38ec50e800f0a6e0e5c50a82a5001a36540058cb71c4a063c61d8a19041e31d46ea859d017a3094012831b0d822cec330841d110e11cc5ad8a3d0b263514008801f000d005650e8a15001632dc0c78c3b1432083c63a8bb50b3a0f7c612831b0d822c0c59d84730b2600440068661196e083c63a818f18762ed41ef831b16761b0450e800b1432003c29b8a150b3a309458184730b2602f41cb82a51b2a3894511824b147a0e1c00f8af100e20672008ca1d001e14dc50a81f3143201f471d8397001a36545118dd5030e1e8c6ad80231a8a36ac0a3875110f6) (ReplayFast.packedGroup 2 0x79465b8a251c7600241f6886b1baa36543308023001a12b426f81f500ba290c0fd844f0006023c27282011676006c01e88771252086c232400994461edc00387b5006a002c0118005143e000450e84ad072a28940f28009000a28741628a1880131854004844e8017001c33487b70f461ee450a80051446)) (q (ReplayFast.packedGroup 1 0xb1402384d68007000c0038a1f093e2862003ca23003e2892001ca23003e28540028e2514461edc00387b5006a287c6ad87a3099e36ac3dc8001143a) (ReplayFast.packedGroup 0 0xa150002287400180bd1446286450a8005143a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008a44000000040001000000000000010044020000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008a44000000040001000000000000010044020000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008a44000000040001000000000000010044020000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 77, 86, 90, 100, 156, 174, 206, 210, 213, 215, 219, 235, 250] 0x400080008a44000000040001000000000000010044020000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
