import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e638c69873)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1288a0)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de39c678c7)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x117e2826c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x130830)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xcad8e240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13b846)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x20238440861)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xd9dac248)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2444688b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb2d5e2ba)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11fe38270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x15a29416825)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x4f01e)) (.fork (leaf 0x1a62cc49883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfb5ef3dc)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12f65727a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x111e1c436)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdfdb824c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x146685286)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11be3026e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722644a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110a1f)) (.fork (leaf 0x16228448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbfd782ee)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1438d6)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12b826)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb6d66234)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13a844)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4346)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2644b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xc758723e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13365f4bc)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1c22844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x114e22442)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x148e8a512)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1025fd3f8)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x121892)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1a224447889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf55e3258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbdd742e6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12964b276)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239434865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x154878))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14267d284)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4d62234)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x121e3c272)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1328b4)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x13be704de)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13165b27a)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x113e2043e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x102a03) (leaf 0x147e88288)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe9dcc252)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb0d5a2b2)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11de34270)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e2744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xd0d9a244)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x139e6c280)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x5)) (.fork (leaf 0x1a625449883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf95eb25a)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11e80c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d653278)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x110e1a268)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12681c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x145683286)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e23c4580f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125643484)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10ae0e264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13f6774ec)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xff5f73ec)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x120810)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1346614c0)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822844e891) (leaf 0x2bf))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1368bc)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x149e8c516)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 43 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe65c5250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1a233c668cb)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xcbd9031e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x136e6627e)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf45e1258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x128649276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613266)) (leaf 0x3a43c86d0d61a630849052))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12589a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x141e7c284)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 5 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2744688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11a804)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b66f4dc)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5d03a)) (.fork (leaf 0x13a2644a893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfbdf03de)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13065927a)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x14227c4e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x144858)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1298a2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x138840)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xea1541a815)) (.fork (leaf 0x1722844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x140850)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x340580a012223846010) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc0d7a2f2)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c651278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be27c4d897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619268)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x144e82286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf05d9256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb7d68236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x124e42274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2844e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10a60d264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2644b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfedf63ea)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x133e604be)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1c22844e899) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x115623444)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xde13c25847) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x14968b514)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe75c738c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ae2e26e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644b889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x102dfe3fa)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xcdd94242)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12d82a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d88a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e440879)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x142e7e284)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2444788b) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xee5d53a8)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5d64234)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x122e3e272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x20230440841)) (.fork (leaf 0x13a26c4a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10960b264)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13d673282)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc658523e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x132e5e27c)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x14227c4e821) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114621440)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x10c17b) (leaf 0x148689510)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19626c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb1d5c2b6)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11ee36270)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x7a0d416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x7)) (.fork (leaf 0x1a625c49883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc2d7e23c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x145e84286)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2744a88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x133836)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd8daa248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1428d4)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x12620c09803)) (.fork (leaf 0x16e27c4b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xffdf83ee)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x134e624c2)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668c5)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762726c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe45c124e)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b68f28a)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe5dc4250)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee39c6b8c7)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11862926c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1308b0)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13666527e)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd219c32863)) (.fork (leaf 0x17a2744681d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12581a)) (leaf 0x17a2ec598ab)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2444688b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb355f2bc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xea1941a825)) (.fork (leaf 0x1762744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106e06262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f280)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5702e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf025c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xc3d802fe)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12fe5827a)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15787e))) (.fork (.fork (leaf 0x103163) (leaf 0x13583a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x146685508)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x129822)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1386694d0)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a228448889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc05792f0)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12be50278)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10fe18268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xdcdb2362)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x144681286)) (leaf 0x1da3ac6686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12b8a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11b806)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1942a845)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xd65a5348)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13e675282)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2644b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfedf625e)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758730c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x133e6027c)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11562326a)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe6dc638a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xcd593242)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e4748b9)) (.fork (leaf 0x14224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf5de4258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11d80a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c276)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14267d4f8)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb5563234)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x104169) (leaf 0x12263d272)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744d895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x108e0a264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xd4da2246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x141852)) (leaf 0x1da3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x72064)) (.fork (leaf 0x1aa2744c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13e84c)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11462126a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x104a07) (leaf 0x148689288)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19623c45883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb155b2b4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11e635270)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105603262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x85)) (.fork (leaf 0x13625c49883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11e88c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x10a16d) (leaf 0x12de54278)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x145683504)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x125e44274)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x142854)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf825e)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x120890)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x134e6227c)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c22844e891) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x116e2626c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe3dc037e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x1458da)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe65c5388)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3ac668cb)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13783e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0x13225c4a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd260)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x121812)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf4de2258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbd5732e4)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x128e4a276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10d613424)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744888d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb4561234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x123896)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13be70280)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6704e)) (.fork (leaf 0x1aa2644a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xc4d82302)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x130e5a27a)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2026a)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1448d8)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x11e23445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe95cb252)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738e3)) (leaf 0x3483905a0ac15029442024)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1388c0)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x131832)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x122894)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc60881)) (.fork (leaf 0x16625449883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc157b2f4)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12ce52278)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619430)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x144e82502)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf0dda256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2844e88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10a60d418)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13466127c)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1422744c821) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13683c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe35bf24e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x149e8c288)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(inc h 43 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c728e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b62f26e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xde13c1780f)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xce595242)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10ea1b)) (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12d8aa)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbf57723a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13c848)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0xdc5b1360)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xeedd63aa)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb6565234)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12363f272)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba15426845)) (.fork (leaf 0x17a2744d895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xd5da4246)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13de74282)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12f8ae)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc6d8623e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13365f27c)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844f891) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e2226a)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x148e8a288)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb255d2b8)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11f637270)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13d8ca)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdf5b736c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84506)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4780f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x126e46274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ba2f44e895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10c611266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd95ab248)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14620c11803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1005f93f0)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xca58d240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3946a8c5)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762744c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x128820)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x14be9028a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ba22fccc508bd119e1cf83b310d51186166839c850f0a1c667445f850e333211fc23f10d10ae639382b910cd1176418882710f1084e1d188ab0735081e10382130ccd07960f081e50ccd062e0c5886a88b720e4291877e88b316a42d24457906217ac42a44538562219a228c49908c5113e1db83a0847f08f4459823e863b31bc18e8c70878b32e41e28cba889b19a44828666850f33241438cca88971f4432385490f7511262c6858b046110e63618438888f16242c38230888b175c24e84c68887064c11844398d8208c2087c10f10c510c634e869f10f110be17c88b305f510864338691120a1a3a20ec5831072166a101c20310cd106e1cf886c8833191420bc6090cd1105643582f505fa01ec18c8244882720ec2cd44118a5208c2207c26704c60912206c69312021a5a205c7450e8e08c2204c6a10d3609221d2c2c70749101e14f8284880b1adc35d823088071a5443344018412083c12243ff99d633ea175c2eb165d0ff61758b2c87f70bac59543f985d62ca21fbc2eb164d0aae1558a4a87eb0aac52443f18556291a1f7c2ab14890fae1558a42857b0af451e43e9857a28ea1ecc2bd14710f5e15e8a3687ab0af451a42c18582287a1e9c2c114390f461608a1a877b0b0450c43b98582285a1bfc00b141d0df617789be86f70bbc4de437785de26ea1b4c2ef13710d760b6899c85c70b8c4c6435185c6262a174c2e912fd0bfe174897c857f25bc17f82bf12c10cf617f895c866f217c316432b90b6145a0d3c85d034d01d642e8074865318a43bf4321834607ea178cb411686069631581a510cd0bae591800116490b863a4874b04610b664ca899700e311bc03888688583284c1278a14857b28c42968a32856f28844508a22855728fc1298a4085531294432416f940227fc44d89d88017002c4f689fc80170c840b782ef13820b2c4d982eb13460b8c4c982b705560af416082d90552002c67c8cf71245002e005893085530aa449f42d985b22522160c2c112ad0af615e896685570aac4bb42b785c226120b7c2ef059605b417182e913aa275c4e289bf135e26c44d3899f131a25fc17882bf056e257c4b0895b129e05bc4a642f192de0bc44b5432185de0b2c0b689e913d6276418689d1137e26c44ce89951126265a186c9d9138622644e242ff85fe252c125894c85ff0adc4a742f189a62182177c9b504a226da165c16d05d626820b6c2ef05e20b2c15f82b712e225cc4b5895f12c2256c4a7816d12990bc6174898085df0b8c4c742eb85d60ba4170898285d70b8c4c842e992f2000c4bd42e3930e09344c442e185560b2c4ba42ab857a0aac4b242bd85820af44aa42c185b20b044a342d985b20b8467b8cf512410b86005892e85b30aa449e42cb85560afc4b142ab857a0aac4a942bd85820af44a242c185820b2c67a8cf3123d0b2e005892c85830aa449d42bf85560adc4a842ab857a0aac4a142bd857a0afc6798cf112390afe005892a857b0aa449c42b78556250415b82bd19de33b448c42bd8016249a15bc2a912690aae15582b719e233bc48d42b7801624a2155c93705532174499400b90b22492004c00911a2002a151c009119e002a143c009119a002a13ec0091196002a12ac0091182002a003c009115a002a002c0051112001a129c005110e001a128c005110a001a001c0051106001a000c0011102000a127c00110fe000a126c00110fa000a125c00110f6000a124c85f10b621d2122c85d10b221ca118c85b10be21c2117c85910ba21ba116c00b10ae0022115c84b0015089e424800a842b1fe400542138c82001a103c63d000d07ae31c800683cf18dc00341e58c6a001a0f0c633000d077e301800283bb17fc00141db8bfa000a0ebc5fb000506fe2fb8002837b14f400341b98a6a001a0dbc531000d06d629780068367141400141b1892e001a0d7c495000d06b624680068357122c00341a18912001a0cdc4610005064e22f800283231174001418f88b6000a0c6c4590005060e22980068303113c003417b8896001a0bbc449000d05ce20e800282e3106c001416f8832000a0b6c417000505ae0038413000905a600384110009055e003840f00090506003840d0009048e003840b0009048600184090001047e00184070001047600184050001046e00184030001042600184010001041600183ff0001040e1fd800882030fe400440d587ee0022069c3f5001103461f78008819f0f5c00440cd87a60022065c37d001103261bd8008818f0b0400440ad857e0022055c2bd001102a60db8004814306d400240998366001204bc1b1000902560d78004811f06b4002408d83560012045c16f000102260b68000810f05ac004408582d20022041c0d500090206069800480ff0344002407b819e001203cc0cd000901de065800480bf0324002405d815a000202dc08f00090166045800480af02240024055810e0012029c085000901460418004809f0204002404d80fe0012025c05f0001012602d8000808f0164000402d80aa0012015c051000900a60278004804f0134002402580560002011c027000100860028025000d007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x256c16c43c592b20b621bec3c506fa1494670437d86fa33a21e2c3ff078a149466f43c586fa339a13ec27d19420f1464b427d84fa32aa28bc517193e0f1464a451784fa32a2280c501193a0f14649450184fa329a1fec3fd0a4e30aa1fec46f18710fee1fd852718510fee2378c3687f30fe42938c2487f311bc61943f187e20fe41788b4c87f314c45ad43f18a5e2da21f7c3ef07e20bc45a543f18a622d621f7c52f16cd0f661ec83ef05e22d221f7c53116ad0f662978b6487af0f5c1ec82f1168d0f662988b5487af14bc5b142eb85d60f5c29e8b1287af001c59043bd87fa0ef429e8b10877b001c58f436987f60da429e8b0e86d3001c58e435187f20d4429e8b0c86a3001c58d433d867a0fc41748a2907b10cf62908a5485ff0bfc1f783d7077a289a17fc52114a50b661b4851705b20d4417f833d0a650ae615c8860896f187c2824061849a019c0304499849a126428044af90d60c6c25b40098012215222bc4a1095d11461268450861b002422b4163861a058a2e6c25b116e09722e5c4c911be133a2e4c0ef113a03c22e3c39f10d910be217886a87370e6c43643a3874621b22b4c56910c508e611c88688b77000430243f38d1e219a151c2a307e5165e2e588648b2b171c432407588ea01d20bac00102e911560018454881b103443345938d32219a17ac69310cd093e17a886a815f093c057423b847621a211ec23d10d109061208868858709541614591849a0182017c24b005d042e085886285fb0bf443542f385e621aa17cc2f910d50bde17b886a85f70bec43540d784a6035a284c24f0a1107f60fe8866840b081443341fb83f6219a2c5c80b10d9161e00488548aeb201443645738b9a21922b8c80d10d915be403886c873b0e7443644dd89ba2182231c24d08c51386270886089af135c430456d8b9e21921e8c5c910c90dde2e2886485d30f441bb8a0902de27fc5008a0b09da27bc4f989dd05d2270c15489c486ef27b41bb41d190ca171c47885ca839307240e8822e8ad721b441c858309f5159e2ea846d09951596540856d1505158e207824285a30b4411745618fc6157e3df89070f6d14ce299896c86ef0ddc4fb43b5876a32fa2a7c3b519790b6616c89988a2f145c4d4454b99321f9464d45478176020c09f4211972a08445cb4545959e16bc568454197ca1bf45f3453f959e16d4568453d96120c34583453b972a1a8c5cb45398506225c14645378bd21712220c44110c114d6434829704811446204851104910436086886289a30a2445c828289571fac26187b6883f21ac0c483c305e9104e435818506320be21bfc48308250dee1b380dd06850d762a3854b04610c3643285ed10c1084e109886c85df218c29584b2859700cc07642c182f6060c33342018402219a15ec55b0aba08c215bc24b083d0aae2ab854f046109964358317085d0986132826110ed05b65ca8221172d002e15b853505560af41718a2f05820dec1ae800b02da0b2c1778a0f14220c341bf89c5140212ac4cb437f933a26c41bf89c51402269c268886086ff26fc4d689bd13a627944f689f886bb0d744e6837f02de27821bdc37f02de0dec4f289fb0016284229ac52114b10ade5358a690a6a0adc52d453585c628ac1f483f507a7148452b42e387a614d41bb89fb05c60dec4f34535941a0ddc4f689f686ef0b8c4f189e1061a0ba615f89c885c70afc1ae89ce857f0ddc29a853705c60ba429982be8a6f0b644cd45358a2e26aa299c53310c225a4220896a8a67219c299886112d610fc4b4453390c625ac0228968800f2c540038b168a632d3c0028b508a5f2d742978b5d039e2d7a297c8670c962d7a293c861183e0ae461043c5991e1f4c64843b590d60f1465d83b519710f161e2886c8a4b336c1518cdc86fb338c0048ce486f70d744e9837d0a2e0b2c4d7435d86f6149416c835c8a4b145c4d64521949a21942af8a4e8a3f21ac162841482a72b3c0a98ad08a2f269423a89a689ef27fc50084fd09ee092228acb8f17462e945ca8b97171222fc5bf451384a20912288c60f0ce1143e387870b10f1141e3df89090f7114163cf8788863f31bc18f8c708a071c2411245018d7e11a423144d98932126c11841e790c211dc26c81af0b4107860f381e1044b21a4112890b0dc5089636d886884470894111824489ff218c2f78525096513ee43688051216202a27cc24d09ea019403044f5809a013c09d44f380b6015c09d43b5876a21aa1d0c3a110d9136e43688370e7a20120d0c86109b60684278c4e70491137e06e84c5816e044407944c38ca2194c11842df86320c6c12242dd85be0b7411744c18d561ad412441a190c2136c0d084d689771c1c3848248897304ec448813e896f02e421744b38aca218a258c86b063602e417d44af88d2131a24ac8650bae12521e2ccb919760f1440f8868895b21942f285830b9512962eb85c6892f19343a487b8892b21942a0849d0bd21722249c3c3047112462dd8878891f1e5c3cd8878891b1d0439f823083ff07fc433448b950e2a7222ec4e909d61172244c8db09c10c8e1918876881720e4291859b0b4611f40de88390816121e3c189010f0d11ee354847a84fb328c13e8ca484d32f941348be6890b31bc638879f0f42092223dc4eb0e5111e62eb886488eb12144304471976e2f32237cc2d04aa)) (q (ReplayFast.packedGroup 6 0xafe2f28581057d1ef6300872f857a1eda300c6450c9208c2005c0bf0c02002c3a98a6c80170cf400543c598761d0c61e40bf944202fc51142d985b210ac1e2472b8e561cbc43447b198221c6460747ab99b20df23d3c0bd01d91e9640087ff0efd1e8e5c08b888d2f044434b41e790c211dc0f3859b086e10423cdc8390e7a203a303c6070c3616ea0f5c1eb0f0d1e5e0d182b104bd1c1638288628f2b20ec42383a28f2713a4275887883432184124843303411e4643084e508ee137201fc031007e00ba381c2b110ce0ae420487030d890d8e1b183428ecf1cf441c87e10a461d9c3c3478f8cde19c421587d301d9114623e8450842b1f6410a8788833f05fc0cf478d90ce1fac21e83f2833f067c0ba4783806a00ba031c07300c507ae0f5877e8ef7072c3bbc2b10a711dd604082448ed72ecc2d6cbcb17ba16b2394c7290ce11da610b82448ecf06f42d14009906600223b2cc690c861be43afcc7918f60c7462f8c628ebb01bc285475b959e16e456847598aca29bc1eb42ff978a2f645f742bf88fa166a0b7c2bf02de0bfa3abc25108111d565b98b888ea72a0408c8a8284eb2f9413a8be68ea3091434380370db11d3e43587d30e6d1d361e983f48e972aa45584747834a097a285c0bd02710d761ae850a8e771d243994739959e16f456844bb97ca12ec5f34737817a0bea0dac5a1036a166a004c7e700111cd63e887b88e6718242dd436f86de218a398c1cd038e08ba17ac43305e91cb639682308e5f2cc40c58b328e5b0004117472b9662185c59946f7862e1bda285c50b0a111c0e43382b9081a10cc43045ad8c6a19dc31b8c070c720fec38145a78b4e16b2394c8d70cdd1c9e2d486e08b5b16b443c471597ba2fca031c0630b211c4e02186988c3b219c20482490c3a164a382c7e305dd1c0e31e8c470df21c0662b86fd98ce31e237dc48310c11be62fb8527050e17e41e9845f07e91bde18a88768deb16ac12446f18fa2150c3f187ba8ddf0a2445d82848ddb2ac456246eb8cd623ec3364181884e19ac0c0818311ba1332211c423056d1ba621384e709991b9e1a3837a88ff11fc23145db8e2210a423685db098d1b9629584831086166a1e3c3c710d506060c1818109911b8e0488093045d0f3e1e683cf0ae91b8629185a28dbf1f9c2c346dd8fb61b6e3e387c08db303bc44f80f48b6f21a40c38263048116c620485b70b611b5e1bb88ef0b2d1b5609981310cf51b4621282b68d9f05742cb454d8aa2153411846cd8162031405746cb8162036405746c98aa61fac3db41ab835606bc26e46c788d6139426544598a461162362c2490812187c2c946b18a921742356c4770b561aae2d288ed0b410b4608a80390b910b3e16782d08d5321ac05e83550312107c46182f28d3300cc04980db005d1a5e05c80f28d2b21b41d9813107391a4e0bf81748d23044408a840e8d1f037c1bb468d86aa02f4345c0eb114a03b2344c0f50d0f044408a82448d0701bc11c468182ba12b233fc039022a03c233ec4a708c50a96152871310d119ee0e981d5045d16c621885b1081119e60ef81db0efd19de5f98bf504d22f645dd8bc48ceb054409b4673989e31821fccc41182a0fe232dcbeb17fd17fe5e08bda8beb2f045ea45f397362eba2f6c007170917865b78b848a5f2dbc5c543f787ee14ba2e7cad515cd14f656a8aec88f711ec5604533955a2b02298caad158d0ffe1ff8a9c87730ee453c452594be29e21ebca5f14e50d46178853d17390bc60038531170d001e178835107ae001c59c42f185e22dc21a8c52506a217d457f45258a4217cc57445218a3217b456b451988f61784561447b88f6173c557447b87fe14cc54f43ff87d6148454443eb87720fac53a43b9876a0ee453043d58e1a095423d42bb90ca15442f484a90b89059e427851882cb059c0b241a9857606a203ec2bb00f90afe15f85fe85ff0afc4f982ff0a4a281a1dac2bf07aa0ffc4fa427d84fa0ed22fdc27d0bf517de2fb85fa8c8731b463f464198d631fa31fcc6d18f918f66358c7c8c77312462e46399892316a31bcc0b07f918d65f18bf88c672f845fc463197c62fda316cbe117ed18ae5db8bce8c472ee45e6461997222e9a30acb93174d184e5c98ba88c230fc45bd42eb95e60baa306caf505d5182e5668ae08c0b2a9455c4603954e2aea005c00b152918060058a928bff27cc1ea42bf8bfe0afc4e545ff938e277a1beccd306f90fd6668837c87d3334c66b43d399a2335a171c2e314f90cf61718a7a80170b8c0058a7e85d30cf453142e38bfe0f4c1fa83e905d20b8c51645ff867a299a2fec33d14c90df666a837c850f331c14343b5996e0ed22fdccb50769153e659854e8bf332c42a7427d991a09f22fbcc8b04f9145e64485168a4f321c28b4501990614021fecc1d07f90fee60d83fa88df30642378527184d11be2378c348a7b2e0c298c2f116d90fc659f83f087df2cf41f743d996760f62297cb3707ad0bc6003852f0a622cd41788b448a6314c45a9452f8a5e2d82175cb0505d50ef658183bc86d32c041b443f795fa0d42003c5f507ee001c57d853d1615001e0038b188beb2b942f9cad30bdb2afc2f0caab0b9f2a6c299ca850a4329c41f5c3b914b90f5650282fe8773149429083eb07aa289450183b88a431484528452593e20ffe4e389da85b3) (ReplayFast.packedGroup 6 0x14565c785148e972b7434985450e9523461e18138919f1f4c3a1824e919b10d445743af875e0a8a182c30518bd1d363958c5f0a622b64575836916e62e245cf8bb3178a2f645f7885b07f6319c32185330b9e0b642f085f30bea0fe462a8c6318f6149c13e82870e9a117c2a78501119731dc6268672919331bc463cc710f4222ca460cb95172e05b43b448bf82ba131a45ec005049122e603d82fc89832e542608b968f3714a428445798af21e6a3dfc36f065a1efa45bc73d0f6d22d61b588668e572be40ae8af685c71cac17188a914ed0b8e1718a8e91532a045418a6f115229b2459cc6f0e3e31c21b7c36f0fc2219a457c4a30da122b62f188649157178c2b948a190ce066412f80990405021609c80850275226e43288998aa615ca44bc03d02b203d22aac8650bc615541bb4895894e12a41184893822e044c43b489188d2118a446c2b11021222652d852515162a343a98a6d07ad20460dd8810907f20fc2c34887908a0f343bf44b390c60aac25944e590c610f427248858c8e219a441c5e5093a1372358c5e5093a1ac22e8c2bd0bca12742e8488197de2fc42a08bd10be90116022886090ff14ac3f1877e90fb0a7443b4811852e0a32272c8630bde0bba235c46b09ca1332402c3c70ae11ff6567814d15a11fee2f283768c7721b41d9839c8c17182c55e8ac88c73067415882568ae321b42b788f90ae1127e43089ed093e05ba1fec3fd0c750f661fe863886d30da41ec433d867a2a3a395c2e3152118ee3fe863a87f71ff462c43f187f62fac60243ef87de1cac1f88b7c8feb0fbc5bc446f87de2dda1fdc46f10090dce60483fa86df1f8c1b9886286db0db443387f506dd1b163628866833f071c0cf468390d20f0c34147f98c8a1fe239dc2b103760a2a366c64d0e751a9e06c86cc8d4b193c3fd42238d4a088c35386f88e3f0c9c40840098e3e002236bc6d710c914961fb852490f7179443248758562068c12e4873817a04da438c24b046121be60383fa90bf1d0c39e839c8ff710d43fd4557886a155a2fec2d305aa08ba21fc5fd0c71087e10d821f10ed0ffe1f583ff09161d4c5364045808a10fc431485d97de216e4028c0308dd216642a837690af132c46984cc90ab16042bf823080b313b4430405380a60162429c5e510c12146432815d07a30f4447b8594843f2e5410f8b9684372e5c5ca821b0d4714ec433465b972a22fc5cb421f8d46087c43343f98cb60fe232ac655172d213e6318c4d18a5016602c813a909b21942ee85d30b2d212e2ad87410f6d212632387d30f81192e07a888d01e515ce432837711d215ca194c7e10651073e0e7864b10cd211e04c824480ab04e402a813e90672af42a28ac515b11eae3088aef0c320ef423883ef0c5a2ddc2fe8b8d0c722e8c31e8bb50bee2f241438bdd0f562fcc22f8c070bf20fec414c5270e031ff4380482598f2149a28ac5150fc914fe5678ad10a7e16fc43c451f90d60f0c0c3851e8d272b7c55e8ac486470674349431f8eb61ce4124412d98de31c418f8322825704ac096887690230c94122879f1021208e3fe8c56904322bc11e481f8b0620ec407481b84b622d412c47478c4e1d1a40cc5e50b35205e2ea846d098d2056001826f048920460018248901b189c2dd480b81621ec60ac8138843b087443b44438fa21f0a0b9c17303ba110a2bac8390ae91dae38c828c82532a045418129025e0912278c4e509e11d9609c8079027911860548244888321b41d88460808b011422088668e2f0edc11c46f984a609222e2c7d7117a1712300c70d0e2e21e22a5c18b0c0216ea1e2c86b0a961d92174c54b0f620f145d28bb5173e1daa05fc0bf14de218c52d875305d229dc54545ad8a961ec41e285ac8c6f152c37c45fd8f6218da1fcc3c50f620fe2280c54b0a0111be3d8846e87ef02fc2fe42d98e560fda003c0bf0e560b640038b8a87b31cac1ec4521817e0b642908aec87df1cac1f746118e56184219ec0bf0679202605f82e887730b6405f83b885c702fc17142f1817e1cac16c82f08bdb0b6405f872b0bd911ee05f82d908f5146605f82d90a310d4616c80bf0e560d445d7480785b202fc2908ae687ff02fc16c83fe87d702fc16c83ea876b02fc16c83b482df02fc16c816e8c0b002c30246038016180a2fbc54b0bed09f62a5827c8bf7152c2fd45178a96145a293c54b0a4d18ee1e2863a8c730f1431c43fb8f620fea1fec7b1181a0ff2402c3c518891ff61e28c468c2f128425182308317185c0c588688bd3219415d85e90aa608c42538376805303b401480f28a6f14dc43245578936155c15b47fb8936155c36847f98c4a1cca3fbc6bd0d7e08c23f8c26b0fd7025412247e9807605643464271959e0544568426b84d609c443b41c18382071411747e790da160c41d8574879f160c1e745c585360a2211fc869053608fa276ca0109da27fa24fc9c3093e271217fc869177a09a417f420d90ca160c43284ad0bca23bc2e2420b8416083443b475d87861d723f2cb8110ce2e8c5d287dd84222e243edcb6b16e51f5e14d828a8fab0f143d88c4d10d62e044338b7517122e945da8bc917ba2fcc60383fb188e315c3e58c53188a11bc6018bef17b22f145d987cd973e2e841088b6b0bc11f2e2a58c690ebe190c2fd85270f930a1c2fc845f0f551f162ce88f50b35))) (q (q (ReplayFast.packedGroup 6 0x1be638486f891af2e7c4968bc4842f2e5410b8b9689671c8c49641d790da1cf443188d703ae20e429584fb088e16240b884b292a700d42e4420990ce0664104820289fb11a44ec83b507ae122c22b84cd0baa2aa4403853313fe173c27e89518dea001418f494f957a276443089ed0b2213b440385cf0a8a2aa24a6cbd115921d2c57783bd08de2b1456c8615171a2bac5d18369124e2dcc315894b97120ba24a4cab31065020604085fa928f16144a2c8651133178c44c491186d22acc5758833957a20cc562891092872f445e581f292832bac1b4406590d624ec1d982f30bf6066403282448bf7097c02884608b23276443089ed09da11ea0f9cbdd0c6a19dc21f886f0c7a208c6338c790a4e17ea066cbdd10b618d433b886f07fa1eaa056c1f304be03340564073826224fa032c06500e6164249fc133072624f411744678e861cf4233493d833a05d2056c0ad10ed16ee135807304b903361e480cd04bd09562ea8254875300d40f1893b040609340d285bb05790e861e483a907410ebe0ad83ae927721ac1d980bd06aa17f412749398792014249bc743110321ac1aa87c88dfb18f441186fd0c6d2076054825c8f031f4c3e4451d864a0c9c12245118812144221bc86d0bfa18ea19ccbc717b2220419c8bee856f22541188437056d110e39e84428a1b1cfc3fc44438a92110a284c50d0a3a14222bcc5230f421e02153c81d0af1057e0af82a7075d24d649185f49267193c224493184222daa3e4c7c910d524be10f89238bc217ca48ec6091019245e26189169227011401748ff85c213ea228c44708a123e600284f0815f02d405748e589ce172a221c64708851ac62c186b09147228c43544818b021202465c4f705b20ffc29985ce81fb00d43c180fd01e11206240889091570ae40d0456d82ba15b2442c49d10c1145e28b85fa90af06bc12447cd84ea0914137cbe504de2f9a3c8c1310d991c8e5c0886716ea2e243e645878e46161a0d0c7910341055e0ab81a090630944343481597ca2f9c13a88150975209e23484508fab05742eb891283a30744435477f82d605a427884e111b61e4237acacf11fa2b42368c52304911b3605880ae8d73210c19445118dd6109c288461f90ae133421580ec8bf3187c12445ed8d72189c36645db8bda17ca236c7990f3a21e2201c77f046107460e88864877f219c20188db0b250d9621b86d0867309a45dd433398be318c465432d8bf2117a0e8c1d1093a218212ac46d0bb6247407641d18dea0dbc49186bf0d7a0af43ea82550fa2175c0e888630e7a0d9c44287c284ab1bd449186bd0d7e0af43ea88e5017a0cb419c80f306660efc1d983bb11560dbc39e836506ce224c27d886704aa20c441386470f861f3c3e388f90b2922ae4558862866702f41968333049d23e62e9887891cb05742ca47d58b061bd2311cbab11fe188a380cbab11fe1c023d5c8ff0f551d3647f8bab0e990ffe47c88e507fd0f1647f83c48f9723fc3e542e9975623fc174472b91fe2eac3ea45ad91fe16b231bc8ff0c6d17ce5d585f2800f23e4472872b000d148647288f90a4118ae5d5862a88e32eac23843b991ca0ee2178c8e511f20bc22f6c8e511f217b223dc8e511f211ea28cc8e511f21462403c8e511f2201a0b7c8e502dd122e47c848a8c0b23e4302400b91f2002c5528aba850f23fc143445f91fe117a496cbab176524ae47c8aa2925323e4550492797562ed2492c29310ee0ab414649238dea02f449185830de9248e199832d0e7a093c490c3c7076615ba48fc155022603ca48ec7110856131a30fc8670c3e1b1446d8402923721842f284f11233122426e477f891a14a43bf491790ce1c8421b83f28deb0ccc19686f4874f21b41d383c907451bd643687c88b5316a437a40b3816602ba3e4c0bd0766093a1a8c8f91756239417885f312020d422fdc8ff0bf61f22489c0b70c9601fc09f491195b62aa4299490f829221da216c42d084514f629e836892131cf42b5490581860c4a054c0a901060912481c0bd11a124065bf865b170123fe66088451985180e47c8aa30c051a4e5658692899f21b439e858a8583132c46a84ce83070b040c189070cdd23f60a8814d048923ee1e6884510fd15662ac80df10c523e654b858515311c1e43683b1073916162c28864888321b41f284408cb3196431d439b90da1c1c1cd48a385fa228c17c48f79046319a47ac5530ac123ce2e782d891e321ac0c483b105f923be207824291d70ecc09f48e9859a0ecc39b48e7817203c21f5c8e510c227b427683ea876b0ed4472c9c305522712471c46f1719238643788288e6f21ac1a3873690fb193432782308e0f23141d046e5859a18ea32cc58510c90ed61da816f09da27ba32bc6570cb2131a284c55b0a1117be2f786e485270a4c43e46f984de1c1c37c48df86d22b645754223972a088c5cb48dd90b6314a46cc2ff10b508e611c805704810da6395836885b31cac16c43bd8e560ef2306c72b0c190bae39582ea85e31cac17845ed8e5617b21a8c72b06a1230e43583c3017a0bcc461824e91af20e443f46f98df209120cbc19702e9234e39e87e10f811eae1fd83c518a631321d6c3ad05451c063958ab70c162b24175874b0f55014612f805104ad188e5b98b8f0a2a184c5da8623179218b45ee843f17e618f443787010c6d) (ReplayFast.packedGroup 6 0x9ac0ce825b045e013c09886cb0702050a153c0f5004a2194433888f0d32193415e8255049a01cc012803710ce0ac444788a10d32056414482a7070224f4195822e854f21ac2fe841b05ee0a9c2a343378abe123412a846686570304365428990ce0914035828902860ecc4354289809e016c40d4255849a07c42968845057e21820f8c389070e24f4365822e82cf0afc430412b86de218c2a988f50e861cfc3a087c90fa61eec43e8861112a160429b4101926e23d443187e910d502ae098893e810b1a1c49c8892810300f401d866880cb093c1798387010101765f28be70f9a09cc136812a804b219402e8065010a00943a1873d0425009643280250a1a21841b781b9057a157a02ec86d0e7a15aa023cc4d0fca249c5e48bd117ba18d421f8c5f0e461cac4968be517ce09d44a1870911910096432886b076602f41b7886101562194430849d10ce0ac4042806510d60ecc05e82d5004a07d439882570266011c1cd82a70d0204e2012c86500ba0194435886106de021443382b10506009443288610c9e193442a85e503720af42b940258f821f4c24e83b3017a179408082b1017a161409985fd004a008c36780ec82030e6c2c186810d1e0caa055c55f08e6256a042c86510d60214055881d10c102ae32383b3017a0dbc3e087d30f920bcc1c688610a1a191c42283b3017a12742f281b9057a0d9442a82310ada14a43cd87870b36168c3d084770b1e015438f408590ca0174032886b07660dbc6408867010a073c0e681bb03ea07c45b58b9501561f4c3e087430e7a217c34a87a8815731341e48101076602f43e482f3071e0e342fe8caf14b620241718603125627641da888912522adc3058abd15921d2c306861117021864433835f05621d4c5fd8bd110c20fac2458ab310662bc41de846f171a2e8c493862b0156041c5718a6f15d6253c1b482d90e46178449685f3075102ae5c6849d076602f43888bfb18be2f4448f80ab0cc60cda055c28904aa05740ad86c715c621dc2dd8aeb01560a441b48be51776231c311408590ce2194032886b076602143a1873d10be24f434a81330c5d021652d880905c6180c49589d9076a22244948ab70c162af4564874b0c1a0174432806510d604041e4886706be0ac4146808503da0a4c0aa868c810b2dac308828305522e0462683b3017a1c443a98bfb18be2f441b78c8110c20fac2458ab310662bc41de846f171a184c0b387c10fa61f24179838f071a32bc5718aeb06d22dcc3f28b89124e18ac19b8107004a29bc024894f05b21c8c2f0892d179616b45ee8c710c6a19dc3d0879f087e21bc27887ab0ace216c09c80850672056c27e48918c8e0af43dd45118e22144240ec50d0e82185c32381b9091a0af41b247a982661cc212ac02904aa04e402a813f008e2072331cae317122bac1b48b728c5f08bc430824b0372123227ec21f0be50cde15483b3017a1c4462f8bd1123e0cac0ae815b0d8e087c1748485084e2392195c2a901da095409c8023009217f20dcc581104d059e2f288450c9a193c42a882710fa0af420185290f3606942d181eb0b1e06e419b832b02ce18ba239c64d0c9e0af442a882687532f2c19c8bdd10b618d433b843f10de1eaa1cac51d18e109fe2c18572827b04ec44e813c80cb2194032886d0e7a15aa0d3c0350d1906060d281a680cb0dbc43580bd0766019432380fd00ca2194286855d057a2154413886081fb157c056c8cf0f7501961b7886510d60ecc05e80fd10ca1574032873f091a2154413886080cb0dbc5fd886500ba034c0c0855d0ab221ac4ab8a6f00ca2dac056864d10aa21942ad887d104e2182056cb8115c627641da888912521d4c52d83d709162acc4198aeb06d22dcc5c4880905c6180c4958ab70c160bac55e8ac90e962bbc1de83ef0fea2e3430987e5124e18ac433835f05620ecc05e83dd01a62fec5e8836f19021f044ad8c4d0fa60e5448f82f3195e02b45ca8b9f125a2f2c5ee86350cee10fc43788230f96314c42d83390be617844a782d881fb157c39f8741119e1eec327887d10aa209c43040658aba156c2ac886706be223c15880bd07ba034c1aa81bb123e0824032864d10aa1c44326887d0cbe185c2348891098e11d40ae825b0c9609ac34340658ab202f41aa891f05a2219c0dd835f111e0ac41d983dd01a60dbc3e0895b05e6198c1c980ad075207bc2e4827f022203f403241818aba156c2ac8a5b10120b8c301892b13b20ed44448929156e182c57182eb157a2b243a58aef077a0fbc3a9895714de0f5c2458ab310662bac1b487f517022e3430987e5124e18ac433886b076602f438883dd18be32041c5838907920e1c6578181076602f41aa824e83032dac5b98b89117e1cfc3d487b3091a313417b88550c2e11a4413889113de11cc0c08943125a2e7c0b687110ea6296c3918b9f05b2086c10f84fd1126055421586d8917f02f44ad855d0ab6193443e8855104e21820c0cc71090a1e840c084270e3e22fc02a495b8f821f4c1274959891614ca02ec95910c9009602e85fd0e62009414144ab8bc6154c2b9857f0b021234255495986de075c43189578bc6154c2b085730e861d042c087c910fa22de3e987ba8df32f945f382750df1075e43185e30aa621b40eb88b69213242443644878a461e84243477f88ee1dfa4aac54f08bd)) (q (ReplayFast.packedGroup 6 0x652280cc5518c631ec293827d050e0df44aa850118ea31dc18e8c4b0ce520662448c7883e71efc0f9480797be2fca3d1c7a300f9201642085868ff714bc03e85670a762e042f0445f98ea117a3bfcaa9157a0b6236fc8410dbd12860b888548903128424046b1959e2b440a9890e8c1b0ac4141457b8efe2182228c11f020a1142284c5d70d61126e3a0857b0a110d96324849b06c90fbe30683ee85d70bac1f746118c1a18421f4c2eb0c210a1e14383e887a70a1c1e9462b924e18aa3dfc92717951ea64938bc8867b0cf449542e385c624aa1decaf107791e6e54689288e03002c380402b853600aa0d0c1a110c115562aa886483ef07dc432426b84d621921d0c3a110d90406080886c854f0a9c43244438fc2110a3c1c5511199180e44188608a3f007c00e851e8a97047c090854a8a9f0b1406e834706c50d5e2a7886482c30f740b043018602317a14ec3570539060e0bd8182867323a443542c98fa61efa0cfc2c9033d0bfe19c82fe8153016c05440cb891a180a064c0c901960be617c886a8e930af443e87ba8e6714a435c472b8266019c09c472385361bba2e1c8530b2d06564328025032a1284251848d0c060dbc2ad855e81fb170c07e446d88da31c235cc48310311ad62f085f3178d17b61d9839c832b2194012836f032a17b432786b50902123235ac64d0abe120415e45ed90d602f41d980fd0aba17b4240848c8bdb21ac05e83b301fa157442584810c05065643684db0e7a17b42c682bd0abd05d60ca81748b9f2e545cb816d0b9e31e2334c5290d71198e1ca8c788c73036c06c822e85b3201c16c4395872a31ba317c79918e1148656c853c86d314841b44627876617f41ce462390ce18a448b450b8766142a301c87d123a08c22efc5fd0f91173e35a84888a63122c29845bb8a4e117a2d6c8430c4e1cfc43f45a581e6222c078458f82ba1b6205fc0bf125115c644489288acf2e84496454f893a1794153402d805a097a26cc1c10f05133627884d90999117e13e8501050e153c1f4845f06f90bf643582fd113e0bda1d5c5df0b2d0a86398877682c30d4c1d582a102c20a8a2b1c2d50bfa1cc434c4555912a1fea29bc55b057a21f43994519891a157a195c647039e0caa289c84510720e6a286c53b129913f612988c084af16942d18475108a095a1adc35b05b112266378c71090a0c9c192851288e71b6443543ff93b2296c43089ed09da0ffa233c32505f9114e1fd8c66871b12744304383896e22aa1adc9590b9d0be617c88c505e50c0e4318a6f0ea61462032ca5b10c629bc3a9806483eb2e2403e41678f761f4c095407390a6059a012c07306de009439e855e8373191c0e7877710cd059e1548376804b0094432807310d602f40b3836f0aa6218c1b588670c8e1cf40dc416790d60dbc3a182c702ce157c424855303e909ce1cb8383027106e61ad838c80e700944368273073e2194436836f0372156443580bd076603f43238072837321b4069802510ca09cc1e6836f10d602f41d983dd0b8e161409582f70fa60d541818319062e251c431836b10ce191c3dd855d08a6218438885e5093a06e43678419085603d2229c68711260ab402843af8d0e1b62139c2c710d509b65f28be704da09cc43b43a990ce2dfc29d894a873f21b41e6821281af053406b438f8e92111c41382e0871b20144ad43818556157a1adc7810f810d6657783bc866f01b42b1432b88a60a0a180c3050616228a153c5770baa165a0d0c1a109e2122214ec3dd053a0eba0dcc1b905130af4135c8550bca15ca12ac0bd11d507de2f188550ae507d645a8862805b0144016884683e32a2c494418f855a097a0b3c743060215c41e382f2825721ac16387c882030edc1cf407d973e24b2012c02510da1cf42b58864804b2194012886b06de191c05e83b30a1a03f415e81b910c101961eb848a805701bc2b1402590ca00941b7886700561564039812b10d602f41d980fc8057219c432802506de00ac0fa81f700fa0dbc01581cf10d60ecc05e80fd06de00940ac886510ce00ac0e7886b017a07341d981f703ea15740e3806506de073c43583b307120e1c4ad8845091a093439880af0a5a059a032c0650fa61f0407d846680fb073c43583b3039a071c03e886b076602f44ad8101012217f2095c1cf0eed01ce2ac88670abe1d0c39f87410f921f4c3dd864f039e21f4126893d00e61cfc06d88630256251c233407380e608bc23380d910c604ae42a85e30a5621142aa818f0b3501f63a1873d10be1a5403e410190d602f41d9807510c605643e0895b0fa617f4262802905e604cc03380610bf604e40a1847510c215dc2d7884510f6168207dc13100fb04cc11740658052019407940758aa602b447a402b90ce00943bb836f005621ac05e83b301fa0dbc432802b10d602f443380250256223c34c8073056205642ae807506de21ac1d980bd070e0954246895a80eb119c45087c10fa6131401482888057219c01288650256223c34c807306de193c19b864d120e219c01288650256223c34c83dd05620d7c0808159057a093412a88a101f602f405b80b1045e18e40ce805104061a1c122802b01de0d641ad807d00e903ee43382b1004a2194095888f0d32193415e824d07ba0564153886706be223c069815901f60444089811503e22284122806b00a2) (ReplayFast.packedGroup 6 0x1eac411885b18ce2fbc3218bd90c6e2f145e38c79177617cc63886d30bc21e7c374888883b71adc35d87c90e860af43db40cd8ea6296c4ec83b50a4a07c455e880905c62adc564874b10d62b8c1ac846f06de2fec3a180bd06d6050c6578c8117a2069c0eb8aa9110a218427689ed07fe25244a08b730a2a0334537878301fe22d442a81db11f503361da852503e220241718ab715921d2c1ac846f0016182c3088b8f0c2618ac62f8c4d10d60b6429782f1019a2e043ad873904e2196c0f6c8b305d1075e44282a6834f1794430419b82ce03f41b788650b9e074421a8143110a21842f2819a827321ac05e83b30d1a07b401a86ef027224ea0cdc1bb06e20d7c43582b1051a066c0f6868c833705740aa8597052616141d040fd97f6219c1b788650b9e074421a8143195e21ac0308167034e03f403081a710ca173c0e8843510d604ac3e480bd05f2219c1b782b70a9a095c43540fd955204ac3e48301076602f43a182f903ae16140cd857f01fa0e6c42284b710c22b8c2c7875314b627641da852503e22ac455e880905c62adc564874b0016182c5b586110e22219c29d8c4d1902141436384c909dd075e433836f028632bc4ec81d70d6e1aec33487bc83af0dbc3e087c70f9e21ac05e88670a762dfc3a98a5b076a14940f88abd10120b8c55b8ac90e96002c3058b6b0c2218646268c8117a2141407f8065129214cc1de846f171a2e8c31581d7078a1d6c39c840d0e4a1c7429f43c596d614f45b983c515c623ca277c31f090a0db2264c42709ce13220ebc62b16fe2dac3a98a5b076a14940f88abd10120b8c55b8ac90e960ef42378b8d189a21ac4f78ae3128213bc0eb875b020f1ce413888b281ff041c07f85e30aa615b40794505957a1d4c52d83b50a4a07c45bf880905c62adc564874b0016182c5b586110c32219c626886b190212744f78ae306b211bc5c68ba30c5613bc3ad873904e222cc0eb894112921b2403244ef97a22af45588ac514b620241718ab715921d2c005860b16d6184456c836d128231c45b987a10f3e232c1e241d797a2075a0d3c1a710c10ade2518852834f219c21a81d10b9e0dbc43281a7033615fc44087430f82199433083bf03b60af415b41a780c20dbc432849d0bca173c0e8843510d6059c0d3849d0e220dbc40b86650f821d0c3e441a791020ecc05e87430f8219841df81db034e15b434681d903da00d449d8285027304cc09c41a790d60af412686cf034e24ea254c055048904e6024813889371ccc4304459893a0a9a211c48d0eda1dc415f41438d7e1af415e856680c3018409585ce80c3059c2e782cb06de21942e7843510c217942bb80610d6e1aec2418843057a16843e28529080a21f444a842d0b52188422c406186de21942bb85cf03a210d443085e510d6059c0dc81590fd21f241d980bd05aa0b4c17986e304ae223c2b1813300ce144c030842302850b2e43581590f920ecc05e872b0bfa036c165445990d61f2405e87430a0a0be2211c4750b5e168212bc7430f821f1c3e788610bca15dc356886702f6116424d840d0e061024392871d11b60efc2fc85a7034a076c15e8423046214a412b449b8e8615dc24d85230e4e1e8428987850266076c43885fc88b3219c2bb85e5095212343e087cf0f8e1164392871d09aa169c35544598bca15dc3568679081a134c24d842103b622520bdc86710c21ab40c8819308b219e420487250e3a236c2fc84e109de05ec37587cf0f8e169c43c882d0b41151635f86bd057a151233cc4590819188e24185a08b9f219443684351216133e43685831072133a2c7c6230a99159e40087b68a9b1adc35d88430c52100a2a2c8010abd143600d8019003a1d42250cba30c5511ee4ec886113da1644276843d91e615143bf42f198be10f2066c35105e2159c06643a996ea14545c4862b075207ca1e2cb6b0ff605c43df82ff17ba216c31a867718a610fc4378823078910f63fd85e10f7e2f7431a8677087e21bc3d5882310b6319c17f86430be6173c31b443583a2065220dc86d058e0f3420d43618efe11ec1b043a98a7601f21b0c54511e50bbe2448485022a00e42c786c683af219c5b5853b16e62e8c31583a882cf218c45181670fe60d8421a833510ca178c2a981d705de10f43db87bb0e861e0221ec1dd094102b605687b6886b228c1b0858510c6059c3f9852b10ca160c435839b108a19e442a843510c10db65bf8867157a2dac286436190c62264432430b838e24f20b8c86716fe14ec49141679146218c1b688650bc622fc18583610aa60f940b381dd10aa05c4382436190c62264432430b86c222fc1e6830b04250e0630b82a686c3228c45f886310ca0db440186bf0d7a20042a6838106c2219c21e8860917f21b443188650b06178c44d44ff91820944260443d90c610f427f8554916b16141cd886a91570bfc46e473b853e1cea451c1d10329227632385108f4f05643d34889863e23ca1bec0030de90a1e143837c8d8b000c05444d788fa135a21dc43b115d103643384090d8a10cc206437397de0dca441c2ff06e521fe3fa8b8c89fb13f4260443590c6178c2a8843505dd21ee47e813687eb2e044338b750ff62e245b5821100f903363df82ff01990f4e1e983f4905f20bc2d048538e22109440b484182de0f5a419cb8d103b2e8c3d44673866a)))) (q (q (q (ReplayFast.packedGroup 6 0x197422b815d01da131401a824501560152064c02507ca018400381dd06de2194327802b10aa04742aa8860815b001c323886680eb0d5c43040478bbe21aa015c2bd0a31001e089836f10ca01840b3802b06ce0dac42580c915c62fec52d880905c6002c5548ab50c162af45648143195e317c640875310d631341d980bd00ea02b453780df0aba29dc20281f117a21d2c1ac83ef000e1f4c1aa87c116d61d0c0ef848d08de0bf442a8191031a064c0238ae3157a2aa43a9836f06ce1f041b5886b017a0ecc6268143195e317c640815910c214342f2819514b620241718ab5159229bc53b81f10e960d645b5846f0016182c1f789ed02de01944a4853312822dcc28a8b8f0c2618ac0f987fb11e61d6c39c84c100fa2e2407f8b80808f276438883b500ca2524299894116e614545c786130c5606040f987fb11e61d6c39c84c1113a1e8a003cabd14b620240648aa902ce1d4c012811306de00ac432836710d602f41d9807514de29dc0f8806110962b8c056855d080a0ac406f8bfb028632bc3e482cb05e60e1c4ec83b500ca25244a08861093a13b452d880905c62ad4564875314ee07c43a583590fea2764005860b07de2f44626886b06d6317c1b38c8113da11ec5ba8515171e184c315810716ea13b438889d917a221ac05e8c4d06d6317c1b38c810ea6296c108867f000e07e41fa804703e62eec09682ee820f2dac3fd87bf03e62f7463886350cee1e8421f886f10461f2c629885b05fe041c1a8418198e21d843b1859f0b36170416084c7035e109c242412d8da61ba2003cbd100a217ec1ca87fd03e6001c03e40c986ae2182031c8f300fa086c358402b96fe219c29d81670ea6296c01589d9076a14940f88abd10120b8c55b8ac90e96002c305836f10ca0094089833501921f4c3dd855300ca25241de83ef0c32018442481df057a2b8c4a087f5171a2e8c31581b30aba10145e88bfb032221545378743028632bc640886b189a22041d98b6b05fa2dcc1828b8900fa1efc0f98bdd18e218d433b843f10de1e7c3d087610ec6018c27b8511057e167c4f785ab0efd03260b3875314b600ac4ec83b50a4a07c455e880905c62adc564874b0016182c433853b06de21940898061004a0cd40a18caf19022dfc069886b189a1f240958301076602f43a1838705a60bcc05680c911ea2fec42580df0aba0dd4537806507ba101448f837912922b8c5e881a9077a25041f787f50c32218423d85e5093a0ea42bd8c71025a1e84192871f055a060402840cd8e861eda015c16706de2194012806102260cd401587d310ce21243a18143195e21ac6268881113e0ecc17e8b7f10ce14ec3a98a5b10120dbc3dd855314de29dc0f88abd05c62adc564874b0016182c571835907de18645b5846f171a2e8c315830502b2037c28681b30aba10145e881df057a06445fd88551902069c1b780cc834f2aa45588ac5032a07cc03e8b8916e6250456c875b0e7222720cacc71072a1d843b1832500d621ec2cf406390d631341aa882316d61f2c0b888aa805721ac0ac88670a760dbc432811300c2009419a8143195e32045bf81670ea62af452d880905c61fa41d980bd16d602b406f85530ab61574262850d01da29bc202803314ee2f445fd81f10f9a00ac5718bbb189a1f2418083930bfa1c040488063072905ee3c488ed0f09044e030886d1216133c43240618ce600964328061004a044c21a86bb0d6e0af4327848d059104e64218732822700940e880610fa60dbc43287c1032a1cfc35d82bd0f7503f62378832804b21ac1b788650b9e074401280fd02ce1d4c0308bd106d6044c1aa854506562b8c5b58a5b10120b8c00581b913b20ed429281f1156e182c55e8ac90e9618445fd82a90c8e2e046578c8110c20ffc2f28949077a11bc5c68613054e25045548b730fca14cc3158c4d1712317c17888f30eb61ce413884c103d9044e0b380fd06d60dc42e781d1004a2f4403087d319020dbc432875314b6050c3e08caf0e86077c3a0886b189a0d5444f8353074e2dac5fd830b05620ecc31d86590d2a084c17e8ae302661cc411781a7108a0a84306828d0496036c24f802305521c64430848d0a4a0e042cb8423031a07c4554815d0af21ba407a80ff0976044c5c0821f04ad03f643386470b9e074401280610fa60dbc43281430f821d0c07e83cd042503fe2bd889c81fb0744012836f00c21f4c43287c103be1d0c2e78143195e219c64081670ea6317c435835517f6084c4228ae3112204145b58c4d10ce296c40482e3001621844f680cd057e108c0b78aa90a561d8c1df8525156a019463886a10d3607c43058ab3063e0fa41b640cd8aee21842f2817a80c310d443280cd03ba018435d819a80c3059c3a98a5b00c227641da852503e22af440482e3156e2b243a585cf10d62b8c1ac80cd086a0ffc4a489410fea0dbc43281d1017a320409580fd034e075c5e888850016182c1f78bfb03ba31342a286470c9e32bc5c08855171a03fc2cb86130fca29bc0ae862b08f604e45ba8b6b05e1066e421864f10fa215424d40fd8c8e219a066c16700c210d40e885cf06de219407e819b16d61f240ed80cc84af2af452d880905c62adc564874b06b211bc5c68ba30016182c30886150c5618b421f871118be21841ff89490a6625045b98b8900fa1efc5ee8bf310de) (ReplayFast.packedGroup 6 0x19ec29c4135959e09c409a86888a0329dc0f844d790c2225426b823089ef2b8c48841fb90ce007c01081fa89df072c275c73d11e9137643285e50b2d07d64338b7f0a7607d218fc04f00b6096a0fdc2b1063d0506091814082af01140e781a305620dac34281fa828305040ab41af94de218c52d81ae89b7211429682be881b219c323840c80f301e403f80f282ef05dc2c944cb9086100e1ae8402898f219c5c088c10c3112ee43084eb0e361372222c83d0bd61f7c2c341af8ea606ba173cc6f11920b9c02a44298852111218fc86703760c7a255c5530fc61eda20bc711082d12963a286250a95127e1d883a486cb15741b2447f8d8611fa24dc5830d7112560c48534891705fc185447385621daa0bac17902e9119e2dc86e0885f23e4122419782f2065a207c427085609244188472817321ac1d8851d081e10bc05c8244881f21ac0c38466859321942a484a481c729bc19e80e3156e1a4c559820d00c902d613182c9081d005e05a801701f60ecc02a43a5879a0e92240c5e310b111b643582c70dee0bea1bac73f06e9043e07185430ae10436431810d111e043a1d1c86d07c20e8a22cc439103d001612480050d0d115e20482c285eb219c35082f488ab1cf4227c7e10f6d10ee08d8105086b1cf43f0872e884716142be83da85b321ac12282df05b1107e296859a882b15642a986d90d22218a1ffc42b03d219ba170c2e105410fd612e84750bca1072186c7ed06190b5e43682d707ca0e7a186c72506190b0e161867087b705643ae43d5817204442d243d190da10e426d436381ba0d8a09dc3c3027506c62f6886c835b06c40d6859c867b0cf454082e31012296c4538a82833719340cd421d8baa08721e2c4ab10c90eee2c185d087531ca43c742cb823a0b2a0b6c16d10cd059e0b38864874f189c43642c18552170a153c105058108b6153886883b708b40ed41d18baa0742076c5d701d902ae16d80aa8703154421d4379889e21b210cc50104310dd635b891c86e321b42c5890d0add0db61e8886486d30734389412d8b7a04b2030c6bd00c10d7e2f8880486bb1aec24040ad815a15c21a4c01d003204a219ac7d90db50b46265815d0c3d081617d82d101e5009e102802703f50cce43580bd06aa107a18fc4010407219c101888f04090c1637f871b07a90c060c582fc85e331d4656851685df0b3437342e98d421152148c2990522224a16cc18705f90ad61f182b5051908762eb87d504390b46014877484ff09fc43242a387be0a8a165c51b06b904ee036813a859323f405b81368587235433642c18c9e0af445742b788b22192157c159017a1e9c45280ea80af015c3dd42a780da099c11e42a18a921cd2147c3c7076e162a12bc1a50c520962115c86b048a061420a421d85a2091210dc155027d086662f8c5518c60ccc63d85ba80af24543dc404d80ae013412d421790d2208411d40e387ee218c5378a7701c508265588acb0e9507e6154828283e71f4c3e880f283db0ac40f5c1a300a1050e1dd814283bf21b41d982c7073906562368c6e80cf019c0ca41dd90d60b1416f873683b716cc2d8417196d605c20ebc5d5078601b40e8c15d10e5072643685830ae903b60ae80bd01d906f612d82b907e506e6207869111cd06ce32387d3068e234a0d7c3b507ee29dc0f883d7091625245548abd06d106a62c286d6834f0ac402085fa81a71abc0694195817a1ec20c9c2210ed1032e20280ca832322e4127408f83fe023c0fd418380d619d20a9c4710c5902be1ed80ae82932b3c56881530dea052410c821c83031b8c142416d80fa0fd410b816d0dea23ca0b9c49514dd028e42a86b8813f028c04f813682cf175c30b859482bf0abc161414b80f604da0a1c1370227053c0a5824481ff04c435340e38ea607c2069c6b310f103260988133039102be1a4815e815b14940f887590f3502ae0718131018a02ba03ac62f18dd018e158828e80c31d143fc400790ca0184003886d1216133a015cad907790096327802a800f21ac55e8a5b10120b8c03a8aa9156a2b240b3875310ca03242a98a6f14ee07c43a58ae306b2001c3238b8101fe2dac2378b8d004a27b40b7402580ca25244a087e5004a2b8c55e8a5b10120b8c03a8aa9156a2b240b3875306de21941f280c90aa629bc53b81f10e960d6407f8b6b08de002c30583ef000e018405682b101be156c2ae840503ba0af43238b81171a184c3158c4d17a21fdc657819110aa05cc1b58c5f06be223c64083dd17f6034c5b98b89028602ac172849f18de01940f9853300c502ae5718abd14b620241718aa9156a2b243a983e50aa629bc53b81f10e960d645b5846f0016182c1f78b81171a184c3158c4d0766156c2ae840517a21fdc65781dd057a06340c8824d10aa05cc06f8c5f19022fec0e7830b05fa02ac34c871110c211ec2f286e907ea1b3c0f98489022a00c423940ab817a0ecc3d980df039e02ac11785c70f22211429680c10b36167c3c381eb0bba179c2e081bd064a1e64115850f0226056402a8750828701d405e8167111e009400381cf10ca1f241c38393114221842f286cf0d5600a4083412d8b7222f447e406380c61fea089c2c10cae060c42b410791fa095207fc167004a001c03a8061015a0ac406480df10ca077415e8647017a0ecc44781cf06aa08243f482d10cbe)) (q (ReplayFast.packedGroup 6 0x165615887d68b271cc40cb822e8b1f0a0412d454b81be15ca272cad10b722b3a230c021003e159200dc01900361592200c53b10390bfe17f885a865321bc65786fc85df152c43342778562072c141424194ee13920dbc6290fc21e240db83288473072c1f282ee83df21a414b8276832321ac43483b106aa062414b8241047206ec0c8840108c200e40f7458d8ab60f421bdc1cb06f50b0e0c581890585162e03e84b88b131c3434e866a8b0f15243e887ba8afb1b8c391423983120ec411c457990fe12922bacb730a1d0c8e35b832284ef21a40c483b1048208e413b45718bca2182292c1cb0a4907e60fc859489170b4c245456f81be037422a45518e621dda287c4810aa1141e3f0884a89f72b8c46f424190d206241d88240811b023404a825c867f1d0c2ac833f0f6d0cbe3a1832f0fa6141a266c4cd10d912f627d8357101d129640e87dd0979127e0c481ee88cb15045e88bd8877f01bc38b430196e611920b4c67b0a9d02e62878868807f219c03088690c8a218443582cd06021d143128001068e1f841df803f017203ec3ff88670fc20efc1f2849f0f4a1e240db840902d2219205cc4a50f9100fe43587e101ba075401f80230552219407384ac807f21ac16683e5068e153c03088690c4a03743a2803f017105ae29187a10f1505a6430847702d605a4103891a860321944318553060115b61a387c88297020c0a54567868e00a217fcbd105fd07ae1e681ea8acb2304351456390da1b043f344b58942080425a43ab893a174c1d5427990d2224c1488279047912fe53684be8aa3207425e820192022e220fec201117607f22a6c2af10d5151608e811f0b1a059a073c34701d9028634380e7030e02841794525839e0a821dac3b503e21e6c45483d6845712c4115427784ee1a1a28dc6b517b1145e2a985490fd2218a094c8f30252256228ac53105f6116a287c29b0d0513963a981f089c321942848860820321b41e6810085f72af44ac42f785f622c417b44d590ca081c2c1837688c323c40c8846089a7154c1bb44cd81f6103a25fc16f14ee1e6c28b8a5b10810ade30282b6877305bc1dc44bd974a1ea225ccba50f7d12d65d2862a89332e8c3df44938fea143a240c7f5171d11be237850e88cb11bc5c743bd95b60ef222dcadb12810cf619e8ab480170cf400542e385c62ad21fbc2e300150ed61da852484f70ed41fb4217842e09ea228c48110c90c8e39f8322882b154c180440f8dca21b2165c1210595101e48c886087e71afc249417d802205f21bac47d0b0219f200bc00f002d0a9e32683748237046c15343818c920e02175c5490fa2015a15bc60b0a2a0baa0b7c16f07ed09b621c87e6824f179415b4125867a2aa40058ab50c15017602e8125024e09b21abc35710c10e6604b820481df224c077438582ba1a2a1afc71d05b50d5e43286bd0d7e0af410388030bca0dda191c65110190c062f1827e84c701bc1db82298262202a10ac87d0541019e0e18406802b005400680fb00cd081e24e886083cb0f943bd418d89aa134c1f94177810612e205cc17b08b61d5c05c4157840a025c127413589ca218a087c2b10b89038e0bb83f2816b219424e820c80cb218457188650a9a129c08e811f0b0a17a4431855113b20ed4071835914de0cf40058545021e2adc30583ef059213dc3fa850f0c8e146c31580651566037c3da8c81170209345fd839707220e641c281cf157a11f42f28357095a1264554815d10d22ef409887a902ae1ffc361818d036a16845e882b106562234134847317ba0a345b5862d17e621bc1fe80b502d6133432a813504c6103a05ac2691552037c5718865098221ac09a8323082a08a42b180b482af191c432854d094e161408e811f0bd2218c2a882c909ee2b8c4ec83b501c60d6428d847d09322ef43d48357026221a4256815d0bca29bc19e800b0a8a043c55b860b07de1fd4287862b00ca2acc06f87b519021ebc3d98b81120e09345fd839707220e641c2845100e2119425f84bd03ca219425688690bca218c1af8795103e0ac42d0822710221e5425e84b5097e21942f289070c0612ec27082db02ae1bcc0bd82150f320c0433341e597a20cac446826917ba18b45f9886f07fa20e45b5826915522af443185850b3606d42d0852d098204d434880b500060104124810b03ca081c1b5817a8ac700c4117413585622f443cb825f0e9a06740cc822f004604d22a8c397039e1dda2a6c54d10ca193415e454d8a8a21822a5c36b0641151643285850bca15ca2a1c86d0766106a0bec86b002a05f229ec86b026603ec0bec17d1275124e2c48826878321a4034849284f708f411d8719031619ba13bc27b04ee224a151c3c102b60a6415145358fb21f1c3e1451b9702146a299cb8110ce143c30c893108dd146e3fa851a8a5f0614122451b971a1f92056c0ad14b6175c432432190ce0ac419040ad815a27b40b745199076188a28bc86314da1594280451584120d621ffc18b07fd01e605b8079027d0f1e1e383b7099d14461b787c085b7174c2ec887881ff0b6c07f40d7822202dc06b444f90da0e743a182cd089d143e309861512022e3227bc9ed02de15c427b894700c9132e323862906ea132a065c35d019513963f784e487af0ed41eb44e389061c8427144918b0a165a0edc69f0d3a076c24885b08a0b) (ReplayFast.packedGroup 6 0x92c32784250aae015c2358a6f0fa60d4427e8591077a12845dd83ad1902317c5c08867094a05b45e28807073a0cac43787430956117c53780590bfd0eb60248436870b2184432849d06850c1642a81388543219c09f886b05e2219443482a115c6296c383874310da08e43a98bbd16d62aa417889d904f623d4537850115620f5c2988abd12b205b45e2886717020b8c10481e311c612941fb86110a6611c46408c5f06250a864328861093a0d0a09fc861027e21940cdc2a707e6160c2f282bd0ae504fe430886b10d20f0c0cd8865017a04fa0e4c5830bca0ddc2ae858c827f111439e849d106e126c24185830bca072426785630d02148c29485a10d8604fc1e8822710fa0eec15e85bd085a14d418282da833721844348867033621920fcc5d70fa214942a482a1092e24cc0fc419b888a127439e883705e221ac24f849b0906160c2f2852d0b4202f411c86810d1e095446885b50b7e01c423f819b066a1804374812d022a01040f98511021501664f68b8108f601620a4c4710942182c5dd8b9508c2237c1a9814886532f445b58b8110ce0ca45f28be704ea146c38484fd0abd0b9638882f110d631bc1a882e508d61b1c2158384862721a45de8bfb17023134134880713da11ec43780590bfe0c4a1a9c15b06a60a641d645ad8b0a13722afc8df0b9d105e326841682db2e0422d875502d908ee43483c300da099c11d45478e221c64116436d90d201b4133823a8437159410f814504350d0e2eb854906d900e61aa80bd007219fc34680df10a1032643682cd081e03241a1419190d621a40c88189052e0f042fe439390d60ef4481839301f605fc3e443bd80d208dc02341ff8aa616b422841e3955214c41de41d98abe0dbc0f181d903fd14be29780bb90d602ec2a382f687ef0b8c1fb42f190c62194430860d05e217e41f2886c8c1b154c352856103ed177635288650aa609ac2b0c73f11e9074662f8c4d07721c5443788f70c8221ac43683b30ac21364128828706a21772026c04d03a10c1e183874f00ad0d46464848500aa0574264420f841e0d422dcc01b0b7117e61a5886284c305141304561989a21ac1dc8b730e2a2e2443785af11ee314c320885d09b22f641438bc508c601f4293801b0cc513fe246856086fb13fc1be89228bdf0a5c1e0437d91e60df41a442f185e217bc432886310d6154c2078585115a15ca178c34b10c501664ec8058832b065417845ef90ca218c2f7886b0bf223d43a1863a8bf3251c43145ef8696218a02ccaa91246118400d86f500b1129640e84a508c2006c37a88de893f16b42f786a5088d0d4601c849e80b301641a845e190d60f0c35445b98692248a28dc2690bf221a21a4caa9091212141a485b882532aa413a826f0bf204a21e9c87f17f6313443583d304d222343168b6b087e2dcc5c482010652146c39c848487a73134435886917760ee45e2857917b210fc2d5886f0b7623dc42e864117ca2f9c13a84d90e1217841e9460b894212d410887da8c0b0fcc47f45f989ca1ff440a43bd85f60ef22fbc8130979174620083288987160426145b992b21ce447943fb87f616e210cc641043109f65b98c81189a21ac1e88bd1097216945fd826917b210fc437827c85171cc4158828a85e331e46298c630b620bc217ac8670e420bd213ec85d18a616cc3af8527065a09f22e1c32d050d0c6e26c85a50b850c4e47b863110ba10fc629864118c631ec2e840c381860c6c189445f91ee31e4293863110ba10fc62983fb18c6117a2f9cc4d178a2f641b985bb11ee0fc432085f509b2248c1e988f308c625642938349103117c637c83288a3731341948715091221bc1a4801b0b76256403e851a8bdb320429345eb8efa317a2efc3b111dd173e43f8b7309722e2421f807d0c7a16942ef451b91e6146c42e45bb989a16ea111c2231192173a2d7cc4d0b5e21aa2f3c5e70dbd08ae43583550455171631e8bc509b22f6414383730b8917a63a182c70fcd16e62b685b88b5f16bc3af852708c609f613e82868a031d4c28045e188c6232441245d189b217420f8c75303e1173e31e881d0b9d16ee62985ba865318b438a843f065117462e883d28bbf136443785c507a5177641284628ba3149c23145cf89b21c542e1c5c3050d171641484628b87238423145bb989a21ac2d7875f0a4e118c1e9827d84fa19042d8831d18bd16e61438c790a4e0cb21f8cbef07e10fee1fd863e8b670fec63445b1904618fa2d7c82318d116ae5ef8bf48af32f7431943f787ee182a005c00b0c1515b665685f6865b32b419644d9995e17da231ccaf065903a60388462814303a405041bd903606f2006c00d09b109b6136886c892b125443445458bce20fa271c56d10d50efe1df8868882b151443241fb83f6219a17bc2f710d50eae1d588648697105443242a386960a8a1dcc57908010c16182824885d7179424e84e281d70bac36c80eb0ab222da1b1c3470cf60d8a0f8c3b903e116a62388630893f0d5424f42f585ea18722d3c01b124500262f3800889c710cc27384e281fb2dac4338b7f0a7603f21adcabd06b5049e09388608b4b2f4433b820117b912e65e886330c5a2f741348bbb0ae9080624c82010971167e1e682c705b20b7c482459d8b0a171a200cb7f10ce21fc20041fb833207ea0dec86704ae06f22cdc5e509ad))) (q (q (ReplayFast.packedGroup 6 0x5b45e28bd906e623dc2d7864118a613641f88287004617d2001c0030b71019662f8b8110ce31344358631087e201c43788f70b5e190462984d910ba0a1c2ff802388c6149c0118c7880c7219424e86a503fd014621584168037001c430801b0e7a1c44433886b10720fcc432849d1212160c2f28681072e0e2c1ab84d504aa142c0cd8537057a119c03881a50c36182437482b104be0924119850280372ef45b589d904f62aa41fb82e3000e138452d83b50412184455882f10ea6219402884eb14de0f5c0f1853308e22e0447185310e7a218424e886b017a21a41e18abd0b061794340883912b22b8c42685730a2a05b42ae855b178a09f41cb82550a1601542338071003611142418459087211fc2d082bd10fa089c2de8607066a1804374824880a3001c270886906620cec178834107c60a8c430886510d221ac05e83c3049e061c24e8681095a03cc102806d04f2053c0eb403190d20f0c11685b70489008e6378c71064a0c9c3d0837c800f2dac430886705e2313443589d904f62aa41fb82e3000e1614011886515c62af424e83e90bca16b40d48573015a296c27b80df156208243a98b73158a0d6424089470aba156c299860b14de0f5c4ac816d00c6032c25c85a500620f646408bfb10de01442dd406396d6001c0118ae3157a2aa4430886b05e2219c432849d0b5a02b45588ac50bca06a43a98a5b13b216142b980df128e29bc1eb895902da2ef45e284f704f60b8c104835916e6120410083f707d214cc3058c5f00623204189405180b20bfa025c06d04ce085a018c367068e0322011c86b05e2219c003802310c20ac42c283ab0e7a219424e8711017a219c2f28681121220e41f984dd04fe1a3c098813300ca0e4411c8357033612f429b82bd0bb21cc440981a5037e1d1c02882030752026406986870fbe07cc3e04023977a276413d8aa907ee2dac57183e905c62184432849d10d60bc443380070b0a0b2452d83b504120d6429984711702238c55882b110d209a41e18753017a317c6268abd0bca1a041a584dd04fe2b143478a6f0aba156c25283d712b214540b68bc5100e2fec4378031068e09dc073837b0096008c1674031990209f4098813309161cc411782830046016434586d90bfe045422f8c6f072a0bb41b6400796d6218462f8b8105e2313443589d904f62aa41fb82e3027e2f44432849d017a1d4c03c886d081e18ec1d98c810e8623d453785011562082430880310e22001c5dd80630a1601c421486e914b60b941eb81e30a6214cc4718471157a2564571851502da2dcc25c85a5178a0f645ec863d09b20a1c231852718f223dc1b988830df204a42d34063800e2eec018871116d6276413d8aa907ee0b8c178886510d604fc03c840f0c761d0c47a8a6f0a0208243088ab1190221b41d980bd10c2127462f8b81189a05740ad81550d8e2b8c1a883590a66238c238839b07960f2455e821f158a20745fd8328800f00c438882f110ca21ac03c863b10da0b5416983b3017a2184433800715520bc44ec827b10ca21ac09f8079081e18ec3a188f514de1404558886d157a2b14430837907960e84018871116d60fdc17182090c2232043a9849d17a2317c5c0886702ba056c0aa84c915c60d0c10f835914b6186447183d70292256428a816d07a5001e481805500e208d411b80690852001c21b863900860ac43988063011e008c1d7403196d6276413d8aa907ee0b8c178886510d604fc03c840f0c761d0c47a8a6f0a0208243088ab110da0b541698c8107661d4c05e8861093a2f4462f8b8110ce31344348bbd04d20de41d08abd07962b140188aa905e2276413d886510d601e4207863b0e8623d45378501156221b44348abd158a0de41e583a1177a2dac1fb82e304121844640875310c2127462f8b8110ce056c0aa8ae30686087c1ac8a5b0c32238c1eb8471094a25640b68bc5062500c6481805500e201a421b83530e62086c239861908521ba42388a5b0c5a0f5c0f1895911c6207438a83d915c605b42f98951022a00c431c80f480f32184432813f10ce02840fc849d05e221ac2c185e50d1e06b4484886b093a1a04285807104aa0d5c1d982f10b06179434783f31072142415887110e7a02f4119846704fe01e42ad85370fa621f40d287c10ef20fd20d6c49d0e222424340850b00e21ba42c1873d107209541ab83b307e614242f280bd08ce01e43e9827f0ab614dc15e887d03c206fc3e08249044a1de40d641f990ca02842758a6f13b221ac433813f056221a40fc8a5b07ae0f0c1788753017a218424e868100aa2b8c00dc86715520bc44ec827b09d629bc2808ab10a622e045b582e30412078c4718bbd094a0fdc308853308e2320455e895902da2fec00d407980aa01e4014842f05a107e639e81f881430bc4435886110ca219c0508239121102861788867093a21a415881cb0a121a0443583c301ba0d1c05e886700aa137c2b3868b01e6091405081990405048e038850a8037313462f886904d22f4438a8bbd178a2f641b988f70c5a0f64435845f11b223241ca82190246006c1fc8349126904fe5c08b6b10c204fc436886b05e2219c432823905422b8c4ec827b15520b8c1c28a5b076a08241ac88e307ee0fa42998ab117f60a9c2a087110ea602f424e83b3189a2af41ae8ac5057a2144135850b00aa) (ReplayFast.packedGroup 6 0x10fc437842b0ff623dc2c488d9032900fe1b28647093a21ac16684e3047200fc0c5844704d617942bd87670f5a115a028c43305d1010e43580bd0bca127426e86cf0d1e16840148205025a075a020c7e10e4a151200ec5e5093a21ac1f282cd0cb213740ae85d701ba0d1c073842b003a15ca016c06107e610d200ec86b017a0ecc16683390f5a138c0c58097089a151c102401b87020f12003c2910061000e178886b10ce000c00e801b10da0ecc163886110ca127405e829d05ee0c5418b800707c2018c1a18039045613cc029805502aa1bdc105829302bd001e435886d000e077a011c86d10d60ecc20d401b803a006c178800310ca2184484886b06aa02f4163841310d60ecc1aa80bd00c601a200ec2f110ce000c1b5886b003a21b41d982c701fe00b40d183cd0562171c09987310642009c011402d8006006c00e886b10da0ecc163886105e2219c11c88650bca0d74153802d057a193c2b983070b3900b615383050195007600e886b05e2000c00d886110ca127405e80b500ca160c34083f30aba156c06f82bd0fee0e3c49083cf0082045408888670562068c1b5802d00462422016c02d03f901060f980510db1008e15881a306d621ac16380c3034e07ac3cb87eb05f9007600d886110ca01942ae855b0195006e00188690bc2219c00d886d05e221ac0018869033e0b1c021401b85e2008c435800310ca006c432850910c1006e00d855900ca218200dc019003a1a1c05e8861093a006c34081f28037219c1b5804100320074343805910c2127405e868101ea10ac00d40658bca09fa02cc0c50696042a00dc86910ce067c020836b0346006c17781fd045e073c110866b05861c641e04023800621a42f088690006219c178886b004621b4163819f008721b4080801b01f5008e430886510d621a40018867004612742c185e5095a075c0a8804f00b6146443a402390d621a41e1800303ba3204178886710ca1d4c5de89d904f62aa41fb8b6b15c60fa41718861004608241ac853308e22e044718ab1157a02d41a585e5158a296c537827f094a164402c855d0ab605b45e285ff0b56010c2f2858310d60b7c1e18483107610e420f85a10bd2035c16c404397a217d41b5886b063a31340d1826906e618c41fe83f118a616cc2cf83fa8037219c1b58043039a0c82001c01b10da1cf4432856b05e2000c0fd8861003621b4432849d10d602f4434818904761a1c026c865041a1a042c185e50d1e192a011c9d904f60ed4280817314b5006e43582f110c2219424e8003004600e400d871110ce018c026848912a208e41aa80bd07660ac40fd86f900d201945378079157a219c00182111702276413d8aa905c6008c52d83b515c60adc30c820906b22ac4178875307ae145443f84a117a221ac11c8c8110c2219424e801b18be31344ac88f309662dd424c85a50af20f640478c4d13b209ec55482e314b60ed415b861904120d6455882f10ea60f5c28a887f094212642bc83d910d602f41d984ed06660b9431e84d9050e118c2938c7911ee220c4f685da811f2eec2e2407990ca127405e835d054e0af413588510c9e046c3468057008a07a446781d880d321942f2849d095a160c340854b00aa0872031c8650bca127443583550b0a14f426e868f006a03b2026c4c90dd20574091402390c2219424e834280370bc4430800310ce006c432849d0685006e434886b06aa0ecc0dd82970322125410780db006a06e2003c53d006a21ac1aa849d0a7a16b406d80ec800721ac00d886d0766001c5b588611702219c1788c4d13b209ec55483f705c62af403183e5056221945718c81093a17941f4834314b61d4c1da8ab104122b141ac853311c6019453783d712b214540b68b730c1612e42d283d900460e242488bfb009a000a011cc4d00c6006c436800715c6276413d8aa905c60f944328861093a0d0c52d83b504120d6443383f716d60fa42998b8111c60bc43a98ab110d6008c0328a6f07ae145430584b916e62af4562895902da16941ec80bd19022f44388806917762fec0e882750005013618f804c80d33134031801b10da001c57189d904f62aa417183e510ca218424e834314b60ed4104835910ce0fdc5b583e90a662e0447182f10ea62ac4435806514de0f5c28a860b09722dcc55e8ac512b205b42d283d9017a32041f083dd17f621bc00185af0032007c138813b18a6044c4798147125e0bfa001cc5f189a21ac43788f70b5e190462984d905fe0a1c231852718f2000c1ca406590ca127435285530ac21142031cabd0046006c436800716d621845c0886705e2276413d8aa907ee0b8c2a083e510ca2b8c640849d06ba0fa4153806306862fec15e8a6f14b602fc428826b0ea60f5c55882090496193c0f185310a2a256402b853311c62dcc305816d0fa608041c98bbb155225640b68bc500c9008e5de8869003621b40038b6b10c2317c5c0886705e2313443589d904f62aa41fb82e3157a0f944328ae3190212741f4834314b61d4c1da8ab104122b141ac853311c611c4252802310ce2ef45c08abd1552276400d886d000e2194430849d0686296c1da8ab1158a2b8c5b5827b05c608241ac88e3094a0fdc1f4853308e20bc43a983e5190221a45fd806314de0f5c4ac816d178a09a4032402397a209a42bc871507b2177453783d712b2)) (q (ReplayFast.packedGroup 6 0x1b3c02e88550c5a1944312843f02f600a45dd822309e613d40de825b008a0a0400640498bfa093415e862502f600a45dd850f0af210fc024822304de017437c85c909ce10ac10e85ca80970f941bb80cd0afe130a024c4f909e613d42c740418fc2179424e886d10d602f41d985c705ee012c42288510d9e157442a873f0c4a12dc243888709e21664203401b85e2000c002800900622184436886502fa21ac1d98053049a01044ec827b15520b8c0188a5b076a08241fb8ab105e21d4c002800910da05f4435800310c2010c1d98865093a008c3f0840f07360f2c00383eb03c60fbc2f2885f007e006c5dd89ed00a609345fd8abd190200e462f8bd109da31342a982bd14de06bc3128493110e11c402486cf15c616641b0840716ea139c28784850be1010622786530ca20a22003c29d02fa21ac1aa8007008207bc0264049881e32045fd839b10da0ecc1ce850b05ce0124268824717ca0ac42e8405390da0e6c1e583b3073a0b541d0829d06aa02f431c83a70382247c01a8925022e03c200dc86b0a260d5405e83b303120a5c00d82f9038a12dc24383bd049204f43628242808721b443285e5093a21ac39084830c0613a42f3805907ca010c3a182c700a5010e436886510d60ecc19988690836010a02cc7210bce120c390860309d2179424e886b10da0ecc1ce81df0e860b34029404d8c72254a025c86b017a0ecc02a852f1101010e1ae88430fc218a443580bd076622040c581850646100c15e84a30072214405d84a8808321ac1aa8869000e0624023403190ca0e341a1402d893a1372014c86b0786062414b82f3064e0f0c19b851c803721ac1e18189052e0bcc146848707050026430800310ca0bc4002800906ca01841f98288801321ac432849d017a21a41e184950d220132003c869031217ba002c00305e221ac0028861001221b41d982c710ca12742f280bd0c8e0d9400382d7003621ac24e87210bce0d7424187110c8e02f42f2886d0766106c2c2849107560ddc367868f0bb20af430483a903b620bc218401b873e0f341ee83e108360d0c2c286cf0d1e00743e9874f096204ac48f802908da0c5418487f1031d001e430800310d60bc4002800910ca12741b2864710da02f42f282c710d20d0c00d839f02020f842c286cf0d1e00743e981f3095e09940148006803b1f843e0876f0ee60afc246401b803621b2004c00310ca2184004886b000a0bc4323802d093a1a0428483650b0602f41a3868b08560074302882b106a00c43d680648063191c1f987110b1219ac20c869f05b60eea004cb6b13b209ec55483f705c60bc4001800510c22194434806300d2296c1da82090c222ac443586470ea602f41e18bbd093a2af42f285830d022b142a5800900621d0c16386c914de0f5c0f1895908de11c402087d303e6230c34b80290d22061c37a82450a4201b45b9804b026e07d4027887480630bc40018861000a21ac43285830bca152c24e868110d2018c03480bd0786010c3e9874f0d2e00a418c803105320162021c00300c6191c46940418c8e234a004c86110ca12741788003000a21ac34085830bca21a4031806906ca191c05e80090a32010c3a182c70bd21b742b1826d06e21b0c1dd855b044e174c2ec832f0862180402088c2808721844328583090620ec00182eb05e20014435886900c601a41e180750fa61d3c18c804280eb191c469406986ca191c2a4841505c1018e43282f110c200144358869093a0b1406e83470546147c284805990d602f44348265078617942c18681040a03cc0368137009e054402d851904f20acc2e64051854e0af402b404b96e612042c18bc50876141c13e404187fe1a2a00ec2c5076602ac1f283a502660d8a00dc44107ca1b542a7400580062184432803f16d6276413d8aa907ee0b8c178886109da27b40f882090c220014571835908de2ac402587110006007443287530fc2112c52d83eb0a2a2dcc24084b506ca2fec6408c5f189a179402084cb0036014425c8a6f087e1dfc31e87fb0635014624e8c6f18e201d4242879d02820d7c264404b90c2000c432803f177a2aa417889d910c213b44f681f1156209ec171820910d6000c00e800510d221940288a5b07d61d4c0f18b6b10da2b8c28a857516e6191c1fb861108de11c41d98c8118be3134134804b0bba18c4537877f0ff62f1440383d90c7a136414384630a4e31e447b8bfb10dd012e434848511921a84213804a80a712ec42186290c8e1f843e081b702f61f3c24781a080a31f8422540058006007432387e110c20bc4435873d000a1c440308865093a0c341b287c108920cd442484350ade1f3c05e846905a21e4c22e85f6800b000c1788861003a191c3f088650b0e1cf44358849000a1f0201fc49d00b1001643486470ade02f41b2849d078617942c186810af6102c0f9868b08120464348842b042e01440368004803b218400182f1003a0bc4430800300a6219439e803f0ad50076432801d10d90146273805080a7014c436886110ca000c00e82f080b317942bd4053977a2dac4ec827b15520fdc17182f110c213b44f681f104121844558800310ca110c3a98a5b07d6078c237847110d209a401f8ae30a2a15d43188b7301ba191c186849d18be3134435858303920d2c03284ad109a2f4453787ad17f6176407387150efe) (q (ReplayFast.packedGroup 6 0x1436a807110d5001600283e5000e00440528006802302741424005800a001c06e809910d5001600383e5000a14e40e981d5017621aa002c3e5000a01fc166886a800b091c02f886510c2211400383e50ef600ec15c80c900ca003c00880e5012607540c087d1054a21ac16680a90fc20164031800500c621840228433005e00f4226860f014202541244005800a0254206406587ca02bc07d800707ca1dec15c886110ca21142c2800100c61794068847d036a0192068c865057221142c2800100c6218400383e50ef6032411887e1081a123416540af80e221aa04ac74105950166312841900b2108202fc00710d20a6c037805e80cb1f84206406390c2179404a84a703cd00ee003886507ca02bc0e1829f00ca218429c828501260aa416e807f0206018c2f283c9055a06a40ac80dd00760d3407740c990c20d944324091800e0f9404840418a92010203ec07500f900b6016886480130024436400b8796002c1d1403f82c2001a01cc8f70c7a00e401f80c9050d033653780750249032e537807515520cf2064c32d0016118a038c00b00e1018e005806280db002c0364039801600e2062c42310d902ee00584cc816f002c2a140b5836621b2055c00b074d02a60058658811f0834436407f8016084a03cc00b0b8d01c603c886c80c721b41f2840f10d501062a9808e8017010400580630c8e2194003873d11a61f84275844308aa1f4c43588630ab20f5403a80150766056405e80a3055e00cc2fe80470e9e025c122825100d6005c02a8273026e08bc1c880a9009e022c044825704b220e403f80e302d61872020c04102b2001a020c8610156002c003886500c6191c038806f10d20d5c1ba8040815701d4003886b002a02f41d9822904e61cc43bb406380c621aa046c5e510c1018e4308867016a0ac405580750016001c00a886509d6218c1b485fd040e02f41d981590b0620e42f284d50d1e156c2ae8063017604c436682550a5a23f420e819908ea097404680b6817717f403a83b310ca160c4338007045e019c1ab80ac816f02a417e40b5815601d40058007002a219c43284eb10c60da42fe820702b2160c43085e506fe1464347852d0f220ac4398822f02ea14e41cb81068157002c43284eb10c6081c003815910c221942c180070bca0834347850c814700dc157407d802a03fc11740678e6208bc0008197057a23f423e80e9026d018e2d185a10a5a11f43c8872c8017001c43088650bca160c03e807510720f9443582cd0766002c43380a301ba05640318015017a1f84033864704a201ac09b850508ce1c0a051c86500fa21ac1f2800b0886219a050c8610bca08c426b82bf08661b4204ac86108ee06ac2d0406180c208f2048c075015600540b4407d80fa219203fc2b90a71019e43583b3059a005c033407d90c6178c2c182070141019e070800302b2018a032c0070122019a02ec05d0df21a84032407780ae03343a74061812a0efa02fc869076e08f2020c061086900d642184110145002e16681cb0dcd0026432800910c6178c2c1889a801321840038bfb00fa1ff40378aa90bca160c129883900fe056439e83c70eca052c637805f039e13bc0dd81cd038e149453780bf16d603ec19e800b0412184455e8ae3121202dc1ac86ed177a04dc23788df0aea05342d186ab0a3211dc5e884c104d200243a787d310d631341ea80350081017e2c1807f00fa01bc1e385e502b201dc3b2805f0552165202fc0bb0dae02dc3478777026e13141cb805f028a034408680d502c602d41f340358bd60cfa004c73d00121f045c0877d18be00d205ac16507d901fe0e5829b00fa01bc2f285831072043c3bd81e505520ad41ef807f0dae137c05b873d068a15ac14780b5047901fe0ae859680ef01dc03f40278406009c42340bb90ca178c05040b584c204da056c86902fe02e203fc07f026d0286269886481330d1c3d3401587660052047c5590a1a218a03dc07b02ed000e03a800280fb049c4324079859a06c203ac07510c21274432407590ca15dc43285d50ae2165a020c153008101b62d48807087e21bc31e88f7007200fc231828680d30d3c07b406583e6225c375406390d60d1c05e81570e6d016601e891280a7201c23285aa80532dfc43f802880170cf4005403587721d5401888d717b216ac1b98034809b218c2a9813480972b8c024c2fb08b5010638a80408053219c29d8028808310fc4378048806b21741fe84530c8200d4143832d109e0102024c8f70b6200d401f85c2808712fc0b78240808331ec2f6403f98f217b201ccc8109b100d6640856c806311c42bc4029894218b2011c07d178d006e0fe8866801b0ac414140098c8e234a003c865024e000a002c59b10c1000e43582f1000a0024436835502fa2184432849d00061614099853d0c7200d407684dc80070bc40018005001221b4018886110ca127443585e500461f8401c801b0082012c06f89d904f62aa4171803114b60ed410482f100060014004886d10c2006c5718359056e2ac43a98865093a1794021802307c221ac01c8041070e0fac28a8493007e27b43f083e5000e2fec16a87431902317c5e8829d09da0d5405e83b3189a15742a98a6f060610f45ba8481096a012443683e519020f84435803900461f8462f8bd1053a21941aa80bd0766313401a868d01e2) (ReplayFast.packedGroup 6 0x432800310ca00040048863000e0014433400787ca1dec00340098012219c00288650aa6219c09a88608013001c1f2877a80072424004400180122424001864d0e7e000400c886300ea001c00588670fc21f0443587d1005e0ecc019888b017a005407d80550c7217f4013400b8012000c32686090e7e047c090801910c601d455480cd0196001c0ac800b0026003c098826301fe03640588bbb18be21ac62683b30bfa02cc00b8abd0182085419a801f0f9a159405f80270ea21fa41ca82090dda1f040cc8b6b06de1f843ef86111702131c00680810ce21b640c980f900350036004870f0e1614fc5fd802b09f60072005c0070032218c03a800300020da4117801510d5000e4358003001a00244848ae30032218c03a8abd1552032c00380110a92145c05f8b6b04120adc1ac846f001601d455480bf0dda002400388df09ee146c1ed8bbb06ba2f440a9400b80160d745e8400b801609a45dd85750061004600c88630ea6000c0068ae3020a215455e811d00ea2aa4537855513de010c376801100420122008c00900e600441ae8bd08043210452d86170591004600c886300ea2aa4004890915c6032c53789ef00860adc10483590926001c0058269177600c420085750e762daa005c15300522eec245801080070034004890915c6006443180750766041442a8abd1552032c53780070006024c03982c110c227b40ac85490a2e170423e804314b62dac3558bfb04121bb43a980bd008221040c1835900960e54180800b004209342fe803b01f605e4185400b8032218c3a98b6b0012242403a800710ce2dfc29d8755189a162c005803880070034004890900ea0ecc0828855023a001c0128159017a218423e85550bca01043558003177601bc14d813711fa05340c388ee8007001c00c886300ea0564020800912120ecc05e847d0bca1aac0c183950ab22b8c55480bf157a1bb401f8bfb00460f84001824d000e0da42fe807502b20104253803f017a0ecc00482b1007604c407d873100ce0a2c0ce8197052a23f404f86bb010a00b2001c01910c601d400387e916d62aa406580bf056e08241ac846f017a0564004890910ce2dfc07e87e10c8e14ec626800300ba10fc62f8035003a21bc46f871509ca1ce417a8bd0804700244848ae30032032c4318075155202fc1048359000e1fa45b58abd0dda1d4c52d8bfb14de27b4420804b0aea00dc4338b7f0a761d5462688d700710086003807503061a1c47e802d013604da005c8d700462eec0b8806f0536002c01081870bbd007e00c8863000e010400f8056807709342fe80750766095403c88fd09b61b2c2c94039887e014c4378034806f001c00c8863001224241268369006e04c42a84037849a02aa01ac01910c631340018038804f1f4c3a78399008d0096006810510aa04742a48166801b00244848019057a009402b87d110c601d4003886b003e0ecc05e802f00661f4c00a80470bfa1d3c04b8159004e03ec044808b0b0a0ecc15e8037057a001c2c2807300ea04c4084850710ce218401a800d05620a2c1c4809f010617ea01bc55510c1009632782bd04d6218200fc0070fa61f44051401d8eaa235c1dc806c8033002400c890910c9006600e88650b0a006400f82bb10c1007e2a984fe803b21ac1d980190a561f8c003801f0e861d0439f8865004a0aac3a485e300ee1f4c00e87c902b202f404b8075004f01ec254401f91ea219200ec7e310d6154c00380570de21f4c0518159017a00dc075812f0ad100664328553023e04140fb400b95c600ea001c86b00ea013401f8003002a03fc16383b310ca002c4358075009a0ecc432800302b202f400e8019003e01ac02a81370b0a23f402f401d801221ac0018075054e013404882c7076621940ac80bd007a016400e81cf0c9e191c433836900fa05d443085e5090604e401a86ab080a155444a804101d221ea00ec86b01220d74028400b879a02dc0058585008a00f4013864710d60b1c07f800300ea00541e683b3007e002c05b8585008a009c04880570aba0074430402790ce0dac398879703460ac40618026808b01d40ac80bd0032007c035886103da04dc0a185e510ce23f402d804f063e1aac32387e104ae09640de82b9055a06343c6830f06220114449868f0215017e04686fb0d55016615388550b02193c028404d90ca2424004403d800621ac3e9874f01460b7a01ccc5f007100ee55486f506b500be00387d30a9900b62ac854901e9004603a836901f60f6a004c075001200441f0886910d60ec401f80070536098c00a83db00de056405e80ad0b0a08fc09b86e3045e033c01980a7128a031c0438863112621dc31c8068802321ac0048869000e0044433807504c602b42be401190d62184432804d001221a41d8800700ea00541ed806f02b2004405e80ad0c72161411f813701f6016c0198687005a11e436c400990d621a40038865018a00ec4358869000e02e40c3806f047e219406283c3017a05644318075026e016c343802f007a00bc003886900de21ac11f8159017a0f0c4318075026e016c43280b9030e031443085e5011e1a3c3a88009016a219a01ec86110ca1794047868f01e500ee43285e3113500be432849d10c10046434806f076e0a6c030400587ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400089004002000008000002000000000000000088400000460200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400089004002000008000002000000000000000088400000460200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400089004002000008000002000000000000000088400000460200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 54, 58, 82, 87, 91, 157, 183, 205, 218, 228, 231, 235, 250] 0x400089004002000008000002000000000000000088400000460200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j12.mp hpred)
