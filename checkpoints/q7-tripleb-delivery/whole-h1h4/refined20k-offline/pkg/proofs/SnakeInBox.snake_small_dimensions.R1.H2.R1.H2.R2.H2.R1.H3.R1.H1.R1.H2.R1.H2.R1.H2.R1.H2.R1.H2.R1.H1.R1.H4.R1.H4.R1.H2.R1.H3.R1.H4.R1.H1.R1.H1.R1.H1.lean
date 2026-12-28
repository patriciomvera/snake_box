import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x115195) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x1762744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722d454839) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x14224447889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101153) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1a632c61883) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x111197) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x19a2744888d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021f42e83d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xea1941a825)) (.fork (leaf 0x1f62ec5589b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3646a855)) (.fork (leaf 0x1a625c49883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c629451883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1b235c6a8d3)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c69897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5b036)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e2844f897) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8af) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0x120810))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c69893)) (.fork (leaf 0x1a22c448889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762dc59833) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d432855) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1722844c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35462855)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d44a835) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb0d5a2b2)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3646b897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x16e2cc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xd219c32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2f45d89b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0x16224446889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62d459893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa324628c3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1722a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b22644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c457891) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8a1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc5783f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x16a2644a893) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ea2d459835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba35469855)) (.fork (leaf 0x16625449883) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x112a23)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x1822844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca354648c5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1942a835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1161f5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x18e31461883) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e31c4784f)) (.fork (leaf 0x13224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2944a835) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1378be))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xb2d5e2ba)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0x1e61d439863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1171a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1ae2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x11e23445883) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc33837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b23544c859)) (.fork (leaf 0x1762744d88b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d459833) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea394718a5)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1422644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x116a2b)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c658c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea39452865)) (.fork (leaf 0x16629c51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be344678cb)) (.fork (leaf 0x1021e43b875) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x12e25449883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca334648c5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1d432835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x15e27c4788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e22c456891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x202304588a1) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be33c6384f)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1722d41c835)) (.fork (leaf 0x1822f45d89d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2744c895) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2d452895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a29451825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb1d5c2b6)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14227c4d897) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d893) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec598ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x16228448889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762dc59893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334628c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x1722644a889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233448851)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc48831) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1be35c4f897)) (.fork (leaf 0x118a2f) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6588f)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x16a2744a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1ea3cc728e3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x10d197) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d479875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x102a03) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ba2844e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec598ab) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13625c49883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ee39c6b8c7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345686d)) (.fork (leaf 0x1762b4558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0x17627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1a631461883) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0x19224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5689d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11a804)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10f1a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c698c7)) (.fork (leaf 0x16e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x17e2dc59837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1922a444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62744d893) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e635469853)) (.fork (leaf 0x16224447889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c632c61883) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2b44888d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1121df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a26c4a81d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda19422825) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1a62cc49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x15629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be2844f897) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1da2c45682d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x340580a012223846010) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1aa334648c5) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x1b22844c889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c456891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ce394718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2023045c8b1) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2844e81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2744c895) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xb155b2b4)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d234464889)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1762744d81b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1a224446889) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334628c3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1422644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234466891)) (.fork (leaf 0x15e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c678cb)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e895) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1622b41882d)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a855)) (.fork (leaf 0x1aa2644a893) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c64851)) (.fork (leaf 0x19a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1be27c4d897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422744d895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x7a0d416825)) (.fork (leaf 0x1762cc5589b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1a625449883) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844e821) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1de39c678c7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b45582b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1da394568a5)) (.fork (leaf 0x19631461883) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c6788f)) (.fork (leaf 0x15224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c698b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2744a81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2744a815) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xb355f2bc)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc29833) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc5788f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x20238440861)) (.fork (leaf 0x17a2d45689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14224446889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39471865)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x19a324628c3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1622a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1722644b889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622bc54831) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8d9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133836))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021fc2f83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x13a2644a893) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c62ac51883) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1be36c6b8d3)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x6b056)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b869) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f45682d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x13625449883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x19a32462845) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d42a835) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae35469853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c6384f)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2544681d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ea2d452895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb255d2b8)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4f01e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x19626c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x107607262))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c45688d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1b627c4d893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae34c61853)) (.fork (leaf 0x1a228448889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1b22644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c728e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1422744681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea35462895)) (.fork (leaf 0x1aa2744a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c71867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1f23a473869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x110197) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467851)) (.fork (leaf 0x15a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e26c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3446784f)) (.fork (leaf 0x1021f43685d) (leaf 0x121812))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1422744d81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x15a29416825)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x16625c49883) (leaf 0x128820))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1b3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3b472865)) (.fork (leaf 0x16629451883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1a233c668cb)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a3144684d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1181e3)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1de39c578a7)) (.fork (leaf 0x19631c61883) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c4784f)) (.fork (leaf 0x15226444809) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xde19c27847)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10e195) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1722dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xb4561234)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d647a48f371e563c7c7898f071dee3b9c7698ebd1d4e3a4473d8e671cae392c71e8e2d046a383c7008df31bbe372c6de81ff1b7d0a864418bdf110109f63be827c84f728f413d426184c22c5214ec5f3028e20443e68848853710ac20c42979f5a3e8c7da8fab1f7e3ecc7e38fbd1f8a08da149c65b0cce1962148c6470ca20712147c79f0ecd0a360b5845a85172c54459897d04be1f7447e4085810a2c42143c8d10a821b64272428584fa06b417c853d130a1602140c8110f96212213ec9710a92160213dc331078509e60ab826d0fce222213bc36b06e601741d4815484eb128c34e86628263244c098891884e7057436385f10bd109c609a839684df1abc359825e84db2254447815684d7112c209425f9246097a134c2b905760512130c23d11f6097e493815684bb1a3c58c834507e20f1a12dcb110896020c0f3424b81d603b40aa424996ea1bea121cab515461062120c8b1116a051a0f8cb1103e22d940f6423f864e2c5c491891c847b2c5447b813b11f508ee15882ad028908e615b82b5028908de7e48fd8835706ac70f423583563872119c1ab1c3508c60d58e18845f06ac70b417182e234c210fc1711a5d08760b88d2c843705c4695421982e234a20bcc1791a45085e0bc8d20841f05e468f420782f23472102c1791a3505f60be8d00840305f467f41fd82fa33f20f2c17d19f5078e0be8cf883c3002c67841df8316326a0eec18b1931076e0c58c9683b3062c64a41d782f632320eac09718ed074e04b8c748303060463241d18302318a0c2c18518ad063e0c28c5482ef311c0c781771871073e0c78c34839b2c2430041cb954613e437d41c991662c5a0e3c30905ed071634a8ba50d2506d634c85f90cc106b60708b0e8357384c0008e14831b19845cd865e830f31b4637807f89f601fc58a417f8a2a2c5a0beccf502ba33da0bccd171a3204de5888137163105d66818b5f1a0905ce699863b1a6905c669281631a4d05be2a58b128197338466f8b571969026666480cb1995002e0058cdb1992332c068800b02f6062c66d80991916326c656800b0316025c66d809919ba33046618cb5195232640d58c8681a3327c5aa8ca08133332c6648c7d169631fa005c1ad0132062c64e817b191e061c63d818118d603440b8817302ea05e40b7800b1fae3f545fd400b801630220b7c16f182d05e60be8c2082eb05e4617417382ea30fa0b8c171189d03460bf8c5c8133062c0bd8097030206146588cb3193e328464d8c8b191a31f463f8c7718ca315c068817702e630dc61c8c33184e026461240d1988e310462180d1031906b60c5817b012e33146638cb5032232b464d8c8d035731d46368b4518dd064665a8c9f16a232820c7c18f18460564612418f82e6309a0c6c599161d062e648815f192505ee04b818718f1025e0c5818d02f605dc0b98c491896310c61b8c391866309c04b8c24831b061462c418b8302319a0c3c187030a05fc62d4187830231a20c2cc510006314a0c0cc5f02b631820bfc17102f631320b8c17502e230f20bac17902ea30b20bcc17d02f2307a0bec17d02fe3f547e98bf882ff002c603417d82de30520bdc17102ee30ea0b8c17502e230aa0bac17902ea30720bcc17902f63f4c7e88bf682f7002c602417982de304a0bbc17102e630a20b8c17502e2306a0bac17502ee3f447e78bf482ef002c601417582de30420b9c171183205cc0ba8fcd1f962fc20bac00b17fd05ce0b78c0c82e305c40b98fcf1f9a2fca0b9c00b180105c6607816f9616302a005cb0717f900260048b99001505b60048b97001505ae0048b950015059e0048b93001505960048b870015001e0048b79001500160028b39000d058e0028b37000d057e0028b35000d000e0028b33000d00060008b31000505760008b2f0005056e0008b2d000505660008b2b0005055e5868b09164905565858b071645051e5848b0d164105165838b0b163d0506576800a827f2b6c005413d9012001a09dc805000d04e6401800682631ffc003412b8ffa001a094c7fb000d04963e18002823b18bc00341178c5a001a088c629000d043e31380068217188c00341098c42001a083c5e1000504162ee8002820714d400340f38a66001a06fc531000d036e297800681ab14b400340d38a56001a062c529000d030e29380068183149400340bf8a46001a05ec4d7000502ee2688006816f133c00340b5899a001a059c4c9000d02c62638006815b1304003409d897e001a04cc4870005025e2428002812b001c24180048127001c24080048123001c23f8004811f001c23e8004811b001c23d80048117001c23c80048113000c23a8000810f000c239800080fb000c238800080df000c237800080db000c236800080d7000c235800080d3119c004406784ee0012032c27100090186120800080bf0504002405d827a001202dc13900090166084800080af041c000405581320012028c08d0009012e0448004808701ac000404180ce000201fc061000900f602e8004805b016c002402b80b20012014c02d0001009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xa160118021006200dc01580d7050a0b2c1498b0f16922c421b0c34508250d765c2841886b30ce420a43578efa0bbc14087d309ea13bc0a381570c7a043a175c2eb1f590d561758faa85e7267458b42ed8666037a173c42908350b163be853d0b0504a6094812b108d04fe19883bc821f1974087865a81b3036c09f815681af035c58b899d01b205fc1738b12856b14e42724287930a25c417b41ff84fa0a4c4c282f681af035c58d8b1d06722c6406f8b10827f0ad409e88468263152440985831096034c13640df963a112c14d40d7805a359c0198d41004a34cc0158cdf03c205f40188cb50046327c0c381d303ae077c6568cc1004231040bb8185030231cc64481dd195232f466c8ced040234540bc81711a7e354401b8c33039e31140c781d118e232140ed8ca51972335467481fd1a26085c10f8d3d1a9a35946bc8ccb199e33940f28d0f041e087469d8d491ac635d46c88b0f010a31fc64081d9194632dc6668ce303c6342c103821b1a7235146af8d711b1a369406b8035007a056406f8b1b163237dc00182bf06aa0a5c58940df961e021406b802d1ace00cc6a080251a6600ac66f8031196a008c64f818703a600846208177030a06046398c8903ba32a465e80371866073c622818f03a231c464281db194a32e466a8ce903fa332c6678ce503ca343c107821d1a76352463f8c8103b2328c65b8ccd19c6078c6858207043634e46a28d5f1ae2075c0ef8cad1982336467682011a26085c10f8d3d1a9a358c6ba8d8d03c205f468a817902e234fc6a88d651af236446d28b1b006200dc01a8033162609f41908e6f063a0c94777877d1bd2003458b82871ba626646fb82d71cb600f47418e4f004a008c00c8e410006056431b82c516320afc09d865d0d36043c34f8e071e82037c34f810f0d362c4c31b877d162e000c00a897912fa26144c182b7162a0bdc163813f0566246457282ed0261037e2c0857f053a03cc15283310fce1fb41df83bd02ae037c171814707a20fbc1f885cf1b7e35fc2f885f51b0e364c6d08d9b1b7636dc6e78dcb1bc6377c6fa8df31c0638047088e0f035608d471882ef051607fc3ac82fb0d1507fe7dc83311dba3c047c18e071bd2374c7868faf1d8a2c5c58881ff1166234c58a8eb11d3210e4151836d1f160ddc17941ff9f723b747808f831c0e37a47868ec5162e3a6c48c82c715e22a6454e8a5f1d623e2c0ff4297962e266458c82bf05de3c047d78f0d1d8a0b5c6a08e5b1d06359c6998e4f00323904001877d0c6e37a409d865d0d36043c34f8e071f060ad476e82a50fce1fb43fb81571e820b8c71980d301aa13cc27a84e71afe160c6df8d93162a3ac414e81471b0e15240918d9f1ec23cbc0838d9b1dde340c6dd833106960cac21c82591e4a36dc1928321063a341c6e78323077a0efc710836d1b963f047378f17040a3de41f783d106ee08646aa8fb91f3e34dc6ac8d431ada355c6c18d6b1b2e36046d98d951b8e36bc6e18dd305d6378c6ef8df51be6380c7008e111c1e06ac11a8e2f1c5a38fc71e8e4d1c9639646ed8e571cd637c47338dd71cfe37fc73d8ded1d2a38347488dfd04663ab47058e2b1d8208c471d8ed71c4e39247758e391caa3bec7238e631e12394c73b8f151cbe3a347908e731d523cb47448ebd1e763a947698f4d1d723b9c7ae8ecf1dee3da47718f071eea3bcc7898f7f1e0a3c7c7c48f111e563c7479b8f291e923ccc7ac8f451eca3d547b98f631efa3dc47c38f7b1f2a3e147ce8f91052d0ad606d82b486ab2c5c4cc8579064a2c4c18bc9710c6e0c5c32e43538d3217ac33143518d361a7c594434182ce0d021a5cf51075a3d4a1a0c3cb074a0f94200432d8ce219f432e432b9f2e10ec7cc432394a20ef218cc88b174a222218bc69f0d362c5c4bc897d130a260c58a82f7058e0acc0988919126a2ca457287a10607293c57b42fb90b6219c42542f3833e1072177c84917be211a176c93516510bae7d3816b1f510b9e58784bb05b10b8e36c86d7028d0b4646882d082632c5c34f8699058e04c40ab42dd8ece2f443b642db912628c442542d9961e1e7c29e85ac852f3e947cd829685af3db451e8f6e85271df429e858082232c5c4c6891a820b0a4c08286370a82044432e42b792e20ada142cb130efa0a12168c8cd028d0b1658b8999006600dc0128321058a0afc58c42c582b200343be8637050e0a4c32e8105022319b433582c5028d037e06f811102ad0b3e448889316510b362c08bb10afd0b2e4c2897105f104ee32d8bc30cb103ce079826d02ae04ec423413f963a2c5c4bc8983058e0b2c3f687e7028e055c36b81070eca1dac5458a830aba1e844818b29027e14da165cb17122623340a386d70ed619cc33882a0858f2af45618b28858b2044161c7ed11010b061b78b7d06e10afe51e827b171e0efa14dcb1d033e0a6a15bc97d130a2c5415782f6856b04ec0ab428b84b20a2a152cb1712362fa448a42a39c42378c0ff8df51c5e380c70881aa83ff0fc47bc83e506623c8c7108f971e2e3f04797836b06da0f441d383ad06f20ddc7b08fa7164e3d4c7198f9f1c7e393472c8e6b1cfe3a547558ec11dae3bac77d8f091e2a3c847968f3b1e9a3d747b48f751efe3e247c98f9d1f4a3eb47da8fbf1f8e08dc7e28fbd1f663eac7d18f9b1f1e3e1c7be8f731eca)) (q (ReplayFast.packedGroup 6 0x10e41b541d3924a24845944191916622dc0c5c26b163905f612983a906dd05ee58881f303dd05e63d18b1282eb048c0e0417185ca24a458a40c986720f4c1b5409987362c6204bc1590921002e0ba83d902e205e40c08d1502fa07740e9800b012e05ec0c58cf119be33cc64f819101323284670855b18dd026663a8c8d0132328464f8ce119be31f463f80c90b1a2c3a04ccc9b190e32646578cc10132335a0e9c1d3195207840658cbc83bb078406581dd198233640058cf287b305cc69f41759aa635441ec81751a810f660c08d11042e087c100c1731a79060610083d903b633640c081dd19850f6667781db19a633246658ced19c22d6466f41db830232fc65e8191030b05dc652418182ee074c655417783b60f641ef8181030a0f5c0bb43df830e31ca1ecc3a319050f5e62084bd18850f3e70280071c0d0c9e72080051c850bce1798b0f1e160c9c78642f39e160bcc78643c39eda0a747b7413182623e642168f96826304c458e43b79f7205b47dd41df9f8200247e141dd83a632bc0ef83a302f6322a0e9c1dd076e061c0e943b78746321a1d8cb171c661fdc71a41e783ce2c421d7c33104ed08266de82091b7d0e8e63e808518fd0e6666f8ce1072b175c2e88156872739f47488e931d063a1473b8b811cdd0e460ab815f02a90dd619d825106e90e3624f866287171f4c428438992f625d45944387918213bc27243858d1e0df405d815687072c541c08be511f90e0647a8b1486fb1a2c084868e86830aac153815486572c6c1f683c6862f2c3c2d880c1060716f40ab42fb833606740a242e7879a0f6459342d7964e088c0f981ec859b2c6c1ee814b077d046e0fa811b038501c60ce807085970f5419d836a858f0ea41d58154857f0d3c1a6814481832c3c2d880c10b590ade47b8b1480b7079c0f6805b054707dc0aa41c1837a2d040e0429d87ae2c6a14dc5d90bb62ca214bc4ef0b010a5635a86b316510a4e589863d0dae1d920ffc817028d00d6589877d006904c67cb8f9906562a9458a40d78efa1d9201bc9391266055a01acb130c6e14f43cf82dc806710e416a4031922e2c5a016c26d109500ae6b68d82804736f40fd8dbe804300c401b8023004200ac06b802d01ca00d41658025006607fc166800302b22c6415f813116250a2e3e98156845b24745d6891681cb0394587402d805a08b45884287962618dc3b6422d96322c7419980de83af2c6c1a283ed00d1075647f8b1482cf0ce414d413f86660b9a082cb1b068a03ce1f78068805b00b458840e78c7a17cc2f440d996360ef45c583c081872c6c1f6813e80d30ef458d403d9f02059c7c1402d80460094018803303fe035c01a802b007a00b401b802102b2030c00180691626036415f8b1881b318dc0878b1916362c5c0798a51027d01a66b38d411a66337c0f0817d193e31040bb8185030207540eb81df195a32d4660818718e632240ee8ca9197a336467682011a2a05e40b88d3f1aa230cc0e78c45031e07446388c8503b6329465c8cd519d207f46898217043e34f46a68d651af231f464081d9194632dc6688ce503ca343c107821d1a7635246b18d751b22000c5878ccb06ce039c1168ccd1aaa2c4c03482231bf2338c6ae863703c635c416e8d0b1b1a156c2b082071b4a2c6c10d8327063a34e458c8d45057e0a5c087865d05de02fc06c815704da1a6c34f87c7135a0b8c19883410ed60efc5708ae507a20412061c0c3162507fe3be8b1281e712ec179879f0a7a03cc05f80d30b710416594816b164d03ce19881570fce0a8414a83bc818700cc018803700060094011877d0c6e030c179829303fe1e7c29e897912fa260c2c48b15162e16fc2dd82b316320afc087865d02ae1a7c3f382c7123a24c4594800915ca0c0a061c031006e00d4019802d1ace35040128d330056337c0f0817d0046327c0108c4102ee06140c081d503ae077c6568cb51982061c6398c8903ba32a465e8cd919da080468a817902e234fc6a88c33039e31140c781d118e232140ed8ca51972335467481fd1a26085c10f8d3d1a9a35946bc80d718fa32040ec8ca3196e334467281e51a1e083c10e8d3b1a92358c6ba8d910032390401e800302b22c3c665836701ce0c84193831d064a33346aa822d0446338c6ae81e31ae2342c6c682071b4a086c69c8d451ab235b46c48da11b762c6458d80c306620c8a061c6370efa0b742a08b19057e3d0458b8105021e04ec58d8e0504fa3bbc741868b01e61df431b82dd0a822c6415f865d0d3e3e0c34d810f02762c6c6e98df91e1a39bc7628b171bd23ebc16b8e5b1c9e25e44be898513060adc1438317162a3ac477f8fbb058e3e2c1598e9b06fa030c0628da91b7e3b7448e8db51b9e1fb442d886705c6051c42685f30bea041c5438331051610fc15183bc81e715fc177829d05f603cc152833105160d0406083bf02ae0f443e387d3164e051c58a8431074e17d41b6437d962e0b1c0ab826d0fce222c48e881112620b8c5948ae50ed50afe15f8b1a86cf2c3c11380e686af039c587417f82ae1f4c47f40d78046035c0128035006605640018031006e05fc1ab8b1b057e2c62070cb0f169203821abcb1302630b2c3be863706ae043c58a8131050b0be45c182f482ff0a145894085810a05fc58743659d563b021b1cf1702ca3c621aacfa306a9) (ReplayFast.packedGroup 6 0x6a40d3814489a3094412242d580f60b52267c4290839133601d8151005d132e2a6842c899326d44db8146890726d423dc7ed08d911e658986370eee1102195c3d316360cc419544779e623d1a118cf271e0608c223acedf1de111ce75a8eca88e33a2474f41d183a239ca234ce5f1ce50f3e72f8e7887630f3c1d843f19b86375a1e1cdc31bb90aae1558dac876f365c6d643919b2e36ca10cc2191b050c9e6a28d5e82e705cc6ac42d79a8a3562117c20708f63a2a103c1d107e239d20e8c2d703a2081c1178e2885af0c9c73041d185ae074423c8dee85af0ad423b8dd8856b0ad423a8dc4856b0aac2398dae85570aac2388d98855708642348d84854f2dc42138b1108460b5a10cc205043235ba102c173040a356a0b9c13102e6351a13dc27b16350666155889b114a0a9c1c841938d4e064c0cc415b91a213b40ad86c90a1e0ad2073c15d136e1b5c07341e38f5a18120bbc1770905063e0bb8ccf031e0f0c673413182ee078c1db8cd0807b00f409843d787ae04c223fc3d708fd131e7a68f5e898b3d3c7ae44c39e9a3d72260cf2d1e7912fe7968f3a896b3bec11a44ad9dae3bb2255ced91dd512a676b8eea89333aac76144979d5a3b0224ace7f1d29124e7408e9489233a0474b448f843a39aa0d5cde3035512366f281aa891736e46e744899b763742243cd8f1b45002e0058d7a890b002c6bc4483999e078a0bbc48302ee329a241cca31975077e7d881de843f3ebc0ef42179f623ed2100cfaf1f69028e0518d62839f028c6b0400b8146002c6b24181839e3522051c4830402087c10b80a30302344a241c1cf1a9d12060e78d4a83bf3ecc0ef42eb9f4a0baa098cf95026111fe7c9813088033e44200447d9f1e100201ecf6b00790f5e7b4803c87473d941eb43639ec60e8a11acf09046908ce783823285e73c141b182f31e210d8e1b18f1c88f739c41f8c3271cb90876717821c843738b410d420f9c56083a1d8ce27040d0c9e11783f1064e38941d88e36864f0c9c72243f19c9e39420d5cdf5035507966f981e483b337c40ec43cf9bda0742117c479045e0f3c6f583f11bf50f3e1e78e0888f3375423bcdc108eb36ac239cd9508e33604234cd6b0433355c102c1731a85078e672818e82e70f0c0b98219040a341c67181e282e705cc69b43c3999a0ede6518cb6830f30cc0c342379862061a0efc23703be0edc7df41df83be3f1a11bc23707860edc7de43c383be3f1201ec03d1efe0f0c7ba403d807a3e221ebc3d71efa0f0c7b943d7807a3e1a1d1c3a31ef60f0c7b843a3807a3e1211ac23505e63c5211ac3631e4108ce11982f31e2508ce1b18f1e846308c41798f0e84630d8c78d421d843a08c41d88e3e84630c9c726421d9c9e396210dc21b043a0ec471e421d864e392a10dce4f1cad083e107821b076238ea10dc3271c91083e7278e54840f081c10783b11c71083e1938e46840f393c72941ab8356081c1f88e02840f0f3c70841e5846a07941f88e0083cb0f3c70741d9846607641f88dfe83b30f3c70641d1846207441f88dfc83a30f3c70541cf839e08740518d0d041d073e0b98d3a831f063c10d820703ca34220c7c1731a71061e0ec83a3030e07440c781cf07ad10667bb839b1ef10fce4cc8b16825f112c58c405b80b62c42038c15b010601c2086c15d029e04bc08643bd96261e7c1de438d8d3a0e321c3c15b070d0a5e2a08296863f2c645668271162100261f98009063e11a216ec58317521622072c4191639038607080e482bf0b74589409b82be026a237c4191639104e2098b1c8837106c58e4397872e2c6216ac2d5162911b600087c488c705ac56f4005800a203a0b6c16d08c511ae3b28b1288cf23f458a446592362c5a230c91d162d117e47c8b14848b0004122445d91f62c5222dc00309a505960b289ac88b3057408642d385a62c52197c165065d00be0ac802e87430e8458c439f873e2c621cec39d1631050e0b1814280c7000c03143c5878a2c6a1dfc3bf16350f061e08b1a88af05742f441eb83d62c420f6c1ed162107a60f48b1083df07bc5884455878e2c6a227c16d15e1113648c8b168893244c58b4447950e2c72222ca8b1639110e5418b1c88831dac589443f95122c7221dca851639037606e8b0e882b105458e44318b662c3a216c15b09c910962db8b0e884316b458743fd8eda2c4a0fec5b1161d076e3b38b12830b1d8c58940d1801211a2051c1fd014633a40658cdf19c233ac2e18ccb199e32e40c28c9f02de3282051c3fd03b6332c66480d103b633241fe80a3030a32ec65181d90746061c0e8818f07ae073c6188b3b1865034665a8cb901a20612051cc9f0146328201bcedb006e3b7220fcb130eca2f1c3b4429396261df41494417815602a40a24315862a25a417c42c5894a0b12207cd670d4235a2205c33d0289038e0718b0e880f056440a84b90921101649e89431651100e1e28b1a87af0f5c62241db83b6334a098c1311f3910060988f9a87fb076c66a4187830e31c21d1c3a31901070e0df8b6103850a7e741829f1d090fe676d89291db90666356819902ae0fd6002815487e337e40bc8df687d337346d88da887cf3a0c44b8e8487bf0bd45a782fe87b31e7c3b143bd8aaa1d8a1cdc3f116310e2e09a839e85cb0fbc1de426b84da0e2c0ab41e195362a5459441dd84ae))) (q (q (ReplayFast.packedGroup 6 0x148e0518d7689831764260421d8bb23ce210dc21b0a46087473645c7843639a22e0c21b1ccd08ce77c823288a7114c588456f855a15ba16acb1508720b52247cb130f3e123a18bc08d062d164e04f85928af32c6c52885c708a903ce0798b1a89cb13945894483919a120a2bbc6c109e2132a269c4d316350f1e1cd83c687172c64225838a8683226c1a088a50bb90a3e24e828e827b170458a413982722c5409e85790aed0cae1958b1a864f106419340e3961e02040714623954610fa310c3470692051230fc4a1109d0afe15f82448c3b2a7c58e461b963618661e983be8c2f3bdc119456b8ad6055a30ac8b316391486303852086030c841804613890212fa174c2e9162e0fe458a4611961e038c59f83568bb73b8c179c5db1de60bca271c01d002a2c44151808109c5150e34e8542823b04740ab439f803a006c00a82a3073d0ba676d82e91db9183e6708cdf01ee16c4587460d86962c6223ace8317023a12118c475046107fe40c81fe8c172c3c4c984208c132c4c0c28bb30881026658c83ab025a02622d6cdb11b8d161e25285ac8a1b1764286452f9546161a1cfc24b0a5d0a8e0fa82a2872f0abc217841c80cb0e5c032839e81cb2c74225819f01c9151e46288c9028d0ebe21c8255075d101e1e88546851f18e4203428d92e212942c141ef851e2c4a0cbc1ef051906560ca8197164d18162ec8f368c0713d40ab460196320fbc1cb45fd96320fbc1cf45598ab2155c0a345f5810a11222f6c04901c117ae3bc84f90b0107be4948b1683d72c440f78b4903d517a608c836a883f2c4c3618777083d179e3f983a08bcb2894002427d894a09f2025c1ad009603722f1c3e71d190c0e18682b305ed07f62dd830281e312ec0fe40ef81de03c45934359963a10a41ac45e187a607722efc42b0a95135e11d8512896f154431f84b709ad0a3e2aa828e8bbb058c0ab459d962a2a8c2c545079486224c29644b5962a15e422f44a796261524574841e891f14f41fe4237846e141a1ebc23707ad12062ce84b48463129c2ce823086c708dc1b142f38b3a0bca20cc41909010ec629183b0841f148c107421b8a46086a103c523091d073e20c81ce830310640c040a38832028a0c3c4190a46061c10341d1830e106429181d0855710640c382aa845f061c20c8523045e3a7a0b9c187083205ca15ac18708320ad46eb42198832061c10c42058832061c10241318832061c09840cb8832061c06544878016121a23fc23708fd00f611b803c874708dc1d144c1894e130225fc4a7097d08ce2ce8232846b167477e82348bb7129c79445d9894e3caa2eac5410a8a051a2e7c983089d09663ee82591629172e22883eb064a08ac0684133826611621ecc3d91625172609a81ee8b8f0cc458c45c5962a051c2df87cb056d170e0118dca862f2c3c04784af062d16de1c6849f0d3a16da2e0c45f17a611722dfc8bf1182051a2dec6630b6f2eec32e41999d06066474245b596360fdc0a880688b0f25b42c345b382f22c440cf81f085a72c5403d843905a516c667085c319bd16be3cf86948b5b1e1c32d45ab830e1064102840f005516a61df8b8f078116964c689628a7714ec58b45a39626076c220855105c5166e14f8e770a4b396c7314485902220540a3400b883212142928d550312166c0054525839e002a0c4c1891a81129e58d8f23067e3c9220ccd030246341211bc4191635061e0c384a7046d148e29185251629167678089851dfd166e0c080a288cf119c58a459987da0f222cbc3ed072d164e027858f807200ba2c5cb150fba161e27c82b68af32ea40ea4577827a04e422f44b1961e055c25883168aeb0fbc1e44571946e17fc09d456f84a215822b5c84b027221222b0c2670489157e1ea83be8aa70e6c442454f912a14aa2a5c44b083906d634c85f9036a2e7c331454787962c9a2a1c69902ad063e7ac8f5b06963cfc7a241779e8a3d52065c1770196063a29fce631ced072e3c381ca8313359c0c48d68845b08b458b4099963202645bf839e8a77249c284844c8a733ccc7a245378402087a29acd670d5a35a2081c42b0839035608180d508b914ce090837081b7075406d82b68a631f2c236452f8102026a296c88517b2221a295c4a3147a140a294ceb11d71149e6b386a71ad1149671082591c45148e71087dd1c450e961d383a48a4317ac22b451f89762c3a28ec457028d146e7698ee68a330c84587451787da115228ac26d02ae1f9c4454513861a0bda059c65b01661982288cbb90cb9143679b8f491eb1142e19083de82e305c40aa450788fe0e8c175847d04020d5410f43a5874a2c9a205c40b1635140e4258bd31099140658b825f02ae1f9c23044ff89da10b227ec425175a07f20bfcb1504c2097c27b817e88cf097c0ab87d308cd10c658785bb0a1210c227dcb150fb62acc15b44eb92fa129427c87870b0113863be84e089d3228c44f8b2889cb1ddc14340a7814a029c0a244e383d62d8c0f644e18c6e1dba079c14901e5137e1cd83ed1101025e24d809689bb190c320814689b719141df438582960512095c881110a04ac1c244d98c7e18f40a344d7893a025a19bc337066a051226ac7770c760ff2269c3d30815035e31d80d688170efc5b4845486770cec205436982420f8412b81dd17120da2126c24d048904fe09f8b1c834f) (ReplayFast.packedGroup 6 0x36e06d8b1488f722c423d45198a92146228bc64f1639024e04a8092875f145c58d439387262c6a00cc01d00320eba290c33102920f542ba43e3867e26f2187c3e3061d12be2578b14896f18d42904335866a15ba1f8c815096d073609181cc876b194c58843b187e20ec21d9c3b3076a092a2f6c9690b49089658780ef044a2c9a076cb0f01da17b21cac57f01260e52372c04901fa06b220ac42b08291b8e7738ec51da51b8604180dc80e301d403842b5856a0ec21dcc3b91ea11b7e6e383c28ca736a432942b39d8a3b3a047cb0f011e0aca36ec2af038d08e62148239083500ae015839087e30aac01183f0884b0e8c1b184248d273a3c349440199c203f466f4355807a0d8c1758401042e0d540ef442799be03fc21346db95462c722c0c581076118c63188b108dab08747a44581876e0fc2058c0b10b01178e2f186928da739dc36546d188660e9c1b646cf9622008c6e34221962208840bd43bb9bbe0792187c30f07751b366b8868a8327064c6b446cb9d1a1a4a0d1c1a3034a0512364ceb91d9d09ae4be826a8d8f2dbc0f443b987723d4a362c02b1b390ede01583b68d8310041aa46bf9cca39da35ececf0d773a343498eb8862f2a7c18b46b99d9e176a0eccddb03b11ade0158d9d1b61109e0808b268777084c21343b987720eec0aa426b84da09aa06dc7db153e036a266c04d013e1332112c225035917a621585e88d5b051c2bbc50f0aed1a9e14f8e5a8d2f0c4c0b6447188d211c234ac92702791a3e58e82af0c9d1a0e2f985d489d33a0c2748e848a772c5c4cb853a82731f9c09c88828cab1a642fc86628b0b07f416e449f8d3a127c32e45379ba619e2058c0b10b09140e2598132896314f42a484b089f726144b682f888f71f3c23d44af89f213ea212c03d080214da18bc7db056d04ce2ec8260822b0454099422f961e1e7c11742b383fa0c5c2578bad084902b605680b50d1d09ae28184a104d5050e0968142847b048415940d5847a03540ab402f92fa1712010c021005d07460e884708b8702b42bf453785d60d5429b447d88fa0d52159c43d153e0daa11bc2b30d0608da2d5c5c30caa16aa238c2b308e11266159849886cb0acc1b241d18caa170c0e842ab8caa170c15541738caa05ca15ac6550b860ad210cc6550b860862102c6550409032e32a80ca8057170c01544878b86121a005c5c30016363c6d242eb8d060baa1aac68306a91a4e1598ea28d1b170c6c5468b8b86361a343c2b31d4d13ee4be84fa805f0114017441b963a106c5b9841489632c3c19082f485ff0bdc5a982fe88b30484215836a824f049c22c4431882e0bd2117cb0f0a7a265c21884b0830f170c1598655030e11c423a822e8c9b1934272412b89760304095420384062c9a1e1c3c303b1017e02f81548d0b2c7445d862288eb11d4737468396323e7c2298fa085673a641598e99162e22dc74d42b3962a0acc74d46819b6e0fa22c4c585173a162228cc16f0a7a146414245c39afa06846bf4373962236a46da85c2834306845884359963a0abc1ac436f86e62d841b7467f8f1a057a2d1c79f0b4519f63028f488cf7206c40e8146870b05341c2467987e20ec233bc339085614ca339c32101420be21e0c29d078119c658d833909a519262a486488a8f051c2a3846c857b0af417a410d82320432333c971130a0bfa32bc655161e33242d88204826304c432acc9f02de3282329cd9d1b6218c2328c5c11cf50e0658a897d09f20e02327c42906720d645b9841a8a670f54299464d8d7e1b040a3464b823e06f2098c131019616c466546498efa076a2c1c14f02a209a218dc31b060e0be2197c14d029609a2154cb1d068a039207dc0fb05520cba0bec25302fa2d841b94277860a160a12ac15504aa09da323c1d91b8e376a1a0ce8306823a12297c52f1629148e58a84f90c8d076629181d88763148c1d841e58a460792246c523091906ae29181aa830f148c0c341d18a460742117c523045d191e58a8aa3056d154e1f68552808702ac026802e8083010402181e68a1b25f42528580892f2c7455188b3088d0e4e1fb80d8846f398c73e839309223a9c24b8ebd09523b4c3098ee70986185c286823686e3047c1d583708c7f0fe4763463984da09ac2518502867f0cfc58d463389761e7c1be46318046371a08ec0b3023a1982213c42702d9165e009800f04d1075e58d851716ce075a233c663173e1982049c08f0126119a22bc59708ad14ee29d85008c5f1dcc3bf8b288c0712cc34e868e884318b40ba426184c22c5202ec05d06e50e7e287842084c3180c130407780ee0e7a2eccb15124617622cbcb19026e165a316c1f903e62c9a308c0810c2118ae58881f5025a07aa1ffc7710f221102138cb1907fe09c2291cde90f1a379a051c523014618a46ae40a3814635d2314cd671ad22db46aa45938a8a025a289c2af0a250d2605a81568267066c1a48132837701ec10881bb16de06e2131c26304890d8636186c516222c7422582af06c109c658c844b04e1145e1a285168aa305342c9416782ce2c722a6c54d0aa2051a313c6990bf61982312c7f7162d17764698b168bb31f6425a4583861e2c9a244c4891b6a36a2260c9691176258a069c58301a6160225fc43d153e0392240c481098108d611a84c0841f08d425f41d983b2083a0e7c1cf1ae9)) (q (ReplayFast.packedGroup 6 0x2c7457488bb0875141631b81b489eb129451b866486030c3418040c5817e031409e447b890a11ea24bcb1b068e03ca246c8950c3d0ad66d482b48087010c0a2445192fa0a5a218c331058e14ca13dc3ef04f50f1658d833107de0f12216ce5b0de1105627a829887d3141421640dd810a169c06e43e38c362c6a0f0c1e10e2d0e4e0b7815e869f128c2de434d858e09941d0429992fa12942bf4225823e0eac1b6403f963a2a7c1a640098c6e0d3c14c877d161e00241128b1d16320cc42358b11007e043420b8001051e0b8a1c8c8130bd90d3e11280351639085e3cf84e0842b0f4410a821685330a641988b18853305bc29e8b11007f2c3c1908053044e012c07083f7163204d401f82670dc2060c31b86a1069e100a01fcb190e360a6401f82c6869f0a741ea877d094a1972092c97d094a0d3c3e58124869f15043be84d90baa041c32d4125824a21221a6c4c908750b1608c81c0846f04640a242258726160c1128339034210ac588854b1631017602e836a844b0fdc06c8009044908a63be86f8844b160c25880d683c709a421841cd86ca12a20d1c98d0cf6258a094c77f0451029e05382f68083150c32e400980121df465a8041163a068c2ee8f6115d23bbc5e88ae515c211441fb8b191e821c441c98331065614840a8814f0352396c6a0823b1ba612944be8eaf162e3b14087865b052a048c0948b0f1996014c19081e3044a298408389cd027a075427c87cb0399089609884190146002c3088da109120bac1fc834b1f162c742238497087a2a7c6c9836d1e5e366c6db83e90776170411b81d9072216ac6708cdf0c1e03f4163412992fa129438c82c50b0a16542c881290549078e587831f00c20d32004c00906622c62004c041163a068c574834f161e19cc050831b07ee01a422a8313161e0284190805316320fdc1e58b110012089c11286e1074e018438d41cd87c6078c0e6440d8d3a197a1a7c041163a0fdc382853d0efa1e7c0af41a383460cc458c41a3834612c43be83f70e0a06a4034814909a61434252897d09ea043c32e82dd016a055c3e982ee8347068c1988b188347068c0208b1d15d20fdc382850b161e1df43cf815e84e32a8c0bf41a380822c74574850b0a7a2c3a020c33900822ba41fb806904e2160c2da81a2869b2c4411386e084e311441384295924a0a520d1c1a3082909c62468b188083010458782710e060d341a7840d08611c0e0208b0f08a20fdc034814f0b0610c42468b1884e30ce413882b905761c0a138cb110856106a0f1c1e3137d06a614e845480830ce429e877d0e1229e45368bd108a20fdc382806907fa160c0bc8b11163206a4246844b026a0fcc381804105e906a65888b1904e212343128703089206a404287068e130ce438445858a7a1df408785848e131c2415c82bb0e0516163be8584821b066c086472192fa1294177471f8efa1c7a0dec1c1037a01fc28645fd963204d42fe471f8baa11aa228cb19066211445bd83f708a908a64bd8228852b248412f84a305291c7633a865c8c472c74361862288a311444be84a504b20fdc38782ee88a30cc458c422995c22a64227420d964e18b410681be8013114411480088e372c6409a839c8e331df429e815e8c17182c26a417796323d041a581768e2f118c59447158c760362389c4f904f91c4631d83928e1f0a7422a46ad84821ab2380c1510e011c3635881d28e173d841d14295852a1972384c42b0672106c58847079622112c09a81e68b932c4422585c88b5b366c2d681d88c230c9c20786cc81d72c3c07586108d6b07d435a47058c7601a2381c3f70b6a1c0403446e1961e05440a78145082e1b82218c32108611c060a781448d6b047c0e045618672115205dc6b5052a02d405d81d30ac11bfe58780eb01c51bf62358bb508811be62a4846a83cb371c0f246e98b821ba224dc54509351bce09886f28d0b2c74574868487370e6c58d438197c20e0237bce9109311bd63ed84588de70c9c366461b8672186a378ce6f07ce11c2305cbb70881098630582608d1b08ec34646ab84be1aac0e9460b8fa612d228fc51f0c151bbe4be85228d2f2b843bd8440842f10d434b41df842e077a376c44d17b200c22c9c1a10d86104a28ec26d0a390e5e0cf8396884f109c670439f8f3e190426e854d073d12e625c85928d2b0e141df44f789ee1a52047c08d011d1a9677182328603028418046a38b8e39ea28ec4b3110d14561368515096614b208bc11702ad0a6e26e851c843f338414d8cde822b052c08a42018402087a15bc4ef056d02b605681568bd71a8c3528b28893725f424d85ea891f1de424746eb81960b5a374ce7b0dcf3a4431a46cf855e1a3618482fe8d0f3cd47a28f5b074600f41008687043d1a2e12f81d48d0f1b041b1834b1ea9155e72d85568723364c6cd83910d9d194e76a8ee68ac30e240b24557879e0f9c36543559eaa0d52072c33308560392232c5570bd908260d4820884b7249c232401d803a020402d42099622089c12d42039b7a36fc10482028327064c6b3448d8572158210dc48d043506ae0d5821a840f123410342eb8356081a10bc2eb042d0806175820089331a1c24c464f8d0e3afa31ac6871d79073e0e7868c8147028c34641e59bc207922b7cd730d15097614e825c847308e458e44b182de12c218bc3171629) (q (ReplayFast.packedGroup 6 0x1b342b7862905ad1d0e33c840f076d1d06015864703b2008c39e42d5861a0b520c4c6cd0312032a0ddc4390375096e58b850904b51aae065803519950a1e3be82868bd724942f586aa869328dc1a44405880a150a39fc60b06e51076225819f08390ece3c383b2893b0b5c1db4349893a0d222cec98d0b391cf66d383b68d2b2c6c1ee86948e772c446d480231b62079223dc47b028d00be0178b148197032c366856f0c521baa39bc72f0d650e061c08b148de7350420786f287031f6c5598381095d168e24385a28e670c9c305848906e61cca018c031162918d674986348c9f3a4c32744999d2612622e3ce910c9d12462e384908e5b171c73e45c18b8212420eccdc903b1073e0e78d9e8cf7073c6d0400b839e002a051c0a31b3d182e0518da0864f028c005413182620c9a20cc1310831032e065832685570a741cd84548123024439b421984320aaa0a9c1530c15151e33d85468a630224298464d8c9a2c4a232c81308c9177e1e9872c8807100c58d448d891a2c6a170c8c505c114362868b1c8607231c18144b98666177a046c08b011901c6054807080db26dc036402181560082060c815097102b606080ac8b4b204c2d24739848605fa39bc5430bf2199239ac53d19950d263bb83488b4712242d14733877606aa2d1c5a303551cc65888da90046122a397c0cb083103d65888da9004603d202acb19066201522f4c8b3162d170e1f5845480e30ac4038409d813a170a22fca6914ca18221e4c3d5070a0f221abc04f01c102fe18882f880632c5c459815704be117c05f8030835b06b41f9835686870d0c2f443f58c1e10041fa83988e5b0a7425282ee8e5705e42f64045961e0554125804501c11ca60cf81028e4f2c4c26e848e8b0b155457485848e0f1974091829d06d51a4e2208bb707f9100e1ea814908051676409851481a71294069448d87de1c1a234c645080510de2ee8b1c883b10bc1fdc34508390ca6365869308ea11a2068c32907f60342185cb130a321de42354213962a22cc2ce407592fa1232019cb1500ea00ca0b6c43704260c2c0b64725905620e4442411b8422046a0fdc1fb1621188e58e88b30c450d7658e819f06ba0d1458d472384be12d21d4c3d507511c7e12981548b7312ec2dc471b862219ca11ecb150706117412c823c8e332a4c59444cb8db2132a359cd55081e0b2a2d1c373077516264c282f68927021408843eb87ca0fac59343a986721aca0b8c5a302e109962c48eda80ab2c6413283a900a91246248849308ea39ea078c0f1161d0b5e09882d68b73265c2dc46318c62076238bc19f16210b2e6ae86cc80db01b403e80890dae0b2a386c39b0e111b4e25d899f149e0a82161c99705861ab232ccb130f3e0a1a0bec17d05450b864c687ed089103d66da8dca813703d4170809a8beb39bc1f386d28a53129432c43c387f214a21aecb1d08960d72155c2ab00460f0a27ec4fd161d16262fa8edc89e713cc2c4463d887a10a421d43a58c7a0e9230cc4a50cb509be137870c824f186458d41138226049a2b8c7770ae102b631980ac8a3f2c3c3cf85550a3d1c460a3848509711c2631d8068869317fc1a447078662100a382c123024204ea267c2af099d1c0e19d84d28dfb13ac3c384f917620a622b0cb1b07a615821d9c4a50ae10c0e4598303162903be1d980ee8a8f051c3f685468df30684361818a8ddb1bb458b46f5806e000c0b8403f963a22cc01f46f18faa0bba377c3d507891b1e4cb83188a63121429841e78d8e079a1a4c4d90cb50b7616e80d30691113e4be8aad14661e0422746b384b21bd2145cb1503aa031414546978b060412180c2af060116164c985848cbf089c02981828c370dc45bd822488a7114c58c4097902a025a22fcb150116024412f88b308bd073e0e78d67014606046a08b6b1ad1010641087d31046010205dc6b30175098658a897d04c1119645a84648bbf067c2ef43b5868a186a10cc2190769010e38080428b6b08642da451d8e3e2c4a046c08d0a390e7e1cf8b0e8cab0ce458d42178a7a085a114c22916250e4645783908c871c6458944b98c8612e2247c48f162513de27b8b14888b1a5c58944138dde2c521aecb1d06ba104a21dcb1d088a2fa421d4185830a2c4a06ec17901b904a651d8128821b0cf408645778dfa2c4a072c0e51639139e45a857682e305c476d43ff87fe2c4a1f0c12107c10fa627383e887c30f840ee4639963601a45b384548c3f0fe475884728c231df430845ef8e0204122d1c163006d06362fd818c8743168c58942cb8c0e17bc14d41e988720944165405596320e845b2839c80a3015402881e8837307dc0dc461b88960e5a0b8cedd05d205c22c3c77d094a196a067c0cf018d0e962f8858686db0cc41d282c0837301e40dc422184a20db20edcb11033e08820c2c1db179606122dbc77d0c6e16da308c6370c4d143654f850c857f0afc0a245f78c760efa2fac92f126e2ca21a6c7870ca9098e58c834d02a9091e12382628bdb2c4c36184788b6b0ed40ec427d80fe01ec13e43578bea0d5a2d5c98d0585169e77282f28a5f2c5445d852e89931b0c0a384c90bee0a6a1decb1309ba0ef22cac7910f42074a165c1210595161640984c08aff204c31c453389f225f448042df84ae0b7a0a1c1550546050a1dac1310832357436683b48a1b) (ReplayFast.packedGroup 6 0xd222d4c64b163501f603e8b128a631a5c58d4087810e14c2126c2ad049916963498b1283cf079c58843db8b522c6a0b6c3db02d905f60be846c821b169401a8b19161e2c6c1f78b1101422c6c08680d902a2135a160c29d0581169658c80e51621160e350865c8aeb2c6422583330bfa160c1ad857484ab095458d459d86ca12aa2cdc7ed0b35099601b86af04c9157e72d855e84ab09541988b1884ab09540798b188543265c150411788ce02cc08b42558c6e1ddc12a459b932e22222c0c81305fd082673185f51d7101de588813504110146588805100ed15ae1e9829d0ad515fe00587308adf396c73783e70dd115ae4b4857e8abf398c2fa454787621412297c3d30919149e2e387450c9d148e67085d719bd147673783e703a111b673786a308d9141e1db86790a0b399473b85e289f710ac1b844f187ce07420fdcdbf03f636f21e2cb1504be0f1223ccb19087e0cc4229806488db0f9c373440396360fbc1988402879f396c2ab83cf0c9d060e1f7814903050f1627888b5027909a613484b8870f2a8c4598900831335740c44363946219721a7c6c3163902366d4808d16210c66362873a85e73ac437342f180261a32172c6cb0c9d0b863bc8ae11536173a107c9791122212a07cc549041d015e58a88b300ad018e07c8062841f2ba410741ff83fe15aa16fc16f08d50996132803682fb1a8c0be427d9cc609f216ac40f0d890236362808c851b1b1401542658d62099213ec72d0e8d00b6087802c84e32c6c1a282e484ab17fc0fb425396360ce42af423f8bfe13d200ec6c11ec20d8a00acb11002a0072078c81101e108ce1c384ef121e2402107c8c70ea507d621c82de83df0b1c2b741ed9aaa1cdc0b9851c83ab17a454741cb962236a40118580838b1bac0d6c79f199505f6373859b0c6903f601185ac811b36c4022c0230c8d00a62bc859c804f009c58c80450672037c58840279632011419c8b130052009c0ac863b15d21df42a48293094e00d4324807d028e2c445398b0f08961ca458b82e105e20372022cb130c762c7457480450451012e51b86270a860d3c0ab4045962615240ac8b1d16260b8c40b88d515d2023431d81ef161e00a4013815f0f421e4407e808d163a18ec0af817916262ba436181ef162206845878029004e0c8458b80e1009605f413e843903ea011402a417d963a2ba41c88b1481fb03f457483f312e2258a07ec0dd162e0b844c687ed0b4a2af418c896f059d015658c83ed00a90116587804502aa03f4146408d8efa2c4a03ac37104a9015e1388b14807b05e40f6400387aa0332000c00100062c5c3f688cd1632021c03a87cb0a62299c58b88cd102200f402b407596322c5401ec3b51621000658c80010f962c541da8b1080032c5c466800310221fb42368a7714fe29bc0788b19000205f45888023162e0abc58a83f91d5e0aec2938b131e5e3b1458c83450d2e355403a8d410c6e1aac01e84bb045a1b4c2bb8507124a023201ecccb0e5e0c9c6e983e71cb62c641a58f411cde36a439882eb092a0d94254873f077619443738ed31dce083c261803d053a1c820bec4b91621042e16a8b14819b05342d4408d924218ba03ac3d5065e16a201ecf611ba60f9c72d8b1906963d0473785a90bee0e146a086eb0d8a36c43238e631cee1b2c75c8ecf1dc608cc3028f491eb20e8c01e82010d820d8c0bb8f3305e608a4777405b8eee141202bcb1500ea1c8a018c29d0789000e0018b19068a049c31d856107362c442258811033e133c58a87cb08561ca458b832f01e200c406486991626048c3be846680631fb458a85e9010e14c4408897d011a299c34540038eae3b1412b8b15162e0fe47578b19068a049c6e9832f1a820604338840f0d561cfc1dd87331622000c0118da91b26366c6d8864709220d942548e6f0d462c4c12c8d551ec20d2c7a0806f010e02243be803519961bac1db86791cca39dc31a85e31da63ae47738ecf1dc608cc11a84c3006201bc0438089094e29fc2a340319dde0bcc10e8f491eb20e8c01e82010d820d8c0bb8f331e5e26d423d400396320d1409387570ce22c4c12b8b15162e10442f482590c7615841cd8b1108960f4c55187770d8618cc587805704ae2c5458b87ed0bd2021c0018a6f0a61000e58c8345024e009c01486710ac20e6c31d8257162a1d5c58987770c662c3c58b87ed082217a412982591622112c0668179035a075458a8aa30a5e148c01884fb0006016a066cb130d861ddc58a8aa30c0611e457480310d3217e40e2810b09f21bea02bc26900ae07ac06685f903f6072a066c4f9096a092412f85ff000605f202dc0cd00b507563618777162a2a8c2f485f909f2148c12484fb019a16ca018cb17162a00c412f823f03aa261417c4633962617a43cf86330ea2180c29d475796320d14588844b0e511d5658986c3091d00b6069802c8ea725c42d2475194da29cc2bb40a78622029a241cb130d861392078c7cd090502b658784bb015a03c23a6c97d062d0a1e1438b128c970fb422a44098dee1d1424c40a5814a135a1efc40907bd0cde0a28337023207720fac1f50c951d1e37386350e8b11d473b40ed961e0c8407642b7962a230415b46cd8f3e2c4a314c40708a9147620786c483ef28dc30c407d80fa021c36c851c82fb07dc163817c8adf0cc41b741318262))))) (q (q (q (ReplayFast.packedGroup 6 0x366c6d886470abe3ae47678d55008e176c0b881dd02e5082e08b8f4083d300d458741dd806a332a08bc6d50056045a013cb15004e0ed45884027804e2c4c31b877d0b6e2c5c77781dd1d62355465a8d4105ae364c1c48d9b1ba6103c3a0841901460dcc1dd846d1d8a168c20d8365091639bc0e585051d723b3c2568617046a176c7b0802b043a11fc100847d07463d6436a8f4082e31004291817083cb103c6a08d55196a06e41cc85fb0d3228dc29441dd806e28dc31341658c0608740b2416d82da2c620dcce6f09e104ae0958b0e82db3d04137402b86962c62013c02b004e068458a8359163500ae589802b01f22c5a015cb150056026c58d8b1906962c4458a83b51ba63ac46c98cb50712366c20c80a306e6009c589873b1622008c6d48db11aaa350416b840f076e1b7c23683270436106c1b28bd11e5e39bc7b08f410a0d026e21c8369163100ae589802b01f22c5a015cb11163600ac58c8b15013600d4587409b8b960062015cd93196a0e246cd841901460dcc0138b130e763ac4193821b08360d9436c8bd11ec21b5c58d87110002396c58880231b5236c46aa8d4105ae103c1db86df1dde00aa03cc66b0a5900ae7978b191e820d2c18f4027804e2c7458a82af1636145c5884027804e2c4c0b78b150efa19642538b0f16222c6c0558071067600ac2f081190d1900ae58c8eb11b2632d41c48d9b16261df46d48db11ba62c4401186470abe3ae420c80a306e60eec2368b15094e3bbc7b085a308360d94797834b01360e2c7a04027962a01e40158b1b163a095c1e983430dba2c7419c8b110472009c1f1402b80562c6a04dc2af097100ce58a82b100650206758838b1d720f9c365402b80f22c5421c802b06d22c62015c0791d62364c65a83891b3610640518373064e35546a0840f05ae00ac588802303ca086c20d836516262c6458b877d0c6e2c541e984a50662077409186630d3210e41b880f9162a0ed42078f2f1d623bbc76284a90c26374c3a0846d0a36185c7b0835a80f32c6c03c8b150d1e2c4203ccb11075a2c6c58c844d162900660b683d5003204540f48121087201c41c28145004210c4151808100f206e4105809b06d9118e7a0838a889b04540f48035161e01c40018144875b2c647588d55196a350416b8d930712366c207802b1622008c1f38e6f1cb61064051832706e6081c24a8365163607945898dd30c8e157c75c8b150efa129c1da8eef069615bc7978f6107163d021b8c0370dea127c14e8370873b12ac2ed861302110c7e758831e87173b142458ecf095a18ca1c4c4190d650d9e33d837286b73d0458c8f2f069618ba1aac6a300a10c7e7378ec51cc611b473b84891d720f9c365426784ce0e72125cecf049509be263868684971a940a9c67d1eb20e8c25585db0c263ccc10e8f4506a9019620783b680bf2c6409a844b0716019402f411d88da146a086c3e70b8d01461f386f6808f3ac42d384730e8610b2002c005023a011c588858506b5011e58d8b1906620fbc5878005162e0474457826f162204d40238b1b16320cc4588811d080600243bb826f000a2c5c4c6835b10262ba400084c108ca156426c85f108ce041433a8152808f2c743428ae91546114c18f8ac308f217f431283ab0496047409a8b0f044e2c6c20180a106620014094810d008e0144163410d8eee0fbc58b88af0c6e0d9c249870f021909ce0868a3103a509be58c81a10d862c74588844b0df215d42374255963a2af431140ed961e028407641e18be2119a08ec005162e03e408e416588fe131208ecb1516361a3c5884117898e18a2086c2950bf209bc23341099e6608742f5818f08fe181205dc4c70bee0d2c79f40959e6617aa002c25516221ddc1ad86c3012a2c6c58c800507de036204ac6370aed0016086825516220d6c5728b1b16320cc42698b17162a2a8c45984f708060fbc31d80050e1e115431d8b171166139c3bb80bb0c7604a45518b1711661b0c4cb8777012a17e42338117023a1abc35881d3089a118c0f082cf071205942c8858d09a902ee136853b0a5602cc2f88484800b2b9458b8b15154622cc27b812907e2265c3bb8b1907de0cc42298a6b157a0c7c2fe8625075a021c35685f104e6119c08480bb04da05fc12f815717a600121adcb1b16320fbc198835b08a9106e73783e70929095658d82551632100c0868b1500120cc426983e71cb62c447628d410302332c065860b064e39bc58b83f91d5e0d2c7a08f611dde3cbc6e982eb092a0d9425486130986106c58d8b190662112c2988728883711fc100847d07463d6433e86170a3615bc1dd837286b72c6c58c83ef06622c741c5853106b6106a104ce5b041112262458ecf0c261224261861708fe19f4262c1df1eb21312283ceef1d8a122c30984c308fe077c23e83a31eb219f430b84891d9e3ae420785068c6b146c319c6130c2e18be261867d0c5311fc7ac8605840213161d1847c843b08742624603843a3d2a2fbc605098917ae3028f4a895b3b54774448b9da612b2244ced31dd1121e243848a864f0c9c244400b8016122223fcf8b08fd11f67c5847c8bc73e3423f45d79f1a11f22e7cae9163916ce3148b1a814b24842f5401180220292048c095012114be2978b1a8b5b052437742d581960b52001c003163508fe3c3823e86931d3458a406b80d6) (ReplayFast.packedGroup 6 0xfe4762833908563cbc2f48021196a10646c980a307120dcc1938d9b0e76086c20d8da91b62008c7b08d55024e2c641da84b90c363abc197826106ca35042548dd3081e03fc01a864702c63bbc665846d1d72184c7a0851d0a363b3c23986170bb608c40bd41b99cb60f9c07c86510dee3bbc254861316320ed41a58eaf0ade146c30b85f7032a350420782d7076e1b7c2af8eb91d9e176c7998603031e10940bb419589722c6c1ea832f07b505ee33e826e819b2c5c01380cd1e822c4c010850d1dde2c640bd8dd31d8a019c01a8cca82f73b147378d93196a0e246cd841901460dcc39d8b11004636a46d88d551a820b5c20783b70dbe1a8c193821b0836014401383f909522c4c3be8f4111662a7c7b08dd3006a0a1c0e58ccb0a0a043428d8617046a045c7678ebb03ca06e43ec892319c225f42ad8900819b009c0108b19019a350458b83f9162603fc7778e6f1b2632d41c48d9b0832028c1b9873b1622008c6d48db11aaa0b5c20783b70dbe1a8c193821b083601441a58f2f1ec205920b6c6331d8a146a0b2cf411d8a12a4319851b021a14dc28240ff8a922ba427040cd996a10646c980a307120dcc1938d9b0e76086c20d8b1116322c6c0138b130b96006475783651b5236c40118dd30c8e11b458b83f9095600841a58f2f1ec218dc3048ae91dde3d043198ec50a35008665a84191b26028c1c48373064e366c39d821b083636a46d88b1100462c6c0138b131cde35540bc879f0f422f1c3c88ccb00422a7c06685e9162e3b141fc8b19076a3abc2ec8365095203fc5748ae10e9629b47778dd30c8e11b428d8617046a020c0318d4103ca103c16b8473039608c42828eb91d9e176c79a860302c903fe0138b130042033458b8b1116362c641da8a9f0bd21e443d080ff03a9020e54f80c112fa1f6c25a82b703a611ec516806d05de1284099406396222c6c08a819f0896005431583450b962c5c18783dd0c720f6c1e383e5065e053417f83fb060a108c15383eb010a020c0bd86ed0d2a04dc1c780a5048e1a4415f8155097a0a0c13f819500c503fe55e8a9f018225f43ed844f059e12d415b81d3120e242c23d8a43110601b428140cd804e008454f8b130f3e332c3c887a1196a10646c980a307120dcc1938d9b0e76086c20d8da91b622c440118f611cde35542868eef162e3b141fc88b30876111c58c8f4115c21d2c55e8dd309d2191c35180510952019c6a0840f05ae072c282810d0a36185c11a81171d9e3aec0f281d10fb21f9c491821f059e1792033c02716222c6c589811500ce2c4458d8115004e0fe47378d93196a0e246cd841901460dcc39d8da91b62008c32386a3064e086c20d805109523bbc7b08d550a4614d40b981cb1cca17d4086851b0c2e08d408b8ecf1d723aec757842d07ba03343464067843a22cc54f8b1b07ba0f6c0a6868d12fa1f6c0788239056e01b4388402196261e7c6658179196a10646c980a307120dcc1938d9b0e76086c20d8da91b622c440118f611636009c7378d551e5e03fc5748eef1ba6191c351805116320d2c58b8ec507f212a4309815d0a36185c2fb816d033e0ed422580210c563abc6a083e7081e0b5c0e58e651cee1b2c75c8ecf0bb63ccc3018f59084a3d5423b823100ce11ca0b6cb1301fe2ba47778027196a2c6458b83f91d8a2c6c3cf8ccb1ba6057428d86171e5e39bc6c983891b36106405183730e7636a46d88b110046191c35183270436106c02884a90c263d841ad415d9cde364c1c48d9b0832028c1b9873b1b5236c458880230c8e1a8c6aa816c80cf019c0dc41538a0a3ae207fcb1302f232d420c8d9301460e241b983271b361cec10d841b1b5236c458880231636009c6aa8b171d8a0fe458c8153076a3abc1b280211a82103c3be82d7076e1b7c23680fe82a7009c5898b19162e0fe4762879f19963d043be81e880430f5401040ff8a36374c5898b1b076a3abc000834b1e5e1e7c6658bc71ec2355465a846b094e17547778f4102ba185c134815300063b3c6a08eb9081e03fc2af41e986963cbc65a84191b26028c1c48373064e366c39d821b083636a46d88b1100463d8458d8e6f1aaa374c25386471dde1a8c02884a90c26130c23f81df08fa0e8c7ac867d0c2e146c0b6c46d021a3abc03a81e90a09019e130842c80432c4408a8331033e19dc22c844b097213ec1348067002a0cbc010815482cb3d840b641019e66059207fc3d3066239bc6c98505056a338466f8261020203fc30d8433086a170a0b1cccb161e0cc47378d93196a141415a852304c2058c30d843d047109861e9860f08021c7c0f7423984be0982084cf2f162e3b141fc84a90a363b3c30986170bb6042203ac33108720b5c0b98d410c1e10041ea8074843b1f6c51b8720804f2c6c0138b1516322c7421782a91621009e0138b1a841714f43cf820a804f2c4c01380f9162d009e0138b18841714242dd85b883d3103c0e541178bb6045a0eec0c101e20b8c3be8637094a28dc0fb85f30baa1c4416883e900961f54177898505fe00d45874027962a009c1da8b10804f009c58a81dd07ba2c4408a83db029a1a3401a8b0e83bb07a458b8ec51622008c6c98da91ec23ac465a841901460e246e985a306e60eec20d83650ade122c7778d9b1b62191c2af8eb91d9e12b430b823504163ac46e98cb50712)) (q (ReplayFast.packedGroup 6 0x541f7833119962c3c1a58f2f17be102c38a80690e1e0f2c1e8810f0cb605440a78123047616044c2884704b2089436886f50952184c0bb8b19162a3ac472d8cb50832364c08080a306e6081c6e983bb0b820d94587834b1e5e105c19a856f1e822c4420e816c82ef061c19083250ade109c28d81630c2e157c2fb8eb91d9e176c7998603031e10940bb418790260bd2016c667005905ee4be829d0bbe043c32e87d305b905b62458ccb161e32d4010855f0c6603dc0b1416b87ee1c3c384802d894a00b20a1c42702d6087a041cec502fa020a00fc01f0d42050a0b2c3d303dd058e6c98d410262366c1028d93081e1d020aecd931996032c6cd8db10c8e07ea099c23b03e9041e75c8106823b2ba41908284820f194c125410181460c9a041ce630a3639dc30b86cb0d92020a07bc1710a3500ce184803281c73d047978ebb1d9e12b430b867d1eb210940bb8f330bb6187c2d340df8e0e119a06ec0e30dca0552069c5270041005658c80dd00322c4c58d8b19066218dc1f680150a32037c3be8b11094a1c3c24f810f0e0a178406983b5196a10646c980a307120dcc6e983bb0b46366c6aa80191636005458c80df1a820b5c207874109222c4c28c83310c6e1df40e58e650e5a10241f68035161e2c44387849f162e129408780370e0a17841e784ab0aae396c2e580231b52332c19a834b08723cbc77780490c26066c762851b0c2e17dc7b0845508fe0f441e5820108fa0e8c7ac85eb1e66176c7678eb91d763ac40c381bd03f2109a06ec09b1621034e2528b130efa2ba44b8807d0526034c0ff40498642105c1424021891618cc1c583c30a35005600a8b1901362c4200ac03500322c3c1908b1b1632008458b833107da2c440cf84b9089618ac2cb82bb07921c3c2528b11033e2c3c58a85e9162618dc3be810f093e097c11c8a6514be117c534817905be0054131804901ba1bb2010cb15162e22cc1fc8ec51e822c647578b130c6e03dc777854915d20a4c03e802081ef364c65a83891b36106405183730e760c9c10d8b11004636a46d88dd30c8e12441b284a900320d2c797832b1cb609f428d8f610c65038e58780f701c503fe1a883631651037e19883ed0c7103364598b1681370bb458e40879aaa0332041c4ab0bb6184c08040518dee102414f8524804f22c40434019963600645888b1d0672037c58c4019803200d45874019804e2c4c00c86d90dae01442f48a7f01362c5a028cb130032014458b86d70db2019e078871080a339bc6c98cb50712366c20c80a306e61cec0138b131b522c44011801901fe1a8c193821b0836014436b86d917a23cbc041855f018204342df8b191e822c5c1fc802100cd03fe1c48d9b1b62374c32340cd9a82103c24e409b8e22021e3f680868107009c58980190dae1b645e88cb50832364c051838906e60c9c6cd873b0436106c6d48db116222c5c1fc88b300422c640418b1b06963cbc0118f610136000c08a8dd31d5e3d04323836508da3b142558062810735047378d93196a0e246cd841901460dcc39d8b11004636a46d8840f1aaa0b5c1db86df0d460c9c10d841b00a22c6c1a58eef1e5e3d846e98035199605742558ec50a3618cc7a040218a9225b40d14019804e2c4c0108019162e299c2f48b11163600044be8083032a2c62041c77d0c6e129414b871116320d4c08383b5071a08e200cc0211626006404186370efa27340fb408396320d2c0138b13162e0fe47978e6f1b2632d41c48d9b0832028c1b9873b1622008c6d48db11aaa00646a082d7081e0edc36f86a3064e086c20d80511ec2020c5898b1701f239bc6c98cb50712366c20c80a306e61cec58880231b5236c46aa80191a820b5c20783b70dbe1a8c193821b083601440138b1707f22c645898b1b1e823b14254879f19960d2c7978f611dde18cc28d8dd302b9020e07f8eef02c9019e1a584ab1dde3d840b640639dde1a343198eaf02390066589802100ce00644db89b50baa0a1a00cce6f1b2632d41c48d9b0832028c1b9873b1b5236c45888023004e2c4c58d8dd30c8e1a8c193821b083601447b08b170032009c5898b1707f2008403386370c122ba40318b188033157c07c810d1dde2c642e5801906963abc75c810880cf2c5c0418f4116322c4c3cf8ccb1ba603e47628066810739bc6c98cb50712366c20c80a306e61cec6d48db11622008c0138b131636374c32386a3064e086c20d80511ec2020c2af810d1632172c00c834b1d5e3ae458b80f91dde0422041c02700422c5c1fc8b1900c62c4c5e38ae90451018e19f834b162239bc6c98cb50712366c20c80a306e61cec6d48db10046374c32386a3064e086c20d805107c23abc23684ab1e5e3d847778ec50a3618cc7a04021804e2c4c01080cd0bd2058c54f8b1700c61df431b821d01fe1b3c2ec897d01b6012a031c027162600840668163162e2a7c58d85e916222c641da8063018225f43ed80f1056e11ec26e806d0c1204cc5728ae10966128404182ef0d520972031cb1108962c6c1a285cb033e17a41ee830f0c6e18e41ed860907ca0cbc5748ae515c229b417f83fb060a108c15383eb1692001c0314163963603340138cb50832364c051838906e60c9c6cd873b0436106c6d48db11622008c7b08b131cde35547978b171d8a0fe40dc802716362c4c0668b11162e) (q (ReplayFast.packedGroup 6 0xfbc58c404d96260144016809b162201340298069022e2c62029c05300ca2c62034c779163a016c25284eb0c6e11440b78069023a02d458b406989d605bc3bc84f905321bf41908b1d162e1cac58e8aa30d86188c21d805508a60cfc04c80dc80cb0f5419885a880a72c6404d8b1d16260144016804d162a3d847588cb50832374c37987331cb61cfc1dd85c106ca00d46658637081e12946a08da916221b0c3bc8eef07da0d2c19883350b962c5c0298d5505ae0234731827d06162b9457085a903520f441e5865d093e1a7c1328ec50a36185c0328ecf1d72155c0a183b080a70c8411380530dc209ec034411787da0cc431c404d96262c3c29e8051005a026c58e879f0905010e0388135044e1884021804d02c2060a07bcec5162e171c01040d39d8a2c5c2fa80d281cf0cc400183d5024210e431c8145047613441bc837481033b142458b17196a020431980f704310146028821d1d622c5404d8b1d16263d8458b80f107ce39bc76281410c6e103c3be8107146e12947778cb50832374c01a8ccb02a2175407385f31e8213d434e866f006e35541c483670e660eec24a856f06ca043428d8617046a045c7678eb90abe02340b98ce10732157437841519622030458e80f105c618dc3be84a502be05e458c808702a22a842ff823f0cd2039c26482d109fe13b4042824903e1054600c8071022a05241ed849702d2010a043c5710b7a19d400c405180a2087458a405181362c745898141006a3bbc28c805101522c62028cb1301362c7431b877d02be374c6d48b111d8a2c5c08384a51cb632d420c8d410b6e15c437985bd02ba00dc6c9873f0e6619d473180230776021c39685c11ec219e40288557079e12a428d8617046a1df40838b170b6e00dc762821d1d623ae476781171e8102a619083ed0151050604d8b1d006a2c3a04bcb0f0c6e1df408384bb041608bc4cb809704da1f9c44180e70be619b427a40ab962a22cc54f8238812f2c3c29e84bb01e2265c16c850f012d02a61428639015202ac310413f97da10fa03accb51aaa01d409f410192fa054205bce5b1cde1944731855f01a502067588e6304fa020204ec2f5050a177425740819cee020204dc09b02022c4c02d8b11032a2c6204dc10116261de458d8339162e027404d80b1099e2c442258b188137027458d809b14f22c4c0808b17067215043b08b19016e0abc214854b162102de58a8413075202d2058cb1502d613e44be80b0813b2c440728b18808312943c38b15082605ac27b84f912fa0a6405b85d3013a127c020813d028205b20a8c4f904be05420bbcb150666112c0c8873881372c645898637013601f40bb8b130c6e026c0808b1b162e0ce402d80b5099e112c588409789b2025c0a340b58ef22c540b584f912fa126c55182990b8a02d40f0417796320654588416d85b614b452781d282d72c544be805682c7223c13681fd09e5026e58c809b162105463e98386827f32d41c481ed0d8a338466f860f0ba2064a098c2b309590436762848a82130cbc2cc41019632040458d81d7068a03cc00c41078d3217ec31b84f482030054080821d1629040658d8359002a040410e8b1482032c4c58b801501f20abc0ee40e389a60cc458d4033962a095c0194015963600540168b1906620f4c2054083861208ec17e402d963200b40728b10805b00d401640659e5e0e72016cb1b163200b40728b10805b005458c8403162e3d841f38b13005a00540048e6f1cb632d420c8d930202028c6a08373040e12540868eaf06ca2c641a58f2f01f20fe477780651ba60eec0418b13005a0054004810d1d5e32d420c8d93014635041b98b191ec20194071848d1ba60eec2b7814f02a203e477783f907ce39bc72d8101040e12541b2834b1e5e09a46d3815d0abe3b147a08106810736a40ae808281c72c4c0168015094a25f43be8297053a0a0426c817b0cba151417186750c11019600a8b1907de0cc422a8b1315ca03e47778f6107ce00b400a80091cde396c65a84191b2604040518d4106e6081c24a810d1d5e0d94252897d0efa0a5c0948b1919960d2c14e83cb07a2177c14087d309ba05ec087816f0732374c10283bb02c615bc2af8eb902620194298810880cb0d2c79783f90956184c32986170bee2c3c1f38d93030e0c741928ec50212080c07184b908e2369c0328678826322cc252897d05b6153c107826b047210542e68718821b2c5c58980f91dde3d841f3802d002a00247378e5b196a10646c98101014635040988373040e12546cd8b1906963cbc5888da90e760ed476286510dee374c0ae855f021a3d04010402d96320054290801516262c6458a802d06622c74157843907de12943be8359034a04fc38a870f0cb6048c2f784d106fe0882016c0151632100c0168b1680d30fbc09a86370b06197a016cb1301f23bbc6e98ec502ee063c7978b1906963ac472d8cb50832364c08080a306e6081c1dd85c106ca00541988b1500d200b40a8814f047605ac7b0856f02da3d020b5c77d0a3216240b5418f963200541f780d882ef2c6458a83b5162100b60348b130efa2c5458c801507de0cc4587816f16a602ac0bb814f0c7608ec387802c82ef005458c83ef01b101a67628f611d62396c65a84191b2604040518373040e374c1dd85c106ca2c4c07c8eef0efa129458a84391632) (ReplayFast.packedGroup 6 0xb5c16a8681064e374c1dd821b081e3b147778f611e820d2c195833107a6095c737841b094a0d3403a8f2f162236a4046802d0d46021c5708ae500620b2402e819900f9021e6e98cb50832008458c8b17162601640338b1b06120bfc15682b100d21bcc3058b1d0d8601446658d410c6e01b46aa82d705aa1a041dd832b1cde103c04686a3064e086c20d802d1b522c4403a8f2f04ae0f4c252834d06620d2c7778f611e8217b421d863d07fe1e8454d8a95010100c6758846d021a00c431a408180ba13a403ec3f50a8e03da03acb190042019c184805905fe0ab41588069076501b60108b1b0e020f4c1ed406996360f741c283da80cf2c7458980f9162d01665898b0f163a1b0c028405396360cc426940518a7a1e7c143404d8f0e2a8c459897d036a05fc021849e809304d40f34043804220f420940418d361a7c202402d9cde0d52010c02d1622067c58d8b19163a008458b8b13008600b402d804d1626010c010805b00922c5c58e806516320104588404d962a0e044be8213036206bc0264021962200b40cf8b1b16322c5c0218b130ef200b458e80c100a6010c02883b31e5e2c4c0248b17163a03e47778dd3006a2c3c6658ec50041014e58a8381016225f427c8aa30a82084c2e283310c8202d409083d503620daa028cb171626012458e8b1b16322c44021804100c901361ea833106d501260268049008613ac0b786fd161e1e1c25284f912fa00b40288b130e2614641908b1709620af415c805b072a2c441ab81a680a30124021804d0dfa2c3c5888b1300d22c6a026cb1b022e2c62024c049005a1c5a024c04d163a2c540168035161e2c6419a80c300b20122026cb1d162e03e45894043962e2c440218b13005a067c07c8b1c8087010c016819f1621010e58e8b13002a00b4588819d1636013400c8b1901e20fbc0298051005a2c440cd8b13009a006400a8b1d163203c40298043009a2c7400a80971625010e58d814901e6125c02183da80a712943be8a370c6e04ec043868302bd0136029802d1622067458d8b13002a2c641f6804d00a32c7458a87db12fa2a7c15b88b301b62c6c033806d015609b431c84a1108e0d1c1c283c0809b2c6c58c80530152014201fcb1d12fa22cc54f87db007e01342a0823280a72c4c00a80510b6e00b4588819b16321df40838b1d01560cd40244051963a00d4587404d963a04fc221402d96362c4c016809b163a03e458b4041822a01f2018c4a51db63b7401b892f126e1a74259889508b6174c07f402d962e01440168053162a026c7578b1906963d040188f61009a0f9c7378f2f1dde396c65a83f90082100c6aa838906ce15fc103849506ca374c1dd856f095618cc762851a80832c5404d8b1d11662a8c589805b0c6e0102029cb1700a62c64028833106963d0404d8b1d16263d8402683e71cde00b47978eef1cb632d404083d5080635541c483670afe081c24a8dd30776194437b80b7199601d473180d2816f1b0c0ad89970976123c39384690fda204426f408180a2026c58e8b1300a6013401686c31e5e3bbc02d86371ba6123c6658ec500430f9c7378e5b196a1064379860b064e1cfc10384950776194437b840f1a822c641a58f411ec22c7405b808d040a148c1cc802102023ac2010c3e71cde396c65a84190de6182c193873f040e12541b28f6101ae0082018c031162d01f603880e68063014404083d516320cc458980c101362c7401686c30c6e17b41ff807d021e01341f38e6f1cb632d420c80310712182c1938d5506ce081c24a809b163a2c4c028802d00a62c6404086c31ba60eec32886f71ec2085c665834b1e823cbc777807501b9043e3d08637094a1de458a897d154613e44598129047a17142ca80a50be228c433240759b5201d46d8863081032c5c588810f009a0f9c7378e5b196a106401883890c160c9c2078d551a820b5c3628681040e125418c86510dee36a404d8b1d16263bbc0288f2f005a3d0458c834b1ec21b0c10b8ccb01022a8c3118255025210ec56181251462087c10c80dc8103014c6d48ccb00a22c641a58f41009a39bc7978eef0136396c040410f809a0f9c7378e5b196a106401883890c160c9c2078d551a820b5c3628681040e125418c86510dee36a404d8b1d16263bbc0288f2f005a014c7a08b1906963d843618217199613ac040ceb10ade0202018cb19080601341f38e6f1cb632d420c86f30c160c9c39f8207092a2c640298ec501362c745898051005a1b0c10b8ccb162e1de47978eef00623d8406b8651021e0fbc1988b17163a1b0c551843b0e1e0492087c6f71d6200862b7840f196a1bcc6a08b1906963d0408680210c66157c28d8171040a374c04640d79ba60eea018c637094a035c27080310e390206207808081bb396c7318e6f0ca2034a029c051005a2c4c026809b163a014c58b806587aa1de4587853d0f3e2c6419885ad00ca0e6c234815e80cb2c3c25d879f0a7a056c4cb82a10fce1fb426e80ac80a7396c65a84190de6182c193873f040e350432b840f063217045878051005a1bf47588365009a15bc6d48cc90b62026c7b08b111e5e3bbc0298d55043218342af8eb908c5014e5878051005a01345898b1701362c740ad86c316322c5c02983f1094a14f43bc83ef0662036438784d5074a043c3448147090a058c2cd40538e2a)))) (q (q (ReplayFast.packedGroup 6 0x3b3c35d853f032a011202bcb13161e00843cf851302de120a014cb13000a2c3c25d8997004200041cf8b19068a1e7c2b0807707360a84392862500ae03740148113014d01de010831116262c3c3cf82af021d007658c8b11032a026458880a101ca3b1458b83f90042144c75783e71cde35040c08dd3162600143598733092a07346aa83670776016c1a58eef0d8600042f48aa309ee09b40218f2f0c2601e472d856f0a36185c04d85f70a7e1aec76785db012a025c03b8201003a3d5429c8f4081372c4c31b8dd3008a123c665407989ee2c4c31b805b0ac204341cd8515105620b407b817e80871ddc31b805b0ae2010c2ff84a308ce0f1402b80790991026601080a10a262c5200ac097002a026a010cb1116362c5c04c81a100422c4c361868f1632075c091409981322c4c587879f0aaa1392010cb1301322c3c08e80050f3e15544c98813162e00841c88b1908960d1409285930eba0cbc07d4125962615543cf84e4823b2c545898b1906c22c4c04c8b0f162e2c641a28b150a3e143c08e8ae906b9047625d8813162615543cf8185077a1c342d5409981322c5a020c46706a224fc020409996320654589863701321ddc2d281a100420474091c63700b62c544b48b19023f0fb419c81770e1e03da08ec0990602008202fc6bf00bd008658986370eee16940d0805b00422c4c31b87770b4a1b0c347411782fa11d4373405f85ca1a9c02f40ff9db63b7401b892f126e03dc2518a3b01fd026658b8b19022e0fb41a2844b16261e7c0bc8321014203b437f8098822f2c4c58c8117055e044c02d80210822039208bcb19068a112c3944113865e094a068c22b01a1029e58d80a706720b32088c077003a0802087cb130c6e1ddc1c982f6821b0fcc4c680be820f0fcc28040c98a7e0f9c0e6856f0a360322014c69d04ba03da010cb150052022c01040298ad600a203cc8290cda01e2080cb1b079a0f9422a40fb961e0c8c366812a81bb165c127824480432c5445789690caa0082022cda91622037402240f789461a7428880de81e71bac05640e78c6e00dc37a84a30d3a047c32e83ab0581026604c826281bf128c2064021804205fa06ec7371aaa350420786eb0d6d011e1f38eb10d7a011a06dc4a308b5035e19d83850225034e73786a3011d032630b86bb0191030e36a84c700fa030c0ef40c99d9e176c11a86d5098e01f410080c388fa00ae04b802a816b185c058c67d012d002e33d800a803f047c00d8017058e007a056c28d008a1cf40ec40ab8a3604c41fc80b4811f0f9c033406d9cde1afc061406380c618fc0364021825e090a00cce6f02a500561a58f3f0a71000e58c800316360d14588801508960e5a00ac019161e2c64010808f06562c5c4cb8b1b07a60054589853d162a000c1a28b1108961e7c25d84d3015618dc2bc81a1015a090c0c88138811f00645878b17132e2c640018b1b068a2c4458a84bf00422c4c29e80c90f3e18dc105808f033e062c0c8853105760ae42ec8695015a0aac05840c9803200d458740a584be1aa405240c387ce0b9205bc3e70d7502d675886ba8163150c0c68156815700645878b130c6e123a00fc0170036007a008c00d002102a639b872f0311026e7ad870a812f3d6438540879cca1cb2040cf610bc501f67b0847e80ef3d841eb40758dee122a036c499091501ae1b2848a80cf1bdc2544063893212aa030c6c50d01017e194864e80b316f406f4053822e2c6a028c77d020d013600782f0808701bc03540318436106a016c5a308350066588800300322c6c1da8b1880332c4c58b800316322c442258b150042006403b8135044e067c27181db03ce172404281f916360d141f7860104e2064402f86250e02115403083cd0b960b9c13b831d01f60bfc49481108033000c588819f163600840168b1900060d1458a80190ef22c442258191048600c40168381003100c62b080311632000c588844b0d86059a018c97d00420f4c58c8003068a2c5427c8b110896162c1b7837b03d60924091842b019100b6010832b1631000e0018021163200b458c832b004100b6071801880072c4c58e8b17005a2c5431b804d0062008458d80671632000c02c8331059a3b141958cb500a60e246aa8b130c6e0d2c7978b1d0d861de40288ccb005a2c5455184f9162e22cc1fc8eaf1ba63d847a08419081e1cfc39983bb08360d942548063011a05cc021813d094a148c048825e806300b41c08b16805b374c0108b1b00ce3bbc7b0805916261de458e86c3162e3d0458c8cb508320c2476282ff055a0ac40288ccb00d235043798637081e182c193806d1aaa0b5c16a86810776086c03a833f06960cac1e9825708361154252834d00fa3cbc043802d01022b84572803105920dbc1b5837706f606bc0d981ea81032c4c58e80971626008458c8b1700b2019c58d830905fe0ab41588069163a17b43d086c30c6e0ffc7a08f611dde1de40368dd3196a1064379860b00a2332c6a08d5505ae0b5434083bb00ea0cfc1a5832b07a6095c252834d00fa3cbc2078087064e086c20d802d1b522c4473786a31d8a00c412a82c90101025e51d82e0810f32d401085b50c1e10040b2407d939a270c2c34075996a10640108b19162e2c4c02c806716360c2417f82ad056201a4379860b163a1b0c3bc80511996350431b806d1aaa) (ReplayFast.packedGroup 6 0x125439f83bb069e01f435180f3005203443c880030b9e196458780a116362c5c0408ec5011e3bbc1d98f2f0c2600f458c809f0662185c28d82e50dce14fc75884a509f225f472d8273009a04340638837104a20f41968552809b0e1c58e4025803a2c4c01286370209009606e800302de0c3417c83b3162e2c4c0028b1b161e0fcc58c83251d8a3bbc6e98d551a82060420782cb0c1602c403083bb0eee016c1f38e6f1e5e0cc407380ff0c26027c30b851b004a1854045839b018e396c32882e50a7e0232012c00516360cc4001830d1ba635546a08181081e0b2c3058b13016201841dd816f1d6215bc12b83d300f608542f0836f0066049c080804d01de06dc0128336818f0f4c22a4025804a031a045cdd3000a35546a08181081e0b2c3058b13016201841dd83e71cde041c36d8b1300b60424589863700b6022c07b882d0a29042612f85410a661f2c41e83a50e21041e72d865105ca14fc04640ff9d8a00146aa8d410302103c165800b0c1601846e983bb0062034c046409f9e5e2c647a0834b013d03f67588ec500d500266a08637001102d65888da901f902c639a86ea80af2c5415680568137184c04d409f8986027a04dc4c30135027e0588000813702d40004081836a03fa03ec0050135007658d801d00050006000808100f901960328b1c8073027c01c409d813a2c72055c0ab162d04163aa8b1c820717b458e40fb888a2c7207cc413163903ce20f8b1c80bf017c03640f1862201ec09940779a8201da000c20108fa00042eb400980122c7201ac035163900860108b1c808b011458e408180020202066c0cd163903a607c8b1c81cb000434740e186922c7206fc0f1163903462418b1c819f1aac58e40c5856e2c72017c02f163902f61098b1c81730e8458e40b382522c72057c643163902b600080e4813300d458e4093854a2c7203fc15f1639013e0e48b1c807b2b8458e402995ca2c72006cbd11639001e0038b1680132c4c0e280288003000458d40079d8a0fe435c400196222c64589800300022c5c0068301162a001c06e8ae90721001e000800d007a2c4c00183010c6e2c5c285867308222614003805b023d001e04c83cb00020d141f6800d007a000c38786730626142c208859706420f7c050831b16260c0458a8637162e0c0c22580d1084218b406f80ad03c6013c059800d0002000c285859706420f7c050831b08960344339831301320f2c31680ad03c6013c0ac841103820d7c589834506022c540048637007a0fb4387842101be261458b830300fe02bc04980e10172249c0cb825f0a8616cc11180e9010a132c0038b17162629a45338a5f14ca0f6425b85a10a9a179c22440078b8a1b5c25b8607000e167c2d740b9962a2c4c09e838314d2299c52f8a650f960f64116854d0c4a115a059c1bf0f1a02e433080e10d321d4429d4099875e000201ecb1300060d1404c83d50212142a006c035161d00060018001014200d4587400794ee29fc1ec4001800200d4587400181f6000c000831d060e0be2000c0030b96000410a810e800303cc5898637076a2c542f4819f000610ac58b801d038205d409080b316260d14225819f02060aec2cb800d000610ac00e80ad028a056406781c1024205d458b800101e60ed458a85e9007a0d142258003085600741da8b150bd22c4c5728ae114ca06a400383a7032e158c09e403d817a2c4c31b8085007a1104148813703d502f608286ed14be29bc0f58137053602f409e40b382162b945708a6514da1d3c33080b30d3e1a6c34c81d30dda0a2c06281070629042e1da8b15162e000c00e819f085607040908b13068a112c08182bb0b2e02b40a28159019e05d400080f30c6e17a4082810b162629bc0f581370a820a6a085c6ed010a00f43044105962618dc49389230a8604143a485650cc5041658986370c1103ce58986370b960ed458a85e9033e03ec001844b068a04145728ae114ca29b400e842b042a03cc14e810b063a0c1c17c410b821e115400383a7032e1bb409e808500fe00f433f81c281e7067c0018215085603ec00e85cb01e605d40f981f902160c7418382f881e70654589863701e5001e0cf842b0b9608541f28b17162a042c106800700fe04f451881d2821f07cc0fc810b868a101c1f58454820b2c4c31b828f020a1df423541059626000417140fb9626037457483b5162a0e4458b400d801a004c0078268801b00340a78104801b03ec006826881f71c0408240f38efa186206ec5491625033e00082e281930b8c58e40ad83360b12053c39b0c7100e60a68039019e163a04cc0f9162d025e09081ba80f32c445898b1901ca03e458b4005800a000a03bc0cb1aaa103c0794057962a094408540439cde010a022ce5b1ba6002c175867b06963cbc1b983bb0b82073430984c300fa080423e80970cfa185c28d856f04fa014c0568d410051010e72d849501910086010873680531bac010c643199500160028b12803b2c445898005003a2c3c25d879f0042016c1ea82530c7615e41be4021963203941f38e6f1626001400e8cc90e6e1cbc6e98733092a35541b383bb162e3d0458c8ec500423bbc1a580291cb6015c58a8eaf07f215bc0e6851b0c2e08d42618045162e007402b8b15154617a427b826d16262c64000819500850116797867d012e04447aa85390bb6)) (q (ReplayFast.packedGroup 6 0x2e47628b170d7e00640158ecf0c2e08d400085db1dba0ba449c893306821df4025804c80733d0402b801f01720f9c3518ec500b62c5c021800b006f2c4c51b85b70c2200da014c005000e025c58a40218c6e2c4a008c061013100360018b11042201ec0388038800f001c10e8020800f01846e9800701320eea003cb1700062c4c00380a1161e1e7c25d816f001a13f431b857307f9001e05680031626001c75780110042019c014803d038e003c58b808b163201a431b87db146e02a43be8627052a161c4be85f3120213bc38840078046007c03080571ba636a424381ab083601146a080a7016a05f400f800500c22c4c05c801d1ba6350405380b5004e185c58c8f41046a00040038019016e038c6aa4045962202b458980030042019c014803d0fb60f7458c811507b605340228b130a7a2c4458980ad00061e7c1ee8b1907b6053432281150042003403e8051009e1a342bd8075012901460018b130f3e12ec58b857309f90116587804f0d1a2c5c25a8051015615b403c40218046007c0308b131b52121c0228b191e82100c6aa81cf01ea017c01880551ba6008405a405f9ba60eea022c0610172007c02b800516262c646a08181014603d458b83f91d8a374c05383bb016a00b435180450016009c02d805f01c6355405b406f87de1c0406c4065803e1fb440886c680ab015c00286a31e5e025c1a58eaf00a9008e0118b1080c3364c002c01f0009015e737801f9626022400f405380ae000a022cec5011d010679f8024803f2c6c00180ad161e0c8405082850006007c0bc804100a6159c2b48563162a2c641f68331015e2c5c0228637162a019403781b5011a018422e81a90529011658880ad000602e458a8073162e0fe47628b191e82332c587801f044e1cdc6aa8179081e18dc7578d930e360112029c0531631010600f8179008101ce58b80ad00062c3c0508321050a007c0bc8b1500ce01ac3ed897d0156029403980a909b901fe0be809a80e7000c2bd856300f900fe060807f007d007e00f8b1880ab045c04d401f80062c440398b0f014203ac0018b110efa03b431b801f16362c4402a401f82aa007c58d809d07da0cc40d4409d894a1972039cb1b162e2c440018073017610e458a897d161e0f5405080eb01da0c8404e809f03de2c6205dcb1100062c3c03980a101d62c440018b0f06420284076809d08622c6204ec0ad013901ce5888003161e154405080eb01da2c4458c805500e6055204dc0b9003a009c04d40978006025c5884039815a000c050800f061a051401c828481733bbc056c0ad162501d600185690afa0ff2031ce6f0d463bbc72d83e70a7e0b94031802b0015004e00184cd00e9003e001800f0026135a03ac003015a004438140259d8a009403a809a80e70fb41988073025a0eac13340b7881e364c6e98009039502b60568b168167046419e85e080e7000c17d811b00e6035c0a24087816e021c08b813080832c4c3be863700f9008602080208133010407a80a30e5e02646654035808200d2030c04100c102c602080c28013010400440438082010a022c041008900fe020803e813b010404e40af80820332056c04101d102ae02080e08153010406f40a78082033a052c0410189027e02080bc812b010418b8b1c8127010405c4091808202ba046c04101f5022e02084368113010404c40818082024a03fc041019101f6020807e80df010436d404f8082013a035c0410c29019e020861c807b010401e4029808200a2006c04100190196020834e80573b14015406380c603f2015c3e70155000636a84c70056000202dce6f1cb60f9c29f8074804f009c58b4041962202b458c402f867617841268236804318dc6aa80a9035a008200acf2f012a02ec00a8000804f0fe43714025962e3b14033401d80d618fc2ce4005963600944088005003a010458b4025803a001402d8005161e2c4c58b8025162a00bc25d808900de009c161833f014d016e58b8041804a2c54589834f161e139c393402f803a2c4c3bb8637005e09d402d8005161e2c5c0128b150db612ec4cb861509ee09e2017c005162e2c3c58983f10be200bc02d8025162a1fb44cb82410d8e096c136402f96261e7c2a6864c800b009458a801d000a185458b4005804a2c5427c8005003a01840128b15162602cc36d834f00ca01042f880c1005d010609e8b130eee18dc02d8b1504ea1bec020897501a901e612f80a50966225406d4065804a2c5400e86db027a00140308b1301661ddc31b80650f2209cc58b4065803a2c4c1a7854109c9018658980290f42040a002c01d004a2c540028615162d001600283dd16320f6c31d800300f2028405f8b1707e6009458a86db09ee2c4c07c8779104a20f441f857901221452002c005162d002e30b8481013d00160128b151ba600141dd83f900c23b140054005800a3554032836680170094757856f07ce39bc6e98e5b000a3554032800b05d612540e6851b0c2e1204257809e80cb00146aa80a90132332a012cb17163600941ea8b1906620efc58d802500f2000c589801d00ca02840a6814b09ad01d617280aa80cf019c03a83f905e50136797806d00fa01d4026407d9cde01b435f80aa80c301e4777404d8c26185c04f402596222c6c07283e71cde374c0028d551a82060420782cb162618dc3bb80250e66) (q (ReplayFast.packedGroup 5 0x160028035199500160308dd3002602d458c84030e6d000e0028003163500160028061012e374c01480b48007015c0308005003e02e4589800100122c3c00680031aaa3b141fc8dd3012e35040c080a3064e332c00781ab0922034c35180b700da009c0054003800602b40008b1101660284038806b099a089c0788083005e24a41f986250102118458c808508a60122006c061000a015c00f8001012e35040048ccb001e1a8c762805b07f2374c0c080a3064e06ac24880d30172002a004c009001a001402b8061003e02b41f380971a82060405183271ba6396c175849506e60eec031400d815a02cc34680031626095c1e9830d00761df414480070c6e024c44b806480130034008800500c2015c6648dd3012e35040c080a3064e003c0d584910d46396c29f80091631004658c8b1306620f4c26d877d0f3e01f2006c53d1625002605c8f4106960f9c7978024800300040448b0e8003000400b80208003007c0118b13000a015c03080b9002235540e780f51ba60eec0068029016a1a8c05b86bf163636a4243803100023cbc0048021002a006c19883e70772010200acb1508722c6c1e9825700ba0082004c0571626001401180610172007c0008eb11ba600440068029016a35540e780f5077602dc35f80871b52121c018817d01fa185c11a80091d8a011c00a4001803e008c02b8b13000a018405c8eb11ba600440068029016a35540e780f5077602dc35f80871b52121c018817d01fa185c11a8ec500323b3c58b8f41000200dc2ed400d962200ac0cd8b1b001a2c52015cb110006001458a84390d6a008600f802300ae00140308b1301723ac46e98011162a025c01480b51aaa073c07a83bb016e1afc0438da9090e00c40be80fd0c2e08d476280191d9e18dc00484391636001c58b8b191e820cc401082570efa02c425285db00b21a6437a4021803e008c05c80611636001c7628da90041004603080051ba6004405a8b15012e00a66a080a6802300a402b80610046007c05c80051e8236a42438dd300220eec0188eb102fa03f43518ec5162e2c5402d82090c2e002c76782350002176c04b803680532c6458d80530a5e00cc3804021808e02c2009c0611a82032c6e980b4801f018439780a306e6374c1dd40079626001c3cf80210121001e056800300c22c440038b15161e332c0508071001e374c014801300ee01bc58c401380c2015c00f80071ba6332c39780a300520dcc1dd85a3005a3ac40be80fd0072015c00f8061000600145898007162a2c3c6e98ccb0e5e028c014802d1d620dcc1dd817d01fa1a8c010830d04ae004c1698d551e8202dc02b8b13003e) (ReplayFast.packedGroup 2 0x58d8b17000e00040018b13015200fa001cb1700ae018405c8001003e000c7578dd3001235540e7802d000a0dcc1dd817d003a009c005400980c22c641a58f41000a000c7578dd31e5e100c6a0818101460c9c07a801f00ae00041dd803100fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000a0000040a0002000000004000020084004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000a0000040a0002000000004000020084004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000a0000040a0002000000004000020084004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 86, 91, 101, 122, 157, 173, 175, 182, 205, 207, 230, 234] 0x4400000a0000040a0002000000004000020084004000420000000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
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
