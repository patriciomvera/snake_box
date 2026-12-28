import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1546a128e)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21dc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x63e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1fa1f43685d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1706d95b0)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe21a433849) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a625449883) (leaf 0xf85e93d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1f43d85b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1ce2a453887) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19a32462845)) (.fork (leaf 0xe21bc34851) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc74871)) (.fork (leaf 0x17626c4981b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x11621441803) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee764ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(finish h)⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(prev h 54 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1626bd296)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xda19431825) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a27446885) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1f22043c877) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc3584f) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1161ed)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1857032aa)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d21c434829) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2744c895) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x10c17b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1622a452889) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ae32463847)) (.fork (leaf 0xfa1e43a835) (leaf 0x11c808))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6b85f)) (.fork (leaf 0x12e23c43883) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x60040)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15b6af55c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1c619431823) (leaf 0x6a0940a805))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1d639471863)) (.fork (leaf 0x19a23445885) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1141f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1f23846c899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1d62b45582b) (leaf 0x13165b4b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x153876)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21a432849) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1b235469895)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd0599244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xb7567236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b458871)) (.fork (leaf 0x13a26c4a81d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3105209411822042804) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 48 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1696cb29a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xee1bc33863) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234464851)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xc958b240))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1021f43c871) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1622b45288d) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x18ff182b0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744a885) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a85d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xda13425845) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a444829) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ea1f43a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1c629c528a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x19226444885) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x7c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 52 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1576a7290)) (leaf 0x1762cc51893)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x9211404805))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a29451885) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1822fc5b83f)) (.fork (leaf 0xe21b43284d) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23646a899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12581a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762b45588b) (leaf 0x1306594b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1776e72a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c24829) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc4b893) (leaf 0xf95eb3d4)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xced96242))) (.fork (.fork (leaf 0xa212423845) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436831) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1e23b4748b1)) (.fork (leaf 0x10f19b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11a22442883) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023e4788e1)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x165ec4298)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d434859) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023045f841)) (.fork (leaf 0xe21bc3384f) (leaf 0x119882))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13e2744d893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3c871) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1578fe)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xf61b435863) (leaf 0x1021f43886d))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1aa2644a885) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15229444829) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1ea1e43a835) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d45a875)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15226444887) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x6604c)) (.fork (leaf 0x1822c454831) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 51 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x15eeb6294)) (leaf 0x1ea2d459835)) (.fork (leaf 0xda1a432863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d638c51863)) (.fork (leaf 0x15a24446885) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a2a452825) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1942682d) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1b22644a889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23244c859)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1548f8)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xf21c434829) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a25449885) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea354698c5)) (.fork (leaf 0x102a03) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22c4548a7) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x10f1c5)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x105159) (leaf 0x54028)) (.fork (leaf 0x1622b454891) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x16ced229c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xee19c31827) (leaf 0x16e29c1b827))) (.fork (.fork (leaf 0x105133) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c44888f) (leaf 0xf75e73cc)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x10616f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c841) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023fc708c1)) (.fork (leaf 0x1622b44682d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c49887) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d43685d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1e43b867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226448889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762d459893) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [19, 27, 83, 91] (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x148860)) (leaf 0x16e2cc51893)) (.fork (leaf 0x1be1fc2f857) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13623c4688b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15229451885) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ae2644b887) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x12fe584ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x173ee02a0)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf21a433849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c4b893) (leaf 0xf8dea3d2)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e29c51827) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa32462885)) (.fork (leaf 0x1e21c437831) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1e23bc68871)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12621441803) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f4788c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x14c8e8)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xea19431825) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1da394718c5)) (.fork (leaf 0x13a2344280d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1ca2d452885) (leaf 0x11ee3646a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1101bf)) (.fork (leaf 0x1de1c43786b) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3e871) (leaf 0x12689c))) (.fork (.fork (leaf 0x104151) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15a2ac5288d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1d21e434829) (leaf 0x1021e438869))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23a454869)) (.fork (leaf 0x13a2644a815) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c69897)) (.fork (leaf 0x1fa2043e87b) (leaf 0x123896))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1622a452829) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xf21d432835) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6785f)) (.fork (leaf 0x18e29c47887) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc3)) (.fork (leaf 0x1822c454891) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x14a8e4)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1c619c31823) (leaf 0xd212414809))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd3b8)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x106a0b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2a452885) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1c43682d) (leaf 0x2023c4708d1))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1c23644c859)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e6f52a6)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd219424829) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d2394648a9)) (.fork (leaf 0x13225449885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1161fb)) (.fork (leaf 0x15229c52829) (leaf 0x128649490))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3105209411021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x4c018)) (.fork (leaf 0x1e2304588af) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 58 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x14e8ec)) (leaf 0x16e2cc53897)) (.fork (leaf 0xde19c31827) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1622444788d) (leaf 0xf6de625a)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1e238468891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xca58d240))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x15229c51827) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x400608be1782e058040)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1762744d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f438841) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023fc788e1)) (.fork (leaf 0x1622b45282d) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a25446885))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1fa2043e86d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1922a444885) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x157ea854e)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1c619c32863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a23445885) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1da3346288d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3045f89f)) (.fork (leaf 0xfa1c43684d) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ae2644b817) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc3785f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1762b45582b) (leaf 0x130e5a4b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1528f4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe21a432849) (leaf 0xa213424845))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xfa5ed25c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a7) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462885)) (.fork (leaf 0x1e21c428831) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4688b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18a23444885) (leaf 0x1288a0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023e4708c1)) (.fork (leaf 0x1622bc568a9) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 47 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x14d8ea)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xee1a433863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f21e43a859) (leaf 0x120810))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1161a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021fc38841) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x158880)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0x1021fc3c877))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1622a444829) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a444887) (leaf 0x12a824))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x73)) (.fork (leaf 0x1e230458831) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 63 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x14b8e6)) (leaf 0x16a2944a835)) (.fork (leaf 0xd219431825) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc3a859) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x16a2b452885) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1f43682d) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214424811) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1131ab) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x15587a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21a424829) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a25449885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x15229c44829) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1e43a865) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x12e23c44887) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x10a133) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0xf7de83ce)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1121d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1b62744d81b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10e21441803) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13225c49817) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23646b899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1e43b837) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1922a44c889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2cc51893) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(bitC h 24 0 4 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1546a1540)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x400708de1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0xefdd8256)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc33837) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e2644b887) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646a899)) (.fork (leaf 0x1fa1f43683d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1508f0)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xe21a433829) (leaf 0x1021c420831))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1b635469853)) (.fork (leaf 0xfe1f43d83b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a453827) (leaf 0x124e42482))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21bc34831) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c42883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023f4788e1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 46 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x14c868)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea19431845) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a27446885) (leaf 0xf45e13c0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2384688cf)) (.fork (leaf 0xf21dc34859) (leaf 0xc6585308))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023e474879)) (.fork (leaf 0x15a29442825) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc3582f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021fc3e879) (leaf 0x12681c))) (.fork (.fork (leaf 0x102151) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622b45582d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15687c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xf21a424829) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23a464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x123816))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce32463847)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11c888))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x14e25c47887) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x43)) (.fork (leaf 0x1e22c456831) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x14a864)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1ca38c51863)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc3b6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x105177) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15a2a452825) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1da1c43684d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13225c4a889) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1f23846c859)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1762ac5182b) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1538f6)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a432829) (leaf 0xf21a42c849))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2644a893) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1141fb)) (.fork (leaf 0x1d22a4538a5) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3105209411821441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x42004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x14e86c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xde19c31847) (leaf 0x620b414825))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1e234464851)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15229c51887) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x13a26c4981b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021f43c841) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1da2c4568a5) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0x19231444885))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1fa2043e875) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f46e87d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1942a835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62ac528a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1101df)) (.fork (leaf 0x13222442809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f07e)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x157ea8290)) (leaf 0x16628c49833)) (.fork (leaf 0x10aa13) (leaf 0x11221404805))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15626c4788b) (leaf 0xf0dda3b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16a29451885) (leaf 0x119e2c26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43282d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b817) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x152874)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21c434865) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424845) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a428831) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1e23b474871)) (.fork (leaf 0x11519b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x14a23444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023e4788c1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [81, 73, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x14d86a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xde1a433863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf55e33c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234466851)) (.fork (leaf 0x1f21e43a869) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10e1a5) (leaf 0x11fe3846e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x20230458841)) (.fork (leaf 0xe21bc3382f) (leaf 0xb0559232))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3c47786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021fc3c841) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1da2b45588d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18c7112ae)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1ac3184b) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x13225442815) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22c454889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1d432855) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c4f85f)) (.fork (leaf 0x19226444887) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x70060)) (.fork (leaf 0x1e22c454831) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x14b866)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432863) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744888d) (leaf 0xf35df258)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc3a869) (leaf 0xc458123c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2a452885) (leaf 0x11d633270))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xfa1b42682d) (leaf 0x2023fc708df))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x181efc2a8)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d21e438869) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2744a893) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1aa34c62895)) (.fork (leaf 0x10317b) (leaf 0xd259d244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d87d)) (.fork (leaf 0x1d22a453889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1111c5)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x108159) (leaf 0x5a034)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x14f86e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce18c23827) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee39c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101d1)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16e2a453887) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0x108a0f) (leaf 0x11a884))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14621c42883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1da2c45682d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1c43686b) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1e43b857) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19226448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762d459833) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x156ea6290)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1be1fc2f84f) (leaf 0x5209404805))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x400708de1b836050060)) (.fork (leaf 0x15623c4688b) (leaf 0xf05d93b0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1ee1e43b837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfa1c436865) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225c43817) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1b235464899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a2ac5182b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x151872)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21a433829) (leaf 0xfa1d41e835))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xce595242))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e2bc53827) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ca32462885)) (.fork (leaf 0x1021c436869) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x14621441803) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023f4708c1)) (.fork (leaf 0x1622bc5588f) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [39, 63, 111] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1656c3298)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xca18c22825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b446885) (leaf 0xf4de23c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f22043c875) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc58841)) (.fork (leaf 0xfe1c437867) (leaf 0x119802))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021fc3e841) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x107151) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xde1b435863) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16a2644a885) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1d22a452889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0xf21d42a835) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13222443885) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x64048)) (.fork (leaf 0x1e2304588a9) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 51 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15e6b5294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1c61ac31823) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a24446885) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x108177) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1b43282d) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f236464899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1762ac4582b) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21c434849) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16a2644a893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35469895)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1622a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10e1c5)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a458871)) (.fork (leaf 0x1ba2744681d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x104159) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x16c6d129c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xee19c31847) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x103133) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a22444788d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e238468851)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10416f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62744d88b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e438841) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023fc788c1)) (.fork (leaf 0x1da2c45688d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13e2644b893) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b899)) (.fork (leaf 0x1fa2043e83d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x108175) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x19222442809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762d4598a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x15aeae55a)) (leaf 0x10f1b3)) (.fork (leaf 0x1c61ac32863) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce39471863)) (.fork (leaf 0x15a23445885) (leaf 0xf15db3b4)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x112a23)) (.fork (leaf 0x15a2a452885) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1c43682d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1c236464859)) (.fork (leaf 0xfe1dc3783f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1d62b45588b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x17aeee2a4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21a432829) (leaf 0x19231c24847))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10f1fb)) (.fork (leaf 0x1622a4538a5) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x19a31442845)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11b886))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746689d)) (.fork (leaf 0x18a29444885) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c4578ad) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 57 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x168eca29a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219c31827) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11518d) (leaf 0xf5de43c6)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c234464891)) (.fork (leaf 0x1f22043c869) (leaf 0x120890))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x120e3a272))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13a26c4988b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1da2b45582d) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x158900)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0x13225444885))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16a2744a885) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ee35c69897)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22c454829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc571238))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444885) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 52 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 63 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x161ebc296)) (leaf 0x1ea2d452835)) (.fork (leaf 0xea1b432863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d2394718c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xf3de03be)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1f21e43b875) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23d474879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34466))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1c43786b) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45588d) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1558fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434849) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23a454869)) (.fork (leaf 0x13a2644a885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x10617b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1d22a453829) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1e43a855) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14e23c44887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5d03a)) (.fork (leaf 0x1e2304588ad) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1706d929e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21c434867) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c4a893) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1151d1)) (.fork (leaf 0xfe1f43d86b) (leaf 0x121892))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2a453827) (leaf 0x124641274))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32462885)) (.fork (leaf 0xe21bc36851) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c42883) (leaf 0x12789e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13e6754e8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x2bf)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21b43582d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a32c4584b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15226444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762dc598a3) (leaf 0x153ea053e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ac036c06d10e5072e5f589c483930b040e4c14903c103560af80d581aa2f7a0e3ca55038f2924049415d85aa057616e815d97be057659c8bf281c303840ae41c580160716313837883871e440e1c7870125038627f80e181c22fc20e0cbf11659032654680c99512032606481e0837f13c40dfc4e1164d035e38a80d78e1a035e5e980d780e2035a0dec53717e106ee52c81bb8fce1dca0dcc5ef17a502260448092836f0b5418941b594b206d653284ce8317161c0c5cbf3031706ac0c5406180c204620d9c0630367019c08c411797ba045e40081178cf6213a00dc1170037006c12e4169924e05a60b481b3863a2fa20d8c14917a506be2ea8bd283570b7c0d5c8a117b906a638981a98e1a095a0d3c69d17a906965a28bde82bb05745f941a3844209620cfc655011d067608d80c6833301e40cc419b909e2f72002c005011d053e099814f829e046a0ccc49b03c9065e1028197826e07a20cac149032b01c40f5404389a6010e02184ce82fb05f40f4419388b6064e22f819397e2064e5318be6832317445e9418b97e6062e0ae818b97422fca0b8c21902e1062610c8260830f19ec0c3c689011d06165d18bf2830708340c1c7e917c106060508bd282ef1a745ea417382ee05ca0bfc4d302ff133c0bfc05102ff010c048417d981a07920bdca6502f7296426b417990fe05e6443817997be05e610c8bdc81bf17f406fca610ee502f622b80bd81be2f9a059c0b3017b02f4046416597e205960708b2c82b305940acc159012105de174817791022f7a0bac2e502eb0bac0bacbe102e722245ee40ed80f203b20b8c2b502e304dc130416f90fe22ca0b6cbd302db176c0b6cc730ba505760ae816d960e2f720b5cbd702d701cc0774169924e05a649b816786f22fa2065c9c50195058e0b9809082c32f540b0c5fd0d35057e59d815f8aa22fca0aec0e102bb141c5f8415b964e2fc20abc27d17b905562998bf082a30a945ef41478292051e0a6814797a6051e2f78772828b0c741bc414381da2f5a0a0c49103c104f616e813d85aa04f616f813d97e604f65ef813d96722e8209dcbf302772ce409dc87f02772eb45d04139954a04e65518092825f0abc097c2d9062503ae39880ea825b24b4096c931099d04ae1ca84ce8253082c094c48f025316d426740a597e202965d880a4824f2f9c093c8bf024f17d4093ca61024f2494474412585ba04965ee812585ba049616c812585ca04965ef81258fde213a091cbf102472efc091cb2702432b84090cae304ad047e5f0811f8b72047e1058312823b082c1894007800e10a201bc0370119046e253811b893e024208cc87117bd045e270825682072fcc081c5990207040c08bc4a7012104561ac8be682272fac4e1402f97e600be017811380621672053cbf1014f2efc05341118e7e04460b88bdc821f26c4087c9bd011d043610c8260820f17bc083c7050ef9026e3c9809a820b0b7418b41038b32040e028859c82032cb45f840ff97d603fe49580ff935e03fe50180fd93c2023a07dc08301f71a2407dc08101f72f7407dc2dd01f32e7c5f940f7953203de2498be881eb135c07acc5709a103ce02d808e81e3275404740eb8e7a024a074cb37173d039e52380e794a2024a072c48f01cb081426740e392622faa070caff01c32be4070cbdd01c314345f940df88b2037e22d80df8bfa1dca06ec4e101bb13a45c240db94062faa06cc71101b31c0404940d782a2078206ac54501ab2d245f940d383d203460d080d183520242066cbdf019b2d0c066c6c510e1032e5eb80cb938e032e4e080cb81e2032603c8be8818f167c5f9409b8f32026e0d2809b8126026e04d8090818b199c34d40c38b3a2fca05fc92d017f027c05fc3cf17cd02ee4568be0817322b45f0406f97d601be501806f80de02e664b808e816f22d45f040b184fe2f72057c077015f0284057c69b015f17c45e940a997e2029e5708b26814b2bdc59440a38e6a028e3a18092813f2f9c04fc927013f24dc04fcbe9013f0c741a9409d95c20276571825c80f7129403dc4ad012101de03b807b97ae01ee3328bd480ef029403bcbd300ef19ac5ea400b80f6002e5eb800b8c4a002e03b8bd280130024005cc630015026e004809b98c2002a003c009000f317c0054005800a001e62e80068133001404ccc5b000d025e002809798b2001a04ac005012b3094003409397de024e5f28bfe81232fb4048cbe317f9023e5f2808f97de2fea046cbe3011b2fb45fc408b947a002a044ca390015021e518800a810b2694003408392de001a040c96b000d01fe4b4800680fb2574003406f92ae001a036c6f9001501ae37b800a80071b9400140698c9a001a033c649000d0196323800680c7191400340618c86001a02fc641000d017631f800680b718f400340598bc6000a02bc47700110156239800880a711c4004405188de0022027c46b001101362198008809310c40044045885a0022021c42b001100fe2138008807b1094004403b8842002201cc41f001100de1f68004806b0fac002403387ce0012018c3c3000900be1df800480570ed40024001870e0002014c1f90001008e093800880430494004401f823e002200ec11d0011006e08d8008803304640044017822e002200ac0970009004e04a80048023023c002400f80b60002006c0370001) (q (ReplayFast.packedGroup 6 0x1960c880658d4e0196465806580ca02b2092cbd5024b197c092413597be04d60fe8135990a07fa092c5ef03a9041e0c38107811e041e57e8124818b2f54062c5ef0189039e02d80e797d6039e59980e782b6039e11e80e7844e039e2db822281b30064048407f88b2133a036c1f7046d0136112804d80da2f7a003c2c3000f0364003c007009b082c18b40078356001e0d480078586001e07b800781b2001e03f8007952e001e08880079506001e5ea800784ca001e0358007815e001e0268007800e039e45c826e809b2fa4026c70f009b1c04026cbd3009b071c026c14517cd001e003804d89ca0132057c7d704b501fe161807f81b201fe5f8807f835201fe5ba807f820201fe043807f849201fe03f80af84160c5a03fcbd500ff036403fc11100ff06a403fca9700ff2fa403fc2c300ff099403fc19300ff03dc03fc1ab00ff039c03fc21100ff095403fc1dd00ff133c03fcbe700ff0e6c03fcbeb00ff072c03fc0af00ff22e403fc0db00ff09a403fc14300ff1ecc03fc07f020f01cc083c10f020f2f4c083c65502d9039e54b80e797d2039e0c980e781ee039e53080e780d6039e5f380e7872a039e26780e7826a039e10b810681b32f5406cc26501b303dc06cc1a901b316dc06cc5ad01b32fac06ccbf301b32a0c06cca9701b32dd406ccbe901b32fc406cc9b101b3044406cca6101b3291c06cc0e701b3040406ccbe701b303640d7caf5035f0e540d7c10f035f04d40d7cbd3035f17bc0d7c19f035f170c0d742658416099213cc5ef04f509960d482658586099613c826583ba099618b826484f71c3c3b942798b6e09e65ba815a84ef06cc0e940c1818209de3608277811a09de04c810e84eb21fc45c427195ea07d20fdcaf7038106a65ea81a9892a06a610581a9814606a65e981a9858606a60c081a980ee06a62f781d4830303b45f5407598a6077a003cbe9000f02f4003c04d000f01d4003c77d000f2f9c003c5ef000f001c5e94145872a04d60a28be880a71c3c029c181035101365f4804d817a013603a804d8efa01365f3804d8bfe01362f7804d872a01365e9804d89b20136039804d863a01360fd804d84e2013608a804d80a6013609a804c828b01cc0a24107820e2f4a0e2c879117106760ce8bf2835f06bc0e2c1c503b109ce0508256836301e40d8c5ef036306c4138c5fd04e32f9c138c5ef04e10046008815684e32f4c138c0a104d717fc135c5ef045f2f4c117c31d0049075e098822e80bf075c02fc05f032109960d582658fae22e2126c1310087010c126c26509a508c6269823198a2135a0e2c31f038901a60fe806980d207ca0a9cbe702a72494118400782a6001a033cbf300cf019c12540eb826e0322035ca9300d72a0c035c06b01d5062e06a818a80d706ac035ca8300d506ae0ba81aa835b17d40d641eb80fe04920e4c4d10393134c0e4c43f049906860a5817d8262046a099c1a1026704c40f5407584d61dea02ac17d00ab249402ac0e300ab04b402acbe900ab010c02ac4d300ab112c02ac07500ab0154099c141026704cc048413d808604f6269813d88960992095c075039104765f0811d8b6e0472049c39501271244267408b88ae04aa035c15d00d70b540354089880a0226201808c80d70224035c06b011704f4045c08b012509be5f0826f840609be2db81dc84db04dc12b4269801609a6088826884b72f8412dc21704b503ae0758bdc84d731f43be42698dae050a132c0550121098e222809084bf1df412fcc830eed03b608880ed938203b64e280ed81da2fa2044c06b0111096e2db81dc8223271c5f540a380e20722004c0a300130024088425588ba04aa129cb391709013e02781ce84a305745c2424d88fa0242125c0ad01f1092654182499526024a0d5c1ab17e505b62e1816c848f27045f44223825a07de2488be880cf07dc033c06703dd0216042808e836b064c0dac2230369001e18d8006846f2fa411bc395046d09165f58245815a03c2120c183046508f65f5823d81e208f6492823b810201ba11cc655047319a411cc0ad17d508ce18380b882c72f5c0b1c65f17a503c61198bea815b277407840ab815a02ae055808c822304440b140498092024211bcbe9046f01d40a2423580ee08d6050823583720752119cc9101b505160a28be883372bdc0cd422d917e08b2118cbe7046317c4118c8bf035908be10d8260845b01dc116c0a10321067e334819e845710fc115c44b0121021e0ad8087810e04020ddc5ef037508a65ef8229813607ca026c04d0121089e06d822780fe01ba111c12d04430e7c5f341b797aa06de2fe8176834b06dc5f0415f82be069208fcbc7023d06de15681b681932a2c0644147826e051a10fc16f17c104be0978be0842b22b45f0409f925a027a109c2a917bd083e13b8bdc841b16645f9420991662f82103c8af17c108064358bde83ff21b45ef41fd90de2f7a0fdc37f17d107e62988bf0804f009c5e941f790962f720facb2917e107ce4398bde83e3214c5ee41ef90a22f720f4c30d17c1078e1898be083bf14e45f841dd86162f820edc31117c107662ed8bd283af175c5e941d58d362f520e9c6a317a9074604b83bc839f0e045f440ef81de2f5a0e6c6a117a900b60168bd2804b00945e941ad91d22f9a04dc1ad013501b610f806d90062f72035cbdf00d7) (ReplayFast.packedGroup 6 0x41c5ee426997c209a65f88269834a09a60f1826997ba09a616c826997e609a65d881f084cb2fac132cbb10489097e5f8825f977a056a002c00502ed08ce0c1823284b72fc412dcaf704b72ecc080417585d205d60ba825b97ba096e4508bf284432bf40fa40e381c60882126c079028109265458b84848f082c0a041c997aa07260c381cc82c72f1c05c41518426054602b81508013002412f4161830e05860b08bdc8183058c0e440ab81562f8205ac0b5018107fe0ff8bf081f706ac07d41dd95c60772053c0a717c108fe0fa823f90861dda11ec5470b0908ee282808c846f08dc5f040fd93b203f211bc7e70171057e028815f8ada057e0af8b84845b133c116c491048d08965f0822590f208220d4cbf1035329840ad4007800e06a2061cbf3018705d406141fb97c207ee443820883e307ec5f841ef844a133a079c1ef01e703cc0f8422598d6135210bc0a1042d086e0af819c80230054008421797a6085e2f882178142085e5e982178c4e08b2030c05d00c107fe57a810083371b045ef404783362f72012cbd3004b04fc012c073004b011c012c31d004b028401241ef83de07fe04181f083ef2eb4129403183f200c601881de800f2a2c00341e98eea07a6640877682b32f740acc49f02b106ce09f827282b3046c0acc1590367086c058419197e6064659c824a831f07540c0c1f702ed016e0ea805b80b605da03fc21100ff16dc03f406380c6060602e81d282c32eac0b0c1ab02c305740b0c2d502c303ec0b0c1b3021d044e089816197e205862db8161841605865ea81618586058602a81618bfa0586053816183aa05860bb81618cae05860c0816197ba05860ae816083032fac0c0c689021d05860bb816197d605860c8816185ba05865d58bf28227044c0b0cbbd17d504ae24d858482272f54089cae102272984089cb33022717f4089cbeb02270754089c1770227195c089c083021d035e16380d681570574053c1e3014f30bc0f440058cfa001202ac055014f2f1c5f54055858201560558055830601563eb805580aa029e09280a78226029e5e980a7814e2fa202acbd700ab0154095cbd5025708d40c040ab917202ae5ea80ab914e02ae09580ab80ee02ae055816197e205860bc816194c205861608161828e0482055c0ab02c304ac0b0c05502c32f540b0c5fd02c305dc0b0c5b702c3229c0b0c1ab02c317f40b0c18f02c305840ffcbdd03ff21e40ffc83b03ff2f7c0ffc2ad03ff055c0ffc31703ff08443be418f8356063e43f818f97be063e156818f84160c5a0b0c8a702c32fcc0b0c4fd02c30b040b0c1ab02c317f40b0c15702c30c5c0b0c18f02c308440b0c0df03bd055e03b8157829a055e40e8256815704ac055c1ab01572f54055c5fd01570144055c1790157139c055c16101570b0c055c2ad015708fc055cbd701572f7c055c6630157194c055c879015721fc055cbdd01572fcc055c4fd0157055c055c177000b1a34002c00501550586028816182c205e65f8817994c2056a0b0c5b702c306ac0b0c05502c3082c18b412b97aa04ae2fe81d481cf21e4073c87f01cf2f74073c4fd17e501565ea80558bfa01560ea805582ee015602d805580aa039e11e8be880ab2f5402ac5fd00ab075402ac17700ab07fc02a40a7892204aa02acbd500ab17f402ac1d500ab05dc02ac0a700ab2fc402ac30500ab0c2402ac30700ab038c02ac0e700ab1f5c02ac8b900ab124402ac4cf00ab064c02ac45900ab02f402ac77500ab058402ac83b00ab05e402ac05517e5039e24880e682c712240b1c44b099d058603b8161829a058640e826081cf04ac073c13d02c501565ee805581c601565ea80558bfa01560ea805580ee0156053805597e20156182805586120156183805585fa015627e805580aa039e00b80e7818a039e21f80e78896039e04880e78236039e23e84d2802f2f7400bc21b002f098400bc0170161031626880c5899e0316244811a80ab029c02acbf100ab0c1402ac30900ab0c1c02acbd500ab17f402ac17700ab075402ac0c500ab016c02ac66100ab2fac02ac23d00ab07fc02acbd300ab2f5c02acbe900ab124402ac0d700ab04b402ac05501cf1f5c05e40a797aa029e0b080a78bfa029e0bb80a783fe029e02d80a7847a029e5f480a797d6029e49880a794c2029e18280a78612029e18380a7844a029e3eb80a7842e029e41080a7903a029e05380e7817a039a112c491044b04ac112cbd3044b0494112cbd7044b01e4112c1e104470794111c14b0499085e5ea821782c2085e2fe821782ee085e02d8217847a085e5f4821797d6085e03b821794c2085e18282178612085e18382178922085e0a38217825a085e090821783ba095a0fbc05b03ed07fe02d81ff97d607fe49681f78476036a0eec19303bb14ac0ad41db82ea076e16e820881f32ce407c41d9829209ca0e5c01d005904f6248813d80f204f60f2813d828204f6098813c831f064c0c7c1ab031f076c0c7c317031f229c0c7c18f0ee504f609e84ce838f2fac4e0405195c601462748bf08093014402441ad97ce06b645f81ac835f06ac0d7c2dd035f05740d7c0fb035f2ea45f9419f8f12067e3c08bf6832307540c8c05b03232f540c8c191033f078c0cfc0fb021d06460d581e282db20fc0bb406597a601964ea806593ba01960cf806583b2))) (q (ReplayFast.packedGroup 6 0x2360b681f480e705240dc406f975a01be5d381ea809f05240f0404b872a059a020c2cd0083060c020c14903c100ee1ca803b8922135201ac2cd04ad00b6166826c80532fcc014c06104950076169819880270b34075400f858e03b2006c0f5001b2fa44e0400580de036a000c1c700032fa4000c66700032f4c000c00500032fac000c001001b2fc4006c3fd001b1234006cae1001b008c006cbe7001b2ef4006c15b14c10016000800597e2001657080058cda001632b8005801a0016002800f97e6003e0ff800f811e003e4d88bea800b0444002c001000b2fc4002cae1000b0034002c077000b071c002cbe9000b199c002cbd3000b01cc002c005001f195c007c66d001f2fac007c101001f02a4007c165001f16b4007c227001f26c4007c10f001f041c007c1ff001f020c007c1a7001f239c007cbe7001f0c74007c023001f012c007c0f7001f1224007c22f001f00b4007cb85001f007410d400d800200365f8800d977a2faa002c657000b19b4002c001000b0014006cbf3001b2fc4006cbe1001b2ecc006cae1001b07fc006c08f001b26c45f54005800a003611b800d800200365f8800d95c20036002800d838e00365f4800d817200360c1800d8cae0036054800d820200360c9800d844e0036071800d892207ba002cbe1000b0004002cbbf17e1000633380018cae000633680018cc200060e380018226000608f8001800200160068005801e00165f9800580ee00165f4800597a60016039800597d600160568005800a004e046801397ce004e18e80138222004e4d88013821e004e0b5801381b6004e071801382d2004e0278013839e004e01a8013802600a60d38029850600a60d78bdc80272f4c009c31d0027012c009c26b002700b4009c013005300ec014c01d04c5003e089800f800a003e16e800f97ba003e0e3800f97d2003e5f5800f8cda003e4d8800f850606c2006c2c70225000632b8001817e00065f980018cda000603b80018cc200060e3800197d20006333800197a60006039800182260006062800197d6000605680018b6e000608f8001800a00060888001828600060b5800182120006085800185ee00060468001852a00065f38001863a000622b8001839e00062688001801e0006000800d805200365fa800d80820036016800d801a0452062c2c7022502fe08980bf800a02fe16c80bf97be02fe16e80bf97ba02fe3f780bf8b6e02fe08f80bf835602fe33380bf97a602fe0e380bf97d202fe03980bf8cc202fe33680bf8cae02fe03b80bf828a02fe08880bf828602fe0b580bf85ee02fe06680bf817e031607980c58506031614a80c581ae031604680c58eae03165f380c5817a031618e80c58096031613580c5839603120a2c2c70225047e5f58c988227044c08fc005023f2f8408fc1730411044e5f08113978e2faa07ec28f17c1033e10180a680db03bc0884005800a01b608f806d838e01b65f4806d97d601b6333806d97a601b607e806d822601b65f3806d828a01b6067806c828b00140a2c1c7028b2fa40a2c667028b2f4c0a2c073028b0b1c0a2c077028b19840a2c0ef0221047e002811f858e047e5f5811f80ee03b2089cbeb02272f0c04640fd858e03f62db80fd892203f610580fd811603f65f380fd823e0236089808d8bfa063a019c7d704e90046019801180220232015c1df005700ac0aa402797c2009e5dc81fa804705145f44005800a008e0c1802397d6007e0b18be0800b0a5c002cbe1000b199c002c1c7000b19b4002c657000b01dc002c291000b001400fcbc5046d00165f0800597a600165f4800580e60016248800597d600161128005978e001610f8005841200165f9800581ce00162d48005811600165f380058bfa001614c800588960016002801f89a6007e106801f81fa0a52002cbdd000b1244002cbd3000b053c002c11b000b079c002c023000b007c002c021000b009c002c20f000b0cac002429997d60a6624882998b520a66045829997ce0a662fe8299978e0a66096818e85232f84148c7d705230a445f5429797c20a5e333829797a60a5e0e3829797d20a5e039829797be0a5e5f58297978e0a5e05c829783060a5e14b829985760a660a08148852f2f8414bcbeb052f2f1c14bc0b90fad0a5607180da84eb2ee413a419197e606465d58190844b2f84112cbc704490a3e3eb828e85232f84148cbc704290a3e5f0828f977e02e2137cbad04df2ce4137428d89fa05520f0c07103c107ae5f881eb8b6e2f8205fc2dd017f2f7405fc08f017f061c0f5409f97e2027e52c825e80eb01d40de401397d6004e5e98013815a004e122801381b6004e5f48013813e004e05f8013863a004e1e88012851705cc103428780f20792142c2cd050b04dc126411797ba045e5f9811781f2045e4498117822e02b2037cbeb00df2774037416f82de2f8200cc1e10033079400cc01900850a0e5ea8283830e05da009c02d0027004c046428183260a0652c809284ff044413fc9c100d9035e24880d78416035a13ec13104fb052c13ec09104fb046c13ec43f09ad09ee23d827b890e0242082c20b0209091e071807e81f32fcc07cc89301f1088e160822381c6088e10582238922088e111824684e70384139c19304e72c640ef404f809e059a137cc931709087e5f0821f975a087a083c2dd020f) (q (ReplayFast.packedGroup 6 0x31600280c581ae03160eb80c581fa0316062810597a604162f78105820a041e0b781079382041e5f4810780f2041e111818e820b0b34082c005020b2fcc082c4fd020b076c082c19d020b2704082c10517d103f65ee80fd859a03f65ef80fd821a03f60a480fd97a603f62f780fd938203f607e8be8820b1244082c24d020b0a1c082c05704f903f616680fd800a03f609e80fd81c6063a07ac0f501fb01dc07ec0a101fb2f5407ec1b903a903d604980f597aa03d63eb80f5818a03d65e980f5859a03d60c180f5800a03d606780f584ae03d60a580f58bde03d616680f5800a03d64e080f597d203d600c80f581c6037e0c081d4819f2fc4067c183019f0144067c1a9019f097c067cbe7019f0a04067cbe91381006603c801989220062049c093019f2f5411a40c197ce03062fe818e8127024c060c0df01832f54060cbdd01830b34060c0d70183075c060c005018306c4060c0f5018309d4060c0cf01832fcc060c2410183046c060c0f3018103d60d880f5892203d65ee80f5859a03d600280f597be03d608680f5829a03d600f80f5817a03d610580f5899e03ce071818e81bf2fa44e040d78296035e2728256819f09d4067c215019f04145f940938126033e16680ec81272fc4049c2cd01270014049cbd50127033c049c0d701270144049c25701270534049c1470127037c049c19301272f9c049c2410125035e5f880d7800a035e0bc80d784be035e5f380d78502035e1838214819f2fa44e040a9851a2fc203ac0cf17c101b61108bf0804f01d45f84005800a2f52007c879016d001606b800597ba0016002800f801e009e0138bea800b2fcc002c5a9000b2fc4002c0d7000b2f74002c0a9000b01b4002cbeb000b0704002cafd000b0014079c0f301eb2f4c07ac5ef01eb1a9c07ac67b021d03ce5f980f38b5203ce03680f3815203ce0bc80f397ce03ce5f5827e81af08d406bc2cd01af01b406bc0d701e7003c079c5a901e72fcc079c16f01e72f7c079c10d01e70524079cbd301e717bc079c00503a900260a68009829200260a3800997a6002652680098bde0022074c87f016d035e05480d7800a035e06b80e997d603a612f80e98ed60752025cbe9009701e4025c4910095035e00780d780da02e2007cbeb001f2f54007c005001f0754007c0d7001f0c24007c5ef001f2f4c007c0a1001d035e5f080d78b6e035e05480d780da035e0bc80d797ce035e5ea80d7800a035e0ea80d797d6035e2f780d797a609fa066c2cd019b0524066c0a104ad02a60548bd4817f2fcc05fc67b017f061c05fc0ad01d102a602880a9859a02a60ec80a997a602a62f780a9800a0752037c0a100df04fc037408f97d6023e4f1808f9242036a040cbeb01031a24040c67b021d01be15b818880db16bc036c06f17e500ee4d7803b9376023a002c005007716dc01dc06d007701bc01dc03b01032f74040c08103e101ee0268046807701ec01dcbd5007701b401dc06f0077001401dc0a9007716b401dcbeb007700ec05fc179017f07fc05fcbe7017f09fc05fcbd3017f1954087403b97e200ee000803b80ee00ee161803b83ae00ee0c1803b80a200ee03e803b83b200ee5e9803b8caa00ee05f803b94c200ee01d8be6817f2fac05fcbd3017f195405fc0bf021d02a600280a997aa02a603680a980de02a65f880a994b202a600080a9858602a65f580a9813e02a602880a983b202a65e980a98caa02a205fcbf104e102a65f880a997d602a60fa80a995ea043a03dc07b01532f74054cbf1015301b4054caf7015301bc054c10101030144040cbd501030004040c00501030b0c040c1d901032f4c040cc6f010101ee5ea807b800201ee03b807b800a01ee161807b83ae01ee5f8807b80da01ee037807b813201ee52c807b94c201ee5f3807b8b5a01ee621807b97d601ee13f807b97a601ee32a807b8cd201ee01d807b83fe043a01dcbeb007702b401dc19300772c4c01dc1210077027401dc14b0077086401dcbdf00772ce401dc185007701ec01dc03b015309945f4409997e202660ad8099828e0482040c07d01032f74040cbeb01030a0c4d8406d800a01b62d68bf2800b0204002cbeb000b0014036c02717b90016040800580de00165ea80058daa0016002806d82de01b65ef806d800201b6166806d80ee01b610c806d821a01b612e806d829201b6273806d97a601b632a806d8cd201b65f5806d848a01b6087806d97d201b604c806d80f201b6059806c800b2fc4002c081000b01bc002cbd5000b05bc002cbdf000b03f4002c215000b0014054c0a917a5001615b800597e200165f5800580ee001632a80058cd2001600280bf84ca02fe07180bf822202fe08780bf97d202fe04c80bf95ea02fe03c80bf892202fe0fa80bf80da02fe0b380bf94c202fe05980bf86322f9a054cbeb01530104054c49101532fa44e0408197e602062d48080810727045f540818152020605f808197e2020607e808197aa02065f9808197d60206062808197a602066378081830602065f8808198d602062d7808182ee020606b80818102020e04180cd81e203360fa80cd819a2fa206bcbeb01af195408740cd8326033653080cd80762f9a062c183018b0b34062c071018b0524062c141018b2fa44e040bf97e602fe2d780ba81532fcc054c5af01532f84054c7e70175) (ReplayFast.packedGroup 6 0x2fa4014c08b00532f9c014c5fd005300a4052c27303d1028607d810e804717bc011c5fd00472f4c011c02317cd02761058be081372f8404dc04301372f7404dc07b013703dc04dc2c30137007c04dc0050137139404dc4e70137027404dc1a5013702ac04dc0a7013706ac04dc2dd01372fcc04dc1110137271404dc9c1013726f404dcbe9013701e404dc0a101372a2c04dca850137032404dc2870137026c052c24f014b07f4052c0b501dd02865ea80a1836202860d580a181ee028616180a1800a028605080a5809e029609e80a597a6029614a80a58472029613b80ac814306ac050c7c101431ebc050c7bb014301ac050c06901431de4050c0ad0143064c050c295045900a64de802985ba00a60d58029832200a60148276813b082c5f0407b97aa01ee5f0807b858601ee021807b97ba01ee002807b80f60276055809d814e027604e80a183b202865e980a18bde02860bb80a181f60286087805a813b2f8404ec005013b010c04ecbdd013b01ec04ec0a7013b0144128409980f2026600280998446063a03dc20b17c101be03b81d480db134c079406797aa019e2f7806780ce01b633481d480cf2f54033c5ef0505012e03b81d4803f2f5400fc01f0097012c033c06700db01dc036cbdf00db2f74036c06f00db2f4c036c5ef03a9019e5ee806782e22f7a025cbd50097007c025c9c1009726c4025c9bd00972fa4025c187004900f610180ea803f2f7c00fc2b7003f007c01ec03d0097012c033cbf100cf2964033c06700db1f9c036cbd500db041404c4067800a019e5f08067834a019e053806785b2019e5ee8067814a2fca01ecbd5007b08d401ecbdf007b012c01ec005007b007c01ec06d007b2f7401ec1a5007b1f9c01ec2b7007b086401ec10d007b097401ec03d00cf139c033406d80da01ee0d8807b97d2020a033cbdf00cf2f74033c21900cf0adc033c00900cf019c03dc2d50515007e0c1801f8416007a036c17700db016c036c689021d012e025806d97aa08d2025c04b00db2f7c036c06d00f705c45ee406797ba019e03380b080db012c036cbd500db26c4036c9c100db26f4036c18700db2fa4012406189ca018608d800c80ab01545f04025836e00960bb802597ce00962f780248097012c030cbd500c30284030cbd300c317bc030c07703a9012e030804b97e2012e5ef804b809601b65ea806d97c201b615b806d800a01b603d806d843201b6105806d825e01b60f1806d84d201b60ba806c80f72fc403dcbe100f72f7c03dc09d00f7082c134406797be019e282806680db2fcc036cbdd00db2bdc036cadf00db0274036c0bf00f5019e28180678166019e0a8806781b2084a030c04b00c32f84030cbdf00c30adc030c11d00c30b54030cbdd008501563eb82148083112c020c4570081012e049804397aa010e4d880439382010e4de804397d2010e0c38043836205da020cbe700830adc020c193008310fc020c22b00830344020c47f00830a1c020c19500832fa4020c0d717a500d60a5803589ca00d201fc5fd007f01540c74019812600660028019808600660338019803200fe0c1803f97e200fe052803f818a00fe5f489c08033010c00cc09300332fc400cc0d300332b7c00cc0510033019c00cc7d70033060c00cc8790033006401fcbe7007f298401fc06d007f010401fc03f009726c4025cb5f0097043c025c061039101063eb8041830601061668106807f041401fc2cd007f033c0204019859a00660028019822200664e0801997d200660258019849a00661ca8019807e0062069c04301a7019c069c18301a70014069cbf101a7056c069c9c101a703145f440678126019e43c88b88087010c033c09300cf2f7c033c0f500cf03f4033c88700cf096c033c0d300cf2fc4033cadf00cf2bdc033c0a500cf1d64033c06716bd034e3eb80d38306034e5f880d3814a034e53080d381a62f9a07ecbf301fb2f7c07ec0f501fb03f4084c05102131f5c084c18302130b34084cbf102130414084c0cf0213034c084cbe70213041c020cbf30083046c020c04102131244084c9c117d101063eb804183060106002804180820426269810997a6042607181098bea063a083c14b020f122c083c24d020f0104083cbe9020f049c5e940d381a6041e248810797d22702082c23517a9034e16680d3800a034e11880d381a604160a58105849a04165f489c081a7129c069c17d01a503f607a80fd800a03f60c180fd97e203f60ad80fd818a03f65f489c081eb03d407ec20b017103d65ea80f5800a03d65f880f5859a03d611a80f5813203d606280f597d22702067c1310345010e5ea80438086033e07a80cf8126033e00280cf819e03f606680fd97a603f62f780fd82ee020207ac09301eb21e445c40438126010e5ef80438432010e15b8043808603d60c180f5841603d65ea80f597e203d611a80f581ea081a021cbdf00872704021c04317d103d642080f5813a0702021c2b700870014021c07900871244021c0f500871f5c021c24d008704cc021c1e500870104021c14b0087010c07ecbd301fb038c07ec39501fb2f9c07ec5f5031d03d600280f597e203d606280f5856e03d65ea80f5828e03d611a8122818b2984062c28117cd024e04980c581ea03160628bd481af24940d640c5846a03165ee80c58fae031616680c58306)))) (q (q (ReplayFast.packedGroup 6 0x34004c00700130024008c28500232fa44e0400d840a001a004c009001b1f5c006c051001b2704006cbe9001b0044006c007001b0014006c013001b003400cc0f700332a2c00cc25500332f9c0d4400d80220036007800d801a0066028801982b62962006c051001b007c006c013001b2704006cbe9001b0044006c007001b0014006c00d00330064010c03900430954010cbe70351006605c801980a20066129801997e600664e0801997d200660148019804a00660ac8164802702e4009c211000d00460038011802600460088019938200661428be88027004c00cc0090fad004e0098019817200fa009c0b90027001c009c0050027004c00cca8b0031004e0288013803e004e129801397e6004e004801382be004e00780138022004e28f801389ca004e0038013800a004e02d801385fa004e0e2801382b2031a008c205000d003e003800f97e2003e22c800f800e003e008800f801e004e142801393822fa2007c009001f1f5c007c005001f2fc4007c00f0027077c009c01f00270024009c0e71171003e003800f801e004e00880138026008607b802197e2008600f802180120086002802180a200860158021805e00861428021859a008609b802197d200860cb802184de00863b6802197e600860308021804200ce130803380ee0752017c00f005f1eec015c21500570044015c00f0057001c015cbf100570014015c2c3005700f4015c01900570a14015cbe9038d006607b8019848e0062008c205000d003e0078011806600464e0801197d200460038011850a0152007c009001f08cc007c183001f001c007cbf1001f1164007c033001f007c007c009001f0014007c00f002303a4008c0b700232f74008cbf30023039c008c173002302a4008c1df002300ac008c15f0023030c008c02f00230044033c2cd019500ce019803f800e00fe101803f938200fe5f4828480670b0c019c00700672fc4019c03f006706cc019cbd30067007c019c009006726c4019c00500671164019c1df0067019c019cbdd006713f4019cbf3006500fe028803f97e200fe00f803f800a00fe004803f83ee00fe5f9803f82be00fe272803f807e01a6003806980b601a617e806980d201ae5ee806b89fa01ae0ac80c680d30024034c01f00d321e4034c8b90fad016e004805b8586016e002805b862e016e0b9805b917202ba01fc211000d0026003800997c200261018009801200fe142803f97d22702004cbe100130b0c004c007001300fc004c03d0013080c004c0f70013002402dcbd500b7001402dca9700b708d402dcbe900b7095402dcbe700b717f402dc18f00b704b402dc1dd00b7063412b403f97c200fe5ea803f800e00fe161803f807e016e1368234807f001401fc007007f2f8401fc203007f029c014c05100532704014cbe900530944014cbdd004b2f54012c0810049002600380098052002607b800997c200265f880098586002601e800980fe0026004803f97ba00fe002803f80ea00fe16e803f97e600fe16a803f82ba00fe0d5803f840600fe01f805b850a016e5f489c0807f1ebc01fc069007f26f401fc0ad052900a65f08029801200a65ee8029800a00a6003802980ea00a616e802997e600a65ea8029858600a64d88029937a00a6014803f836600fe136803f97a600fe03b803f8bde00fe0b081d280530014014c01f0053001c014cbe100530024014cbdd005301d4014c2dd00532fcc014c05104a50066101801981ee00665ea8019952e00665f4801984aa0302004c00700132f54004c9c100132fa4004c9b1001326f4004c1870049001e0038009801200660148019803200fe3f380b880532f54014c2c30053001c014cbf100530024014c10500530064014c09f00531f9c014ca5900530144014c14704ad009e5f08027800a009e16e80a680132f84004c00500132f54004c04300132f74004c9c100132fa4004c20b001306c4004c0a7001305dc004c05b0013057405040078086001e01480078126001e3f38007842a001e00f80078086001e5ee80078052001e04980078012001e1618007800e009e0ec802797a6009e002802797aa009e2f78027807e009e5f38027804e01ae0dd806b82ae0752004c7e7001313f4004c27517e5001e161800780d6001e01480078086001e04980078fce001e5ee8007803e001e272800780f6001e0378007800e0026064800985fa0026121800997aa002600480b080df007c037c04300df2f74037c02900df024c037c06b00df0b0c037c07b00df2704037cbe900df1394037c00500df0374037c15f00df2f54037c1b100df01bc04dcbdd0137057404dcb390137075c0ce407b80a201ee4e0807b97d201ee03c807b89ca01ee070807b81ce01ee27e807b97e601ee09d807b967201ee06e807b849201ee07b807b950a01ee064807b822201ee4e2807b937a01ee143807b827201ee127807b81de01ee0c8807b853a01ee404822880d700a4035c04300d7024c035c7e700d7082c10a402997c200a603d8029813a00a6014806b97aa01ae07b806b858601ae027806b97a601ae2f7806b800a01ae4e0806b97d201ae03c806b831e01ae567822280532f84014c04300532f74014c00500530274014c0a7005302ac014c1a50053026c014c07b00532f54014c0f70053007c014ca8b00532a5c014c06b0053) (q (ReplayFast.packedGroup 6 0x34009c1930027051c5ea4011800e00461688011800600465f8801189c2004612e8011800a00460de801184ce0472004c01900110036082800d801a00460038011891e0046001801197e200462708011800a00460ef801185a2004600d8011806a004608880118b0a0046024801189ae0046105801197c2004612080ec801b0414006400f890608f2006c007001b0b44006c003001b2fc4006c4e1001b0764006cbd3001b0014006c401001b077c006c00d001f060c007c7e7001f078c007cbe1001f2f54007c5ef001f063c007c927001f2b0c007cbe9001f062c095400d800e0036001800d97e20036270800d85a2003612b800d84ba00360ec800d97a60036002800d83f20036018800d97aa00362f7800d800e0036200800d800600365f8800d89c20036168800d800a00360a3800d824a003652e800d97ce00361e8800d831e0036493800d97d2003603c800d89360036077800d8b0a003600a80368007001c001c2d100070014001cbd50007004c001c0170007060c001c003001b08d4006c00d001f2fcc007c00f00231f5c008cbe100230694008cbdd00230974008c0a700230134008c1ab00230a24008c04700230064008c67b00231a24008cbe90075003e006800f97e6003e003800f85a2003e5ea800f802e003e0c1800f891e003e027800f97a6003e2f7800f801e00465f08011803e00460ea801197d2004611c80f0801f001c007c48f001f0014007c00f0023000c008c0170023060c008cbd500230b44008c2350023004c008c0cf00230104008c7e70023133c008c0e30023013c008cbd3002317bc06f400f801e00465f489c0801b001c006c2d1001b123c006c003001b004c006c005001b150c006c5850801000e003800385a2000e001800d829a00365ea800d8026003611a825680072f7c001c0170007060c001c01300070044001cbd50007001c001c2d100070014001c00d00070084001c2350007009c001c7d700072f84001c25d0007029c001c04d000706ac001c48f00071f64001c7db0007060c001c02500072704001cbdf00072fa4001c3fd0007022c001c02300072ce4001cbe7000705dc001c1e9000707cc001c1190007023c001c0590007000c0cf402782de009e00f802797d2270200fc007003f2f5400fc017003f0b4400fc183003f123c00fc04f003f2f4c00fc5ef003f007c04c4021801e00865f489c0801f001c007c017001f060c007c005001f0314007c15b16f100365f9800d801e0036009800d800e0036168800d97aa0036002800d802e00360c1800d846a003612b800d891e00360ec800d97a600362f7800d803e003613e800d8a7e003200fcad9031d003e003800f891e003e5f9800f801e007e00b801f8306007e009801f8022007e5ea801f800e007e002801f803e00863eb8021804e00865ee8021804a00863d18020804b060c012c76b004b06d40c74021846a0086168802183ea00860ad80218042009657e802596c200960468025907e009609a8025836200960e6802597d2009602e802580fa009604280f0803f08d400fc183003f0b4400fc04f003f2f4c00fc5ef003f009400fcbdd003f05dc00fc23f003f064c00f402583060096002802584ae00960138025834200963f3806c804307d4010c15b00432d84010c1f300430134010c83700430964010c07303d1003e00b800f8306003e009800f800e003e168800f800a003e5f0800f8fce003e247800f804a003e0d0800f8042003e007827c804b001c012cbd5004b08d4012c013004b0b4412b402182f600860ad8b78802f001400bc01700430154010c021004b2984012cbe7004b082c012c281004b27045f44021802600865ea80218022008600b802184f200860668bd2802f004c00bcbd5002f001c00bc2d1002f08d400bc215002f005c010c193003d005e0a382568027001c009c48f0027001c009c1bf0027004c00bc76b002f060c00bc005002f06d40c74013800e004e247801397aa004e003801389c2004e0288013802e004e0f8801397ba004e0ff8013846a004e009802197ce00860df802194a2008652c802182020086043802183ba00861688021842a008609480218416008600f802181c600861ca8021831e008606d802197d2008608880219386008601d80218bde00865cb8021971600865e9802182920086038802184c200860f6802181de00860268021843200860e180218336080200bc007002f123c00bc007002f06fc00bc01700431dac010c18300430014010c1b5031d005e05d80178086005e5ee801797e6005e5ea8017846a005e003801789c2005e02880178026005e5f38017837e005e52c801782ca005e0ee801789de005e276801785a2005e002801785ba005e00b8021820600860ce8021823600862b3802189b200860718021872a008606d802197d2008604480219376008604a80fe803f123c00fca59003f04a400fc20b003f028c00fc0e3003f2f4c00fc5ef031d00661fe8019891a1612009ca6102b5004609b8011800e004616880118022004e12b810480230044009c00700270014009c1dd002706fc009c0e50027038c009c77101bd004609b8011800e004616880118022004e12b81048023001c008c1bf14b1003e29f800d88021612004c1c717d1001e0048007800e003601681048013003c004c1dd0013) (ReplayFast.packedGroup 4 0x2e270800b83b2002e5e9800b801a002e002800b8036002e005800f97aa003e00780118456004624180118a921612007cbf1002d002e009800b8306002e003800b85a2002e001800b97e2002e270800b8036002e0ec800b97a6002e006800b8326002e002800b8032002e005800f98a6003e5ea800f82a6003e5f4800f8936003e00e800f8b0a003e02b822a80172f7c005c0190017004c005c1830017001c005c00300172fc4005c4e100170b44005c25700170534005c0350017006c005c25d00170764005cbd300170034005c005001706f4005c0e100170114005c0910017120c005c00f00171614005c53f0017015c005cbf300170a1c005c1e500172fa4005c00b00232f54008c5ef0023004400ac015003f2f7400fc0f900c90046003801185a20046001801197e20046270801183b200465e980118bde00460028011806a004600d8011801a00460de8011808a00460488011890600462c280118a7e00465f9801182de0046070801184ae00460a68011812e00460e88011822e004646780118022007e02f801f914e064200cc00300332fc400cc0070033138400cc2d10033076400ccbd30033003400ccbd5002f0ff400bcbe9002f064c00bc45702a5005610e823a8027001c009c00300272fc4009c4e100270b44009c2570027))) (q (ReplayFast.packedGroup 3 0x12c12e4011800600465f88011801a00460058011801e00463ed801188ae00465f38011800a0046003801185a200463eb8011830600465ea801189c2004600480118bfa00465f08011814e00460d5801185260046008801380ee0752008c4e100230354008c44b00230974008c01b00230134008c22b002305fc008c119002314fc008c2950023018c008cbf300232774087400f8016003e5ea800f800e003e168800f8006003e5f8800f89c2003e006800f80a602f2005c00700170b44005c00300172fc4005c4e100170764005cbd30017002c007cbd5001f17bc007c07703a9002e003800b85a2002e001800b97e2) (q (ReplayFast.packedGroup 2 0x754002c1b117d1000e5f580039932000e0038003800600165f8800589c200161688005800a00260068009801600260298009801e00260c180098fae0026053800997aa002621f800988ae00265f380098bfa00260048011802600465ef801180220056246801584f600565f48015842e006a009c2890027) (ReplayFast.packedGroup 0 0x800397ae000e5f589c48003000c000cbd500030004002c083000b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000021000000110002010000000000020001000000000120200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000021000000110002010000000000020001000000000120200001000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000021000000110002010000000000020001000000000120200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 56, 96, 113, 160, 169, 184, 188, 216, 221, 253] 0x2000000021000000110002010000000000020001000000000120200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ false
    have hv : Q7.OrbitH7.ext p d 110 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
