import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc29833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d44a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca354668c5)) (.fork (leaf 0x10216d) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4768b1)) (.fork (leaf 0x14227c4c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23646a899)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x10d1b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x104147) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x122894))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1378be))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xea1cc31853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x79072)) (.fork (leaf 0x1de2c45782f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc157b2f4)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2cc53897) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb6565234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x1de2fc588af) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c63867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c64859)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x14e29451883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xba56d236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xf21dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746688d)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc59897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19631461883)) (.fork (leaf 0xf61bc3582b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x15623c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba3546685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d459895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5b036)) (.fork (leaf 0x1622bc5382f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11d80a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1b435863) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b859)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234466851)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce39471863)) (.fork (leaf 0x10f195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb956b236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x110197) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61d439853) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11e88c)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a855)) (.fork (leaf 0x108177) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11b806)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668cb)) (.fork (leaf 0xf61d439853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2e45a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x10317b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x73066)) (.fork (leaf 0x1de2c45788f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xc05792f0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0xf61b43582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b859)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x109145) (leaf 0x110a1f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2944a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722dc598a7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1aa33462845)) (.fork (leaf 0x10616d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2b44680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xf61bc3584b) (leaf 0x121892))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235464859)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578a7) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbdd742e6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d21a433829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59833) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434859) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c457831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d197) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744d895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11e80c)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x12789e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2f45688d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb6d66234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x17e2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xbfd782ee)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xf61b43584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b899)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e638c59873)) (.fork (leaf 0x15629451883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61cc35863)) (.fork (leaf 0x1762cc51833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x101153) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69853)) (.fork (leaf 0xf21dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x107145) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa25449815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a631461883)) (.fork (leaf 0xde1ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x19623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x104151) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x17e2c45788f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11d88a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61bc3686b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233448851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x115195) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb9d6c236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f89d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61dc39853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457891) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc0d7a2f2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128820))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622bc558a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x123816))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17a2c45688d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca414043c386620cbc14043bd87760f041dac89912910eae7cb8fa685b30b646eb43a985b237521cac2d91ba50e3e16c8dd0871b0b646e742a3854633b21c4c2a319d50e1e1518ce8870b0a8c673437785463392153c2a719bd0dd61538cdc86e30a9c66d436f854e33621b6c2a719ad0af615e8cc086cb0af465f435b857a32f21aac2bd19750d4615e8cb88697002c658434985ba31621a3c2dd18ad0d1616e8c5486830b74629433f859630da16ac2d5184d0cf616a8c2485af0b5c60c42e185ae305a158cc0905c20ac45fd430385c22fda180cad90b210b3656d82cc85672b5c159414795ae051a020cad700810bf6341871685f71c6c33986d885f32bac41e89fd13850bde41e89fd10c90b9607f8ae085bf37b44278dee85b3372c0008dcc85a701f403942cf985e30c4046c58f011a2ba215eccb5052232da153ccd319aa1a3a152ccc316663312151cce1052a338a078cca1193e31cc5968c7481cf32240738c8a8017002c64d8c8919160a8400582db05ba326c0788c4918b231ac00582dd0596326c0788c9d1902320c6398c7518ce315c1728c46854331745958c5e81e3322c6448c3f16463102005c2f701e20b7462d82db189a0b6461e82d5185a0a9415182a7057a0b3c150800b1f4a3e8c5de400b80162f2a150c2a117b10b3e1678be2857b0af45f842a7854e3002151c2a318210a961698c1e81e30b7416d82cb05aa0b5c6378c7118ba317c62c8c49189630fc6208c39184e306407882b1054a2fe45fd8bf517d205445f340f19812300c60280f105bd0bde16e82db059632146438c7318ea0b8c6358c5918960b9661b8c2f163a30c2171cc7518e631745948c5e85c30b845f2828b17cd0b861528be885bf186457042dd989e0a4c62842db85960b6461d42cb85b60b7416582b1054a302c6068c0517f22fec5fa8be9029e2f9a16ec2d718350b6e16a8c2885b30b6416b82d318390b6616a8c2a85af304c0018c1485ab30841478c2285a70a8c1658c0e85470a9c1518bfe854f0af41538bee857b0b3c15e8be0859f0b3c1698fa31f422eea169c00b17910b3e1508bd685970a8c1588bfc85470a9c1518bec854f0af41538bde857b0af41658fa11f3e2ee2165c00b178d0af61508bd485630a8c1528bea85470a9c1518bdc854f0a9c1588f9f1f3a2eda158c00b17890a9e1508bd2854b0a8c5ed82a5054e3e6c7cc8bb2854f002c5e042a585422f3a151c2a3054a3e747cd8bb4854b002c5e142a397a20a8656d8bcc80172b5c5df400980122d8c005429f80122d84005429d80122d7c005429b80122d74005429980122d54005400780122d1c0054005800a2c340034295800a2c2c0034293800a2c240034003800a2c1c003400180022c14001429180022c0c001428f80022c04001428b80022bfc001428995ba2b6457c428795b62b5c57b428595b22b7457a428195ae2b6c579427980162b54004427580162b4c004426780162b44004425d80162b3c00442579582002a12acabf0015094e55b800a84a32acc005424f9562002a126ca450015092e520800a847f28fc005423d9476002a11dc98b001508e64c3800a846f2614005423590c6001a119c861000d08be42f8006845b2174003422990b6001a112c859000d084642b80068403215400341ff90a6001a0fec851000d07ee416800283f320ac00141f79052000a0f9c8270005079e40f800a83bf207400541dd9036002a0ecc81700150756352800683a31a8c00341cf8d42001a0e6c69f000d072e34e800683931a6c00341c58d32001a0e0c697000d06ee34a80068373199400141b78cbe000a0dac65d000506be2e48006834f171c003419d8b8a001a0cdc5c3000d065e2e08006832b16fc00341938b7a001a0c8c5bb000d06362dc8006831716dc00341898aea000a0bbc56f000505d62b5800282e715a400341718ace001a0b7c565000d05b62b1800682d7158400341698abe001a0b3c55d000d05962ad800682c7156400341618aae001a0abc52700050556292800282a31484001414f8a3e000a0a4c0070a3a00120a0c0070a36001209dc0070a32001209bc0070a2e001209ac0070a2a0012099c0070a260012098c0030a220002097c0030a1e0002096c0030a1a0002095c0030a160002090c0030a12000208fc0030a0e000208ac5030011044e2808008820f13fc00440f989f2002207ac4f7001103ce279800881df135c00440ed899e0022075c461001103961e78008819f0f3400440cd87920022065c3c7001103261718004818f0b8400240c585ba0012060c2db000902ae16b800481530b5400240a785a60012052c2a30001028e14f800081430a74000409f8536000204ec2990001026e1488008813305bc0024097825a0002048c12b000101c6055800480df02a4002406d814e0012035c0a5000901a6051800480cf02840024065813a0012031c09b0009018604c800480bf01c4000405d80de0002022c06d000100e603480048063019c002402f80c60012016c061000900ae02f8004805301740024027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x187e56f87df0b1a0faa255cadf0a7a12aa30dc9431746252230ccd230e46349221cc43915d504060808ae085fb1c6c17e41bb879a06ec38f82888c2b24844928afc886b2bbc21a8b4f086517262e48c06868b0d1464945bd8b7a3daa308c5bd1ed1183e1a28c94859f0b3c61945b58b6a310a306cae91082259446a460b95d20e9c42088dc8c1335cc3d58d748c073a4c4878e948c0335cc3d88d748beb25d457045f392ba143c4a28869050917c617882eb12891736402854d0e31172e39881db0512001414345299b6220246d744b39b0235cc6ba8b4488a72b7c06b8b2501a9103e40287c886e7179c3e4434b88a62b9a1a3c90b120e2bf219fc53310f90c362d5862485c712cc57842dd8d1a1c3a02bc05715cd0b6e0a2851c85972b8c0a2826b03550af60b4817110f50a9e1b9890f15d10a961868ae685470a2c2944145828a103c57140e7914e228c14240e39c820c8c72140bf928e2e9c4a1400b854a172c15182a705aa334415e8347067e002c16582db05ba32c464f8cb318ba0b8c0718c5f18ba328464f8c2f186202fc2f88ade81c730dc62580e718be31746508c9f187e3104071861115c1039e62c8c4718ae31b464080e7192d0cfe19f8c67069603c463e4347869603c41a38c811932002c65945cb830633ea152cd0f1a1a172c67e82a519fd172e16a8ccd06ea0e241b2c18319f10b561b285cb068a326416a83471905172e6578345192632246458cad19422cbc64f434585aa31fc63e82e305af0ac463142d585620cfc63442b1868a172c2e682d505ae172415845cd859e30d22e5c5b5188917262e48ae1180a154460145c99806016c60245c79b7a001c6df45c59bf600146fe45c39c120bc470545c19d9e25dc76645bf95d63cf45148f3a8b7b2bac7b384b11ec916ee7c3829f1f110d267c780091f210d1e19f8c6d069216d416d8c48867f0d1c2dd82cf067d16ee2da8c46859f30bc1678adf011230c20c1ccef030633bc3598cf083072b8c678818315dd16e6042808115d2256456f45b78d1a1ffc3ce45b5987e16bc62045b3993e3284329864d0511108e34687ff084516c6434895d0a6221f22d6c95d0a7a219c43e459f907e23722ccc5370db5165634187148b2715d452584a28b2305cc144458f95d6270c5cf89c48b03234c57441bb8e1e06ec389457d80c20194103457780e201ac103457589622baa24fc49f15e115ce57085e70ae32014312456f8daa2b8a258ca7b09622bc22b6cae10c5206342b5c635051115a653b898f14cd159e3f3826f15c515963058ade8ac72c7c10545618486050c106455f8c0609cc06d455d83c601ca2adc3e307c20a022acc43b087a2bea2abcae7061a0c4458a897d15c1155644688970511154e574884112aa229453b854485e32bbc1788ae68a8f2ba446c8b9f11b506365708629031a18922a2c8d515d114d64df8aea8a5f0914143452b810e035a293c64f0ca22bf2292c9ff13f627e44fe82890c92192c57e45239e3e2804790452195d20a242bf83db11b5147e3958afc8a3b081c58c820a8a372bbc21a8b4d085d016e02d8ae68a33195432b8afc8a2f160c302441d917e107228ac6af0eb21f2a289c74f0e9a144643382848a1f22f428741f383e6143e43389448a1b20043a887ce8a171f8c3e54509923e246414445079406281c57e430b86162b9a281cd291a7d14066b982491ae913fe41988da89fb212c27cc90316e623f2081c10315c113de35587d289eb2bbc1ea844b085913ce46e8ae8836b05dc0da828489e32bbc1ea81f9889a10b20f9c1f303f221f2276c90316ea2402274c6af09cb19bc333442d885a2bba271cf4f05363d4226cc84b13d504160828ae089af0a2441d88dc89ab25d41fc40ff95c22c8407f44d39cca39ea268cedb05323b72261cf710985133e4208aea898f2d4425044c595ce1144185429d853a3dea261c29d1ef112ee4fd89f915f912ce2518b4109311226244862a845b08b4119887a89572b7c3f185cf0c0d122e0fe81ff10f512265b5862c890f17cc2fb862a890b211457541c995c61b540e486d28883066c2208288890717342bc44818cea0a2201bcae708a20c3201ac037006a2b8c56f87e30d56176c3e687fe88ff12bc0f2849e88831104117887a88fb1d04333447b895e127a230caa508c111e62ed89488883066c220446b8e3a1c8457e429d9eea0a747bb44678d1a27aa232c75d0eb20a12231ca9908c31a343ca445f9162100454d84070f360704144445d835e0a2222bcadf0fc6173c3024455833a072c14442cd859a213a224c1a70511111657186d317161b42220c2290511102656f87e3081110e64208a77137d0f761ee8ae8885322fc3ab85d50af1109640287cc88471d4454c8794883b22f4142441395ce0c3c5a4830a882328c45198afc861f0c3c573440f8cf62baa206c7510801102e24e8af088132b7c4ae85db0c09101e47c820111fd100654d879487ff1a2c14243fd8d121c3a1fdc84b11f10fe64808ba111fd0fde35483ce87eb266c4ce828487db2a5c57843eb8c122b7a1f4c3d5098212621f3c96d12e62bf21edc90907b50f96199833505010f761e288d907b7243414443d18c1a2b7a1e7c689133a199a1e6c719170e1c4a1e5c10902160a1a1e4c83f13fa27021e3c89b113e0a121e2cae911aa08a446c4329865a) (ReplayFast.packedGroup 6 0x3a6a1b7c36f0d7a3a121b7c36f0d7639c21b7c33d0d52397a19ec33d0d4e392219ec2df0b8e38ca16fc2df067a0dbc1c68de085bf0b7c70e433d8b2e0cf43528da48b2f13bc3518d8e89df13ac3508d7a89d713a434f8d6489d313a434e8d4e89d30ddc2e48d4086ef0db41bb8d2a86db060c1b68d1685a70a3c00983c305a5060e1a881831a09132e39481d30b9511f635a899305221a24338847c88b70a444cc875909d10a364bf859682970a340a542bb88b60aea15cc4cb05710df6277837c864f13bc19342d189de0b4215ac4eb05690ac615886d485c30ac464782e10b7e329a1a8c2b106a216ec64844e389c616f2368c6d10b791d6e78e8f2c8eaf3c7479547559e363caa3a5cef71e151d2677b8f088e8f3ae41d4473d9d223a9a39ace8f1d4d1cae7488ea48e473a3c752470b9cca39f2384ce671cf91c167338e7a8e0338f472946fd9c7e394a37bce3f1ca91bae1c38e268b8b171471442d99b320b62374cd9b05b11b8e6b88d848dc335bc6c246db9ae2361a36ccd471ab1002e0058d368daf002c69a46d5991e0d42158c6d50562319236acc6118f50d267bf834887133df41a443759efe3e0a1b2cf7d1f050a861508d1e86070a8468e400b8542002c69042d58606341a150c6d506ca0e241ba82a105aa333a36ac3031a151b4e1818d0886933e041a4429d9ee60a722decf610b7918467ae861089c73ce427146d19e6e138a2dacf350b691b3e79985b48b831b3477643a99d960ea21cacec90729134676384d10b823b52268c4d11dc51b3636386cd1d82170476846cd89a23b7a363ceab0d8b3a5c361ce810d7b39b435dce5b0d533914353ce2f0b8f0b7c70c43879bd20e1a2e2cdeb070d0e166f3838486e3378c1b845c39bbe0dba16fc38d0b8617146ee82df1be117162e28dfe8b87170c70642d99b5a0b621aacdab06a90d066d383408a53368c19e438d8d4a0e342e38da10a5236ca2e3c5c71b811a966c586a39aee1a866b0869f9a961a7669e85c99a4e0dde689836d830634021a8cca505c1060e2df818306ee0db46638ca306a1060e0c18cf28b7f32342ddcc6118ed0b3e5fa82ce87572fcc167434987560d242dd8f8c86930d247ca43ab875616fc2dd8f8a8b7f0d247c944e389c63d342df8f4289c7138c7ab45b58b6a3d2c2df8f408b6b138c7aa43a98752170476c43a989a23b9a1cac3950b823b5a1cac4d11dc90e3e1c785c11da50e3e2688ee0870f0e1c1c782df1bf10e3e2e28e06870f170c70a4385870a0e1c16f8df6870f171470243858b86384a1b8c371070a0b7c6fa43858b8a380a1b8c5c31c210dbe1b7837105be37ca1b8c5c51c010dbe2e18e0e85b30b641b785291b750dbe2e38dc886ab0ea41aa85291b710d562e38dc686830e541a085291b6d0d062e38dc4867b0e3c19e85291b690cf62e38dc286070c0c1c382a119960dc2181c18319ed0b86170838506de0d5466442e1830633d2167c3410b6a0b3c19e82e10606172229fc53f007e2b7a34dc99515d51a667a2834b1e8d0f064be8ae107822b9a28fc90b120e147c1ed455d851e02542ae4139852206140ac81388c170e8c305457f87462ba453b860a8af30a3c2bf85788b0f0a3c2c385788b2b1c6c2ca4073851e01ec0394607900a0dca2cccae30e3e16622b4c28f015e0254039456380a62b9a293c2430286158c2b044e585221392292c56915e1145e4fc89fb0a4e1492250cadf0ba6145a241c28f0905121e2438ae088530a3c21442fb85f62b8a17bc00505ed0f3e14883ce87ef0a441fb43e987d22bc21e8cadf0c0e2db41e8449d95e212845a9849c81ff03fc08140ad852602b234bc4a115e1126624c8af08947128c5784007800e208234ac6db15c50d7e1af8ae88d27000441746918536291a342c9c115d513ee0028864853f0a7c27d40db81b62b7a302c60515bd19f63038ade8cf7236c574466d91ae2ba2154c001055119a646c8ae887a70a4409c435d86ba2ba21b0c36115d10d8e1b18ae886cf0d9c574429985320f4a333c2950d4d1996147807281ab035456f40df81be2b7a06bc0d715bd036606c8ade81bb037456f4033851600ca0d9c1b315c506b60d68ae2835306a457141b183622b8a217c42f15dd10ce2198aee886310c457746638522199a14bc007052d0c261848ae6886f10dc577466193862baa32fc9c515d5197636b8ae28cb71b4457146598db22b8a32bc6d315c519564e38aea8ca30a7c561431186222b9a327c30715cd00260048acc8c97297c5784649937a2baa322ca6715e118be5318af08c5b298457840fd81fa2b8207dc0fb15c1126e24d8af08c5718ac5704629851e15e2312c62f15c1183e3128ae08a8718b457045058c522b821adc0090a090d16571872114421b5a16bcaeb144e12c429a403f807e150c57142a186b60a846548cab1942327c0788345054232a40788c9f194232ac31d8c8b191e31e416b8c5d0bba317a1a2cadf02222b846448c8f18f20b5c62e85e918bd0a86307834519163224150834519121924307864505ae31ec63083410b6a0b3c19e82e10b920c0c5f98b1117e919261a28c890c1e2b7c63a8c790c8a0b5a150cc7318f20a8416b464598ba02d462f46439b3e159c6ce463f9d26142474a463d8f962e3c3e746278fc614520d5c1ab15c5188e17482ef0501188605e80bb0501))) (q (ReplayFast.packedGroup 6 0x74e6918d2503a6076c14346338da60a846998d31118e16f22b5c6330ad52616570850516e2150a4c1c205013208224c0c10d021e2bea3b3caf113020f8c3b3855a93032bc42578697094607a41e1476787861d9a4bfc0f106a222dc644497d895e0d7a43bc95f07820dfc4a644258bce109242dc6c70ee1206e57488770cd91f5e2ed863c87570eac3eb474790361d1a1c7c85b10360e3a1c6c69910b6206c167881d071a3c52268c81b09a11b4e34c86d28a5320742944371903a0dc2277c699059e13bc6c94385903a0e12375c81d0dd50c0e34c830285ab1a6416a4183859e1a640c142a18d320a8216fc2cf0d32207416f45c78d320b3c2e344eb8d320b3c275433d859e1a6440e833d1cb916ee16786990b7525de167869909de36321bbc699059e0dda1b6c699059e0db21a8c699059e0d42078c699059e03c2274c699059e13a46b446d980161b62368c3ab0da1138e1d584e28b6b0eac2da46cf87561b3a3a5c85b0e951d2642d8748872b206c1ca43a990363aec1d4496f90b63bca4b0c85b1de906c656f80b3073e036a0d5cadf021600f406f415d82ba0f4a016c1ab005a06c22cccae1026e15342b6453795c6166429b871f12c125ae3a6874f0ffe1a340fd82850f46055c16e40dd81ba2c3c06d46698cda2e6c3344969818a0a1a4b2cae30d2a25865c0856e92672bbc2288187085924b66b982631ae924a657887511536192a493c5a311f9249654c868d0f39248e650863b193d24860a286790419246e793852292333c7c7908a11142e0f9a48bc2cf0d320db430c85029227021c0448544922321a447bc9551289036656f80d91632037247ac081048a0832475ce2d1ca2238671a88dd9c2e387a46dce4d1c2e1a7246cc29d11af184426188d0919b1e5c5c887948daf1f8c0438ade80171a6436b88d71a222354466800a91af0c0c00548d5838e33f242dcee90d363baa34cccc3028a33121d5c69915dd0b3e167885b15be15041d5481b9d7e3af440d88d392d62b7a468cf850691233616a82a08f8f1f1c57445e58bca153c3c348c78c3233fa025c04b006a00ca45ccae10bc2169431248b79942044464f4211842227ca455c3a30735229e2f085e50509224611781ff11f520964aa8824911f014c43c4887845e07fc4814879807600ca0a8c151029e183a31cc62b02c6183a31bc6370c722bf243bcb6d09e5012601a80490065120e2d2848290eb28a4575422590fe089443e4873858e0aa2108c21113d521ae38d86810e3121962d587a08ce70c6414342fb95c61c6c33982fb16d21a52431c71b051121862d588f890bf35cc3da8d7485c3186469642b19d0e3a72078c2b101e20b8242ec03f0a7a035a42dc3ab007e0b3a42cce1f1c691cde69187371a4900ae06d802b01ad071e69181c71a49215e1ed84f907f221242d0828890ab1a0c4f981d10e2d214e48685a111fd21463dc8288909b212414448478b5e1e5240ac2dd0d1a2052422cd230e62349241dcd491aa120de3408717039e1e7a417c6810f3a073c38b482d83220a22415c10b15c120a66b987b91ae907063cd81c10f29209e279819b0a892096421816c90470b2447c42e785da0b9c1404821812602b240fcd230e52349240ecdd9090a376a40dcebd075a3afa40cc5a311fe06bc3cd48179206064c47c481582ca1c5a409c67713fe1922091cca1193e048c09282869023198c14248038d662b8a3fece8b1d4101d603a86648feb3a8475a4769889610da02ac0550ed10b2616482a88fdf0f6c47f47ed96fe15ba3f5cf171e4d1f8615382868faf1b44367829d0c220d9426183888a5b35446b3444995c216ac47f8407089218aa0eac52d054507160ea81c50f3905b643e816d1109135e57483dd07b6162c26b47c787b60a2441d867a8f8b2b8431985a10c551f0e257849a8f832ba44208a870a891efe29e8a2710f918d62d3862888ab18d422a47bd95d2162c3ba417182e205b433e47b3816e02e414047af850a1e8c15141f995be00f409280d8825305f40fc41278252049c57d47ad8d721f223d5c7c9171a1f3a3d4c1ed03d20bca3d3c53105451e962b387ce8f471adc35a82848f271ae4217479182fe0a023c5c6b10d5e0a123c3c53305451e0e01d852a82b704fc0ad83d28f032b7c05b87608eff04fc0bc83d28ef72ba42c28a870ee91de60c8819d0c551dde35784e48eeb2ba442086c28ee726444c982848ee320d4349476f93fa27fc144476d82fa2b8c359850a8117022c046c08d15bd14ae56f826b0a551da601d80b902f600ca3b3caf1095e07b424f447f88fe2bc23b1c1f103de0a023b0cadf04d601ec06b475f837e070c14346d58bbe18a21d6c3ad12ca2ba2179c2f305ea0a02366c08715d11b1e4cb8999050907ae0f586c5827e08120fdc1f703f627aa361cae912aa151235ec6ab0fba1f4235dc6b70bda1f22354cadf01be2c6c06c408395be048c04180da8d4f3bf478a438f9dde3b0c1c746a59d323ab2351ce6f1d111a867378e828d3f391c72e42df85be38c234ece1b1c61170e70d8e368a5314a42e145cb9af236322e4cd791b25171e2748d628b8335346b145bf9a9a35a21bbc3771a7d060e0c18d1a8b7b340c68d45bb830634522cbcd031a290e362cb838d0d9a3bc22cbc5c11dfd0e361c6838f0d8e3b121c6c36f0d8a3aba1b7c36f0d86) (q (ReplayFast.packedGroup 6 0x31d407946a58a3a176c56f45c59d3a39fc74345779c82295472141138ee620c434941078226041c08042e19c86390418e8ae681e72d4c45a8e590c8636241228d5d1a92123469c8c5d191603c43198d451aaa35ac5248cfd15c601b464f82d503060b846a18d51096636541aa8385125a359c6be8d9106820dc471289170b82172c2948e211c7611b42bb8069129a385c2e18e511cc61b6437082d90b8a1bdc10280f304b2098474984771eda3aa42478f5b15de3cbc2708e7f0d4a255473546a589a61c8c73b87471d163a8475a839512c21d2c190cae71c5a1a747268e611ce63a1c74e8eb109a225bc78386a7071e1a94350869f1c82390c18e832115f529561908ae6949f1a941c74a4d95c6235c3a6886713b5235e35587ff0fa11a9e7818f190eb63be436886a7053a3ca446b4a4988da12345248a4f00d208141358a4c94932d4c52488b50c35293e28e8a4d8bb62b7a525c8b512852926246846d16a62ea45258069041609bc5248069041609bc52385b9128a219c3d14a4b891a11b4102826b04de2b7c5a9863d0e9a1d3c522487190e2390a524c74f0c79235e36788d6948f1f343e58b96948b2674288c8690a21290e3fc87db0f9d29063e48b770fa10446088864d15bd28fe2d187b90f371e6c5c2879881bb037456f4a3d840a01a41054a3b9aba18246b38d7c92ff2b7c63a897e90430f2c410452f848614ba51cc32b095e129202bc057100a1c423c1cadf07462b7c05c8782946f2bac33a85348d031c6c3408716945f2bc426081e5093928b645788b3050928a645985a90c5118066b98d750c021eec57e4a25850a11942f587c89443179c50a44b39b0612cc6ae8d669437263c50cc76f13e5285645889750c3512262448ae08a4b2a5c2924a13878222c430d48f7914a23da507c85f10520a224cacadf12ba14f433e484384e61092017c02f00620352366c0af01620a022f4c9611e09022e3a8808b0bd21b3409f8ae28bd32bac45885e88d9b1eac3ff45e9811617a423788430ea212444ca8a7914ee1b340f5863c932b29a454d45e995d6263a045c5eb052217b41428867091e11bc04589950bd2283c4cb8aea941f1a4c4254a0d92aa1b344e54a0b8a1e2514434846493f7021c2a9484390860a442738adf0bb627ec3ae8a5d0be5281e04482069407162414449fb95d62b7c50189fb0ffe0a4435d841d153629a2501ca4f14e2257423c8a030fb625cc4b684ba9407176c31e4843908627ee575898e93b717b42f5828493b3021c04486c293af03ec59280fc9397257c4aa83629087123c0458291108617a42f685eb08de26544e549d38ea2274654d8a6893970a44142884b10ce1a4a4e3c34b08962a5c4fa49958bda0a442f582850bb62b7c242883306cd210e04584e708de124424789c710862b7c4ca89d1139526564218adf0522139c4e3841d08de12444ca89d315d60514513866093a704fc5714995932a0a444e98a5115d62b8c1488a790be618f41378205011218a42d449d393a61d742f949d3953629a24e8cadf052204fc5718aeb131a121404483610b0620e414249cb852210744ca8ae3139618f413787df040a02242f985a90c51272e148875d0be5210e4e889cb0522271c20e846f092226544218745153629a2421cae3133e021c0448ae910861b0a4e8c9cb09ce271c045846f091e0a4420e836712aa143c2328a6915350d9e574836716360d824e5c49108de123c0458a51139629dc57549cb95d2272c58d8361090a274453c8aea93a3267c5718aeb144e19840a281eb0c79272e574808706c5271e045829109ce11bc247811f138e293c4e589c7149e139c48849cb95d221a42f9894515be257c04383628a171e2c28549c7938e047c045829109ce11bc2478a5d13962744043891110d2270c1b149d192222ba24e5c5f315bd271e45889c6939320043ca49c7953629a24e2c0590989270e4af8944936f26dc57549c193ea2e1c4f749bb809a03fa045c08b15d225545758ae914ee22945748841137526fe3f1813f15c502363ef858d0c090226044808c937b0c2c187834b109e27aa4ddcae9121e13ca4dbc685170219524d9c751153229a24cac7ff132926be09e82430a3926b6026810289ff2ba44aa84fe935316bc21149a790961a4a4d2c9970ee1268e3ff87d10ea1268602c8ae0933f04fc1358204933b176c4ae89448ee3219c3b841eb84e60812045c08b09ce11bc24881eb133a17b42f58291050a267c575499d95c626724cfc8b110ce216c425499d8ea21eac3ff40cf819e03ac57d499b901226563a887aa930f1aac212482b92be25541af46c5850a0fd442584b190ce1a4a0f5caeb052222c454d84b10eba1d140f5826b0d8912c6458813f096229e4534898e8963081413585670fae2b7a13bc5db0bde20ac06f408b89ce12442588291130e2654045827689632b8c0458087131909de575829111622a6c4cd8adf04ee12c4534898e933722c42ed85f30c5216a24cac7d7010e2b7a2abcae7054a0c442ab8b150c36179c570498d95be14f4204498b8ffe1aea4c4c98f152e29a2016cae30ace00b2415c5db0bce20ac56f46bd8ffe1af2016c13f0059261e3ae8a5d010e1b1656f85db0be5018e172806301f517a62f6841c816b02d42f48ae0896329e425880870d891786442816d045e0a220edc5e10c69) (ReplayFast.packedGroup 6 0x35d46b58b451ab91d264aa88a5129d19f633e81950c09093e29a824f0cc11d1e72088951c851c263a3870887530ea4384437187521d221a0c34106e10c0e1818d308e970a84699470992c21d2a1cac9611e0d0e1e1ca8e991d650e161c2881d070e38a2382c3851c4913461c28e22872b13444b742739d6e0e52137c26f15c609cc3f88ade89ff2ba44aa883310ce178427f4413882626f2183cae713e627bc51a884f060d0ed609a83b48dab008441046ad825e216a2dcc9630b71179635685e48b3304d42cc45858162223a094c12915dd05e63a185850da9056e0bc815a87930f2457542d3801a0b4a0bdc05102f5076e45981da8cd322f44d246458cd22ba2180c08906010abe2428ad7055d0ab62428ad7055916f636985bc885316a4214464392b217444a442598e7e0962319ca970c89177654d862e8b8b2bc42ad849a8b73163424645778a72220a2b3c55b0551157e53b8af0891b210454388de88ef3ad41ca43b5876a2baa236c89f0b4e0fe21dac76f0cee1a121aec9fd109227ba190c211051109860b781630e3109662c28a2882470eec1cd411392b20ed205ac0b50bba2b7a083c8410f7d03ce57081011626040a036c7470e910106079848d1a722d4c45a84771eda3aa42478f5b08da317c0208ae319fe04fc5988067147a2bac77c806d128a2524083828b15de138426d8d891e5e385c433812306420204104891b04c6098412c88d1022618f2083caef16a622d4036894510ce03cc0208ae31df22d4c09f83c3116a123469c8cff00da25144a4897508da2cc40338a3d1b12136c021835d020e2bac23b8f6d091e3d6c70b832110d202044688209123618f4131826104b2044a1aecb53116a01b44a480f300822b8c09f83c3128a3be4575848d08da2cc451e806719fe11dc7b68d39091e3d6c6c4805f0502000470b832110d2020457782091236138426d826304c2096446881130c790c865a9806d091a11b4079804115c62cc451e806719fe051469c848f1eb611dc5748e1706b905ee058817b10f1044e3218d490db224b46ae86e105b21bac73488b51e5e252471682d518be01ac08b8e591d5225d464580f10c6616f46a28d551ad636046ca8355070a388c71c86f709a6044c4a4894510d2219c46885fd0a8e28a447388e9148a1a1c3cc411398ea0db40828d2f0b82350c2e58d510a52359c6be8d9106820dc470f88eb1c6a398c73b8e7f0e461d1c3a4811306410d767348aeb1082362445a89451e5e219c43489491c5a3be416a8c5f00d6045c49682930c86352436c8e591eda3aa456f8c7306a218cc2de8d451aaa1b8c16c86eb06ba3574468891b0c7a290c04487e90d8629fc4ba8c8b06da04146978d431aa235b425985bf1b2a35f41aa8d91070a0d0471183711c72387c47586f71c6a398c3828e770e561d1c3a483e71cfe3a2c7508eb5072a2584782875b12de13447588e9d1d0e39cc7308e4b1c822254721435d98be0d744ba8c8a86bb22d472c86431a9231cc1a886331a8a35546b58d811b2a0d541c28e230db21b8c16c86eb1c5a38e437b84d305aa16f456f8aeb10823cbc4348ef91eda0db40828d2f0b82350c2e58d510a52359c34e8d7d1b220d041b88e1f11d638d47318e4d1cee398439587470e92019434f8e411c8621c44378895112e1dbc2c786490ee62a0c53f84a10fb60f9a091c3c11c5a2b9c77c8a3d0086019c16a806b022e24b43218d391a921b6445a8e59010a0f0c73f8209123625d413082591aba2b8464586e100a603c416c81030c6616f437580b11a8a31cc6aa836d1ad634bc6c08d431b2a35441aa8d67070a35f47118d911c720d0437b83711c3e23ac71a8e630e121c8c3a38749020a17042e585290d3a39347308e7900ca1a7c170857715f504161b683770a06071c688406d891a11b4079804115c62cc4033813f12be16e44ae8adf01aa00ec1e1895515d101ae091860315d1019677c8e751d1a3a8475a85c480c32b840808b150209010e0308065041101065a988b50d561ffc3e480430d561234036846d0ace297c3f387e3148e2b7c418806b12be114c2af853f01620102021ca57128901064af8021003201044aa804315d20d7415c832f056712141594a639d3a29864b78eb109a1297e3e687cb172d01b607986ab148e159c59881a114b22d4c45a845312be01b44a24a598fc615f2523c081148e2b7a2b3cb53116a2b844ba861a80d701ac2b34a5790d2219c46845c5872a2584782875b12de13442e28eb0949b23443e44a1194223c82524c9550be128f60358071041101b643488671479019e033806d0411291e3f18a4690c71c7c4314a3d91a21ffc3d5491b8042006429780ad012617d2468c74f0e9a0a122b3c0710acd20c603685678412159c52343798042007c00c852f1041048e74983791d29045e010801f1942327c091811715be248c570475b95d63be47808f190eb61b4414e88d10986184448d86ce81e7123423680f314922b8c51e86ab0bdd1fd64008ae08d4b2a0c32845ef8ace15f63e68b970f95044e4b08e8b0fea0e52079c46d091a1a94246846d00d208140368a4915c615f414985eb0bce17b42f7856715c2293407983c10202040c404805b1626235c3a689db15c622d4355884b10d60f3438f828902262baa079c46d091a179c2f78a4900d208142b38a4d0bb6)))) (q (q (ReplayFast.packedGroup 6 0x2d3e29c887e9697210453b882696931c6c33a865c84fb09f41724a358d3e1a82267c54b146905e62d3817885af133c16b433d9c2e0cf2419c4b909521a5a34fc69d0d3d080641989a683fb08040fe84f2968f04cc1ed85a109a919164868644909b1dbc42649d793ae2b825a2c3cb01fd201e4038008967f1d4446b4b3d8d0e198a0ddc2fd051215340dd44f9909213e23a0c74115992cde2b583d0924f24344934b358e9e246a599c59d07f12c4e6888b1282d305a41f5491b8b52246a3e9c26f0fa52c4e2dd8b12965f0f6c2c48546964b05dc1424b158b1a2c92556c1e9140920be44e8aac905b20bc2db8211105a1e52589c503118e041246dce2d1c4238d446d497b92f60022241c58309052c3e420854493fb2bac41f89fc96072c8440d83dc8e63153414447298e521cc4144415d827e057257bcd7304be35d22ccc56b0b321534312cb730c4928264ba894e940b04fc1e9471382c605bc38947c395e20cac3e1481d85260a22023c035008d0b7e16f869e8e9728145048afc8bb3176429886048d4f08044f8469985920a02308c5ab154a02b2261c6110985190e44c89750c850e3e5878b02820b2c3c57b810486df2c543534065962a0192167cb1315ee2c3c3a5838f103a0b3c34c836f1d590b665898b1505b11d6e58a875a922f2c3c57b891687572c541d5438d96262c3c57b874b07191a7e589869e89df2bdc58784ee8e172c4c38544d39626134a0c1caf703050b7e57b8b0f05bd171e57b8b0f0b8d13ae57b8b0f09d516ee57b85ba92ef2bdc587897686ef2bdc587837686db2bdc1b640f195ee03c2281cb0f0a0513a65878af709d11b6658786d880172c3c0058d471ab50a7658a829c89872c542614b2d96263982595cb0f1a892ca65878d42964f2c4c7314b2592c61f02023c04700652c8e57884a31686126a590c68313fe2b6a19ecb0f16262bdc716833c91b32c5427188d8963f14046ae4b1d9afe35242e045ff8bfe21f258dca77010e2ba22a4c54903a917262e48340963315d44208654962f210457647198a9e1c6258acf6d15563dba589ce57116a3962588cd6d096527164e28ae684bf098c12f8286961f34e43a98d3a961b39044468e4295cb258c5724b0b900a2b82584c5e91e2d27f657589fd0ca91e460c087908b97172c2944507846a21244e0890312da141a583c5d912ba21a44a34b0583fe08cc4e04b0395ee186457181d3022e041211ac201046a2702580caf715c2322c45b836c95ff23f45d488fa95f321d4218497f95ce1144175864e86a32bdc1a8897e95ef317405a8c5e95eb134471c458195d2258c2c68580896322bc2584af3909227040a081370ede2baa491c98101fd1d063a0874305090d461a880f11246322a576cae912aa13ca2f2c8690bc92b96298888295bb260409385048cdb0224043866c95b727c45d089f295b3051429a4ad7832e151a56ac185030e0f92569c18102fe0f92568c6750b1d28be57883d5145d2b3e56f810b0d511e9e2ec87a6959b1f7c31e48bd8e8a18f21aac3411afa36421a0c74b06810b663a586db1ada0b646c086eb1b2a1c041aa84d309a21c8c71c806d1c9e1d5473188bd075514a63a5852895971d2c1aa46e98e961ba2564c74b05b10b7e3a582de867b1d2c19e45d18ba225744a74051817a014401946a995be00f43544ac78d6a181a289c8690a25274645889d0958b2b7c4b1853d0c092b0e71d88ea95832bc4458864a907736042598609107523160cd88c9118a178255fc54f14f92af655584c113d92aee55285a901592ad655b8bad156920de41b8b75105d1ce669187391a492406486818b12012ae6256829e956f232c4648648956b232c464853493d727ac5d689ec8d7b1cec35e4ab3921a062c47f4ab1901a1a343d04011865e2ba400b801107ca255445a8001154e2ab45754aaf9c82390c0718672955b29dc4c4476995de1da459c84f4954f282c3ac89da914f1c6438b805b0696193a34ac8a7050a21a44a546598d2a2da432c47c7826e05043e34aa18fb21f9457e43dd87ba2ba254ec00505112a5604080e08807112c2014a9387b6216c2d183f89523082c103826f01121812546c5a70c1d280e232898887bb280c1ee49f58ea2295a1bcc08106f1206e57489091035213642689f49517091c1208afa8127024c030431195ce0c4458a82a4951339042aa8e4288b32b9c22c80590c9d2a1634386628e97367c1378d9c85431d2c1508a811a310a861508d309503348c6928b3d1a2129f62eb87a694f72bac33c884114eb19245d685348c8315d453b836287b31904323828882bb07841ec815c94e72cfc1014a6f95c600fc13581b294db0d2c22589f293870e8c4e14a658b5618e252fc39b074a0e7c57d4a578ffe1ae43e44a4792aa257c4e580c506bd0b0e16182a8946b21a40ea49bd95e20f0c3e1476987aa1da24d2c1810b0925be36682d28d0b2bac3428b9d0cbd177e2ef85e30509258657380590776193a48dc5830c5102b647c8ba511f5019e143852f010a010e0338a3d008602b245ece77111f3c9c7458f171d4211dc2f4469395420022073c83301ce1a4a2a8cae30e3619d432c405b8aa2016c570486f810e081240dc83f1035216e1ed82891092240a418c0890ac9208641a87be8fe3082c3f3cb1f04191b8e458897512851b6e37186db1ae6) (q (ReplayFast.packedGroup 6 0xcac34687ff10821f0c5fc82e30ea607b40f48aa913d61e542db82c903220a043b7828b13e6128c3b94bff852a15525fecae70ffe25544208bef09461e8c5d0868d154a27ac4248717102a0c841448773106e073c5f887530f2e146c5f38ad317ba13ca5fdc76f0ee627ca5fcc7ff0a7220543c9887510f92e862c48ba097ef2bbc573834b08962fa25faca770b0d2fa64348be897e71a3440a87170e4a0a2208ccd5d1a92344467f8c7306a2165c08c8ade8a33328428c8c9e97e321d42d8496b95be25ac4ce48df8b12243446f4bef932208020aec17f02b925ae5778ae708962b7c1a5896a97cf0f6c47688ef17cd25ae433896a8d4f19ac1c7c6a7051104661c785c102312fb62aa887a97d7388470b8b76905b219c4348a03164620b25f4c4a30ee620b643384a30a261ffc3468aa50f4620b25f3c68313d52f962f685eb13b61dcc5f1c839134d2f863358662905b20544164bb1954a1ffc3468a9313d6205442587a28c0b0d2c2288b2115be25642ed8aa50ffe1a3453689eb10961e8c40a82dd105a2a4c19088d1176216240a7860497bf1dcc468882c97bb15d453b849a87130a2c2ad436586ca0e225edc7450fbe1f5a0b1c16307a127462c185448e4f29dc4e847258e4a1c9c57e4b7395be258c298808c96b31f0c5ac847a90bf2d6424d41198b96217c4968b731942327c2d98119000a2bda5ecc0f10b2d2f5e71c8bd59c9e2caa5e9ce7f0d412f4604a866488f70cac23d4bc9895e021c1044b6f89522602093cca1024e327a356c82f154e219c42586ac8cdb219c1004587931e26ca0fdc1fb15d509666888cff15c6166c5bb8b0d16c22dba0fdcaef0b0e1cec273898b17a211f43468955069607ec39d898b08fa17ac4ed877310ce08020fdc945154a09640fd82848b0f2bbc2c3845115cd161e5718bd304d62bbc5e8868d0ffe139c1a58aa513d6212c2c3834b0d1a2a944f58ae710961ffc42085ed0bd6276c46887730f462f2453687d1102a198c1ed882d028a26d433681e5162e12bc0f545879222186c46888e511e61f2423087a10f4607941248587041215d42578b1697a72f4457784e706962b7c4ce886715ce11444b54a3b9a9235442df8a3a92d72a943ff89590ba6176c3d1894512d629025e8caef08962b9a0ebcd2303ae34925bbc5c3165a38b434e4b6f96aa13ac2e545299a9213ac2e58b1f0a512bb64aa8aed166b2dbc33d45d38ba62cd25b9ccff15c6172c294882916972dcc6914b279a461ca4692496f9ce62dda33bc6770ccd13b61a384ec8dd3004c00a896e81cf219c09880e6870b1ba41c24ac995920e12375c6e90dd50dd656486ea853b0a741ba4365853a0d92385cb270e152d265938e7896572c9c73b430386062caa150c2a116552b2e6cb8aca965334bc5944a039162280a587cb0f15d1246e44f891a968b2d245714b4396962ba22ecc5d915bd20ce4198af0963321d458c47c782921f1a4d0cae7078225d44d0830a956b2ad45754abf8d6e2afa1dac13b0769284e1dd8a128dab007c36a46ad82561ab23f9c26f0fe52c5658a8ae88f4f21a43d349bb8e9a264c3458776828f05140a3427d95c2260413e8afa89471d3c2d487ff08c10c16570810b137507be57083bb01662bc40f881ef16860f94173828109462554154857509ae0c14160829516892f3e0f6807b040907562a581d4979b01ec2b4460d8aea18345754bcb8c4203ea3a5c74b1e4127262d589c890cb2a943458864979327fc33f8ada978f3a8473f8e8a92ef0b04154455d80fe15724b3c8010c7101de04780768d4b259c352452992ee14a25bbcea11d0e2dda5e2c7e90fb612ea5e1c8d108c11f563ff873b0fa92f0654f8806977f2a2c1034bbd8ffe1cec3e44bbb9afa17225dcc3db0ede162446f4b319cfe3a1a503c06704de2cc4503860486df0ea4530839506dd13ee1ed876f09f60a225dbc465105d2ed60a7870e97670514102459995c204dc2cc44ef85120014297434189de0d025d8c97312da1fa43ed84bb15d502360468ade80cf149c25780668c4b0554142456d95c215ac312856c97573c345758ef90a460eaa5d3cb2107b616e25d0c90d0cf52e7e28185be968f04ec5a34b9b8a9e1c3a0cec19d0ac913ee424883f09f50ac673982b104e523364f389e311992cb67268b2c97330f2c0794b958ffe29025c8c6091af92e2e6508119193d047664f811b823604720b7c6530ac9058e0b781630e212e2614a8aae970b385c16c4b8384fe03ea1b9c80106e52de61ca8f16871f31cc67f8b790a0600141c7416982d218123facb8301661fd25c1c0b50f9128ee51d85011af92e066ca8aca94033c7c5008f2096ff1ffc4688a4096fb34b45944b7998e62b7c67f8ae30a06041440f85b296ef11dc74e85e914c21d6a5b9c4cb1a49166e7258b2c8af3166c2bc4b718b2e140a5b6c1e903da0a025b5c03f10f9081e1038b3104112da62818d5296cf140c2e04b659d0e2d8e7258b2d1ce52d8672083191c85236e46d8b2c961f29dc5874b5f8a9a1c425aec815064127c63b789f096af2bdc0028a0e96ab348c69281d305261ca251dcd5314752c7600285b290ab17a47ad88549477357451d8d6716392d467438a6291b336441a0407780ee199242acf171e4e1b3c46c411d823a2bea3f5c26d15710c8642a832087571d542f487eb0755) (ReplayFast.packedGroup 6 0x3a747438beb1ce5091e0f2883304d62c8c1bc8ad307020e5c01d851b0066038421e879e84833a7c13942378f662b840f2826b0ac2081c12282370076012c019828700b600140c685050ada0a2432380de846f1ecc0f2828107ca01cc10f849e83632d34227844703ca09ac42080b3134a0eec26581b114ee276412384a9071e11d452f824104f6083414b818f0b0906c61dd8b4d134a02cc227844703ca09ac420883303622b4c5e682370b8a297c4ec838f048209ec23641b183ca210428d8875087a06c44ec857517ba127420f83e4836307944198981077609ac4aa884106f215d458b8775121e2ad40a2820d15160e7c0d882990bf60c7443d45858332146a123c1e5133e081c1f28241048e297a265c1e507c6156c1f28bcc88db08340c78296883f04fc556821b0a390de60f2899f07ca2c8a16cc05703ca2bbc100808d12aa0d2c0fd8ae315ce2d3416c8087095e267c16583c915c225d44a6886910ce2b8440285e712ea2d1c20f869b1642105423685a706f1107e5718087040e1a5c11142d985b22b844ba89550bce252220ac805050a1e8c34483fd15b615343b743c9895e07944d283c3179a17121bcc63907b50b6657182cb15ce38b402b808d1d5233fc16a8d4903ca09ac6888d1912aa21041bc8e7f040207ec1658f5b15ce38b402b808d1b1239a4754860319fe0b541508d491aaa140479785231e1a344468c89551082002c2ba841505b239fc734860319fe0b541508d491aaa14040f28ae304d6148c0058293121a2e845a3854718ea0224580856116522abc6a883c885b3107c04480810f8e2c9c5be8d511c2e3be421382d886f3276458b88270ac2243c4848379164e2abc5be8d511cfe3d6c02b8d891cd2180c67f82d5054235246aa850104023cbc2918f0d03f6002c1e4442797122a2220fccff05aa0a846a48d550a020794571826b001615841028207031e09146918ef9155e385c5be8d5105b1105673f8f5b15de2d34227844700ae02345718d891cd2180c67f82d5054235246aa850103ca09ac1008f2f0a463c346888d1903f6002c2c284150ab63be403d8561040e09145578e1705b235445be8b291a4634942cb84cb01e22d1c64544159cfe3d6c734860319fe0b541508d491aaa1404571826b1e5e148c4aa800b0a361a5c21e8ef91c2e1054571890d0a8e02241038222882b10545be8d5105b20b845448a8b052a08240408aae882b09ac6918d25033223d426543c99df22e12165c9550d5908de5a6857514ee2f742e284210b0907c60f8856884032bbc2258ae683fb146c43a88130bc1015e0468aef069607ec2cc85b903fa1a6c1f083e3083e1ecc02b832b11560f042518b211761015e20a8421083e1a6c1a58ae700ae219c100405787c60f843d9869b15c61ffc34689551082015c1f183e10f661a6c3ff868d0b0a156c1f284a3154a2c840f680730f4627ac5d885af102a0c84472881080af2b8430286a70792234457085e70d361ffc571826b0aea29fc5418a870c3e156c01d8033059606b402d80570cda1cb439988b90b4a08dc57e43c9962e209c1e441fd8b322b8c577808d0b722fd43ff868d12aa21041a581fb0d26060459c817f084e2b4c3c982e3102a1c5c55489eb109e0aa43d9828103da01cc4de8bdd0b5e209c0fe87c48d272bbc2cc81fb0ee10f261e48693007620b6147855a846f08dc307481195ae1e5a3e2c797039e0a223cfc05b15b91dc61a58be912aa2104573851b10ea21f40b68bef0ffe1a342518aa50f460b740a78bde8b732bbc2cc8955069616e45f489448d27234434943c995c609ac16581ad0d0a0f243948b5f0edd1a9e3ff86b70a9e0b72349c7ff0d1a1e8c142866d102a1a9a336c7a31021187e1478bcf0f460a140a286628b7317b42dc460592f21a4a2dcc7ff0d1a25545f48aa5129a2fbc4f588f317851666577844b15cd0e3e2568b6e839b2dd43cf416382fe2812046caef03f625ac0b181cd15be25542ed808d0a722c541958a8706962fdc1c7869b174d0e3e2578b230e8a26220e6c16315be25542ed808d0a7216e430f81a712d62c545438aef10820d2c0fd81cd15de112c57341cd8ede1a345fa81cd0f861ea45738bf512aa2fa45fc43578ee61dc414241cd8d360ed41c7416383f62bbc4b5860517ee0d2c5738447089e2d340e683e307c21a6c57381e515be176c5718b2102c60cac2578357177e2b8440289750b32300c3e2884c82c71a6c56f895510822e840b141cd83ca2b7c2ed89551082073419584af0f862f7454b8989131e237c3ae8af3164220b41448bef0f46133c50141cd95be176c4aa88411742301453b8989131e2c5c581866d17e22ff40e6466d8f26133c3368464980b2b7c5738ae317951a9e3b786890d4d300e54b8aab08f52efe310812286af0e841ab839d177d30063d184cf0509058e5908adf0bb61ffc34685d317622b6c4b689730ede2f1429c816297fb219c2324bcb92aa21043ff868d0ba62a944f5884b0f461c3c40a8bfd00b6055c55f8bf115c2146c1dd817f15a60b8c164822b04622f2a5fec77311a20a1456d8b03136a198a5fbc44b15cd18164b58adf15de25541a581fb15ce112c5a68bf517ee2ff45fc869b0896128c3024bfd97ee2bbc573844b12d62b7c1a581fb15c62ff434d844b094618120e6c8750caa14d40e685e097f3))) (q (ReplayFast.packedGroup 6 0x1efa18ec45115d61a1413e87e3090a258c29e835908a21df45708aeb0d0a121413e89630a7a18ec43d861f05c62aac3f180590b72176c44c842d086e24cc0be81850d66195c18e81c90ade19bc356888702e60ebc2904359894216b43de878b085a19bc0be865684fb187c575848504fa0bc43b8835917ba2bac5138955113213cc2a280e50cea2ad23ccc7970f322e5a3e0ca111e3d1dee04e864e84fb09f430f877d15c22b7c2288aeb0d0a16e402c842d086e24cc31d817d030a0c7444c861a875f22641ac8753145216a446788fe863b0f044d0864f01d602741598281057207b4221849b095a10fa13ec77d15c22b7c05a861f05c62aac44c845115d61a1402c848512aa18ec3bd83c1134224dc3c9864f104a21f4442809d0a7e0c7452a888d06460acc15b82d1059a12f425b827d124e09c4144829507960ebc143477b95be16e444c8aeb0bd625544a68511137501ce0f68072876322644dd8be4875f020406f435395be036c42e83cb17fe21ea07ac35301ea0ab41d782b9076116e63be8ae10c3e0b8c575805908a20bac1dd82370d0a029c1a9895f074a0e7c3c982ad056e0b4457080b3090a2aac3e0877b127226844428a5512c202742dc47c58bda17ac1ab477b91322b8405980ad0b5e03ec404877a8f83226457080b3128224ec4128903015a0f6c2d7829517311986575867513fe19823dfc2f10f7d1ef628887be8f3f2a9457589bb0b56200405683fb109e177c4b085ab0c722a9457588530f3d010e04080428f3f1dbc56884488f27213c327477d8bce25d4400889912aa1dee3d58513129d051e5758a270ef610fc1388983028e08123bdc26b03460812307c05b00b2183a3b8c1e903da188a399c26f0fc6035a396c55507b614ec43d435986b20d0c24d47138ea620043d546ad92aa14444a546998b7a18645be469390020c3230fc6ab0c3d0c4e3118145179d029e05380c10625024e570810901251a1651584368c3f187c2f685eb0c8a2baa323c0a701820c22322c7510d8e1c9a31dc0a701820c4230fc7510ffe1f222ffc6b30859175e2288933085a171e0c282808b730b3425b84bd04f916965138a7712aa26243ae87590a2221f45f78533176d16663e58b7b0fa1162e2ed87ca8b0b35f456545818f6a2a7412f456d92c617fa2b4c7a3177912c62688bd688db2bac4ff81cb0b1d118e56f85d716e5108631d80e0883f28f4143434b86962bba20acadf18ea2c021facba50b010f26727870a86f314a42e386090b950dae420887c86d3263c0e2420f9132083a1a4c93f0f91071654c868d08c6249440a819103890b66414829d925a2d2a14ccaaf05262a22139cef916563a2c39a806d12dd091e35b87a307ea1362108c5ab11fd00264b98aa3101e0022107c05715e21d4454d862f14ee2baa0e2c9f304220714144411995c2322c08c4201941e000c57b41fd853a0d2202bc05715d507ee0f28a38823b04746504179950e05e20f7c5c90c1106c640286b50f46177c54641798b161912072c8270bc213ca046ce9d04e5015e577805708a22b9a02bcae701ca07ec577808d03fa2d3402b83a3065608dc57085e708fa25544ba81790a22253a02bcaef01ca080457181fb011a015c0fe89550f82022423e877b0a222a1c3de884115da2d341a58bef17ca1e8c142828b099e135c3b78b210d061a6c4c781b102fe2b4c1078ae103de12642b48699157908de0598122841f20145cd41fd95ce2b8c0fd8aef011a015c100820f01c906c65438955108207f40d886710a21083e11b82cb169a083c1f183c915c211f414c420f895e2c8c19783310f2212bc0f28697150e21044ec826b08fa0a6457083c9027e083c5564237969a2a1c4aa834b0ef61f043be82370d362c8412384d6841f086c107429992aa05e44ba85111299091e23e851117de2f94600423792aa1f043bd884115da2a1c0d88b390f2611f42888bef129a2f9414288e503aa135c34188e713d506c628d88751569049e3828e3881cb080402b808d15de07ec57182d9024e0e8c1958087095e0da4573826b095e07940438205028a081c1d1895510820d2c223844f036229dc4c784390d0a2c8443a87eb151603941b5852f000600f45dc80d483632d340f284af010e267c1a587c307921a6c1f0842115c22c844ba85e7100a08da093cae715c62bbc04682d900ae25540fd81b115c225d42f3812714ee26244a7875d0eb21442093cae315de023416c81fb00ae08040d88ae1100a179c4ba8b4d10820d2c093869b07c20f8c2108b21048e1a6c5908ae1100a179c4ba89551082022403d867b0ab624341ed828b0c72169c47684b10829091e11b8575162e0f6c2a686390a0a169c476871309621e8a093cae315de023416c81fb00ae08040d88ae1100a179c4ba8b4d03ca2554420834b024e02244ec867b0aea2f7424e8ad3072e146c43a824703ca107a123c3e5007600cc02d85730a0a0af45f3412783f6015c0f2883315c62bbc046820105b206c457088050bce25d45a6844f088e2554420834b048e15d42568b17104e049c4848b271cfe33fc16a82a11a9235546888d19191203c42cb8b291aa235b4259800b0db6140c51d8acb070a3be47ad8e690c063cbc6c488d90e0a0a646888cff15c614a463a8bca8533388471d8ac30dee1c2c59587231d163a841b88bab04e6) (q (ReplayFast.packedGroup 6 0x1982113cadf12c62bac51388410a7a1f8c22883bb09ce27142ff83af044e05f4216411395be258c3f1853d09422bac51386a5108229144c685db132a1abc3378589022608ec36e8973134209340f3855515fa29fc0a543af95be176c33e4353953e18da0ffc04115be258c3f1853d0b9e12ac3218aeb144e210443d84a1113a22845d2889b06a62bc43c5814b09ce0cec11681ff136e1a6c1718aab08321f32020c04115d62bc453b889d05710286297831b1515010602084e71132017c570805915d6289c4aa884101d6114405080a7154a19d433083bd128a1dcc3c985130b5228a455a8afe864f05f43af81bc84fb2694140404180821a6c5758841144e198444c827d014301644aa8a271082114405383bd0f2627141d7855510f614ec27d4041913201040c38c8b04fa2bac1658f5b08a2210405085ff1b1201644aa8e17014e26ec55283bd128a186c32787930a2614444b98f2f085a1eac3e5828f0b5218a40be87f90fca175c57f8cfd068e0b1c46787471cd2120213ec04115c2061e44c805e80832bac5138955108203ac228889900821a6c13e80410d3622645758a2712aa210407584510cc20c9c1dd835901ce0ec40f284cb030e014429f836b10f624e44e288970aaa0f6c4808903180619ea1d8caeb144e255442080eb1376128c142432780821a6c44c8aeb144e114457089750f3d09f65788a77057e18b43ae846504fa19a41d88ae080832264575844308a217fc44c8aeb108216940208ae106b210b456a82e315560c9a221caf114ee0ae2193c89912aa2bac5138841014e26ec1938abb0e9e16a431489390f962bfc55a86c906d5010644c895515d6289c420804108a2179c4ba894f085a1c4c56a8bdd0f86126436184f315562ad422185798cde1442060c78b01811496575867513fe163a277c4ef05b513e602c85f489af22644ba86ac81c7166c5f58b6101c62bdc2e544b3913229fc4858b16877f12fc1df835a89030b54150800b01e21a646ab86db06ea3be43018e7f1d5235246a88d6d09662e0426886fd09a61c8c0368bab08ee3a847458e2d17ad115e4c88be288870a3c2d388230bad08ce1378232887f1c7c32e40f595d6210407a44198c2e184c47d43d1908229dc1b585e10a661b1c51b43b1909e2582083c963020d0ebe552892686b3213c4b0435787b613e414443539186230422b4339950e0ce21a1c8d113910cfe575876f0cbe27f4240433b95be1f8c59b433995d6289c53d432792aa289c075835681eb2b7c07a853d07a1010e2978043050d089e0e48bec8437086c113820a864b202442342bf95d6289c337899908710ae657887510bb90ad656f85cf0fc6258c56284ab1196185c30988fe84fb179c4ba827c855f0f041dd84788297052c575427d8a221d22139ca6116ca3a72119ca7303d505e6578889d0a49052e33a864903a21b720a3c76d085903d629e896315d629dc51389b7146e21ec119856a81d721a419f40e595f62a2c1348208808301045788a9b0ea222743178a7715d5028e001825e81432bac3428a870cf229d202fc9750bce186a02ec4d707b62cd2022c1870b8d010605183431cd222a40508aeb0efa322c07886d30542002c57080590c3e3d6c24284511cfe180c02082f105d61dc47548e17055e289c4aa82b5104a1efc4a68e2d06762b7c63a83c1067222dc323804500be01740c18d89020603ec192810b079609fc6ab8af7052a357436d83db01ca35ac1ba8aed0aea20ec6a489831702354413584d11ace33f471c8d7d122e1bdc46c85c109a623ac2e58beb1e5e09ca060c66f0cad0106051834311520284575877d15c201642428451055e289c15b82d101821f8c29e8b1512c621ec5d0863b01d6131432783230aaa0b3414a8675050e176c02087690d56195a075c9630bb60ef2060c77d15c2016405180c108a222a4273834301420abc15a833b06720a3c57580eb0efa2b844aa8aeb077a029a075c7931376029c488835681831df457080590182131422880c113422554051834301420abc15a833b15d622a41c58339129a0a3c28889ba81832b7c4aa80a30686028415782b908860ad419d82bf02960adc16888a90efa2b8402c8451018203ac4aa80a30686028415782b506762bac45483c10716253419c886710d20a3c14289ba81d7193c16683d501ea0ce400981ed008a017c02e8103021e03aa07ac3d5066a175a075c0c115be2bac5138485085a10dc0be80eb01ea10fc2568271028e05e41a9415b83d2056a051c0a309ce09f4178895515d622644a283b0864b1a6446a8b7c863b3cbc367427d8146139c44c895515d6289c3be8ae100b2121422889bb154a029c4a283bd0a2614443c989c50b5228a42bc88fd156a19d439640a7937617ac28883b081472bac242827d0d360f8c05182f10c46289c147889912aa21f429989a713760a12051c27d0d362bac2428a270cc20c74242827d07aa1df4570889912aa0f8c05186cd15d60164228832500b211441dd80a705660adc16882cd12fd0c9631d82b3056e0b4419382cd0c9e0a941e083b7129a0d6434d8aeb144e19841f1841901d60c9457589ba864b1444147828100960c9444b855507b62cca1acc431030e156c14789bb0a210c7656f87e312c614f443d84a10bb61ef433e81710cde0be4144427d95d6121413e831d12aa) (ReplayFast.packedGroup 6 0x6b400088b109ce1d6423289db122106b63d582bf13b501a60348a51000200e457187ff0f5617b42f585c913b5027e59e898b0ffe2892034c03915c622c427380690802139c01c8ae3013e0004458848f08de09f40d6440195be176c31387d70eba291213ec08706be257c55341ad916229a454b406980722b8c04f80011162123c23784e70dae0d7c4af806914d22a5a04fc4850a6a289c575403980722baa034ca5d154d00e6209806908de1244273827d0802105c273827d10d2219c2328ae717460bc403485db0bba0a3c45f84790782263c3168ae10072022c14080530c7a25b44b98bc5049a2a5c5738a6d0d1900e63168ae1131e139c13e8ba30bba22fc23c83c100d20a3c3c8840110d2219c2328ae7082612444b68973013e1f5c251826f0fc62f1404580670502013401a8038813f09f4434886708ca185c3ff8b5b00d21774147879104fa0bc404f84e710d2219c5018a6b14e22e8c45f847912e625b43168ae1131e176c20084650f9e1f243d587db178a06b457e4417882e2b7c2eb814510d2219c2328ae70bea0a3c36385110b91105e5108ae0862b18ec1b380c701560c42113c315151506b654b83c100d20a3c3c88ae7082612442518a310116019c140804d006a00e41858227112a27dc36f869080732b9c20b89c7035a213c01c83088c5b139c510461f8112260a30bc26f0fad17d6043899f02a5177613e886910ce11942d643078d1217244da83068803139c13e886910ce11945d18ae90aa6229453b884109e6100430d85f509ce2ba4034841304fa21a4573849108de154c044899f0bba288457045f595be160c36388e714d117760a9828f0c8910062f5864484fb139c2ee841309ce22c44ce8adf00d2123c237849104fa021c2f38ae1133e2b9c0a987510d1a100213ec49108de104c27388b1133a2b7c135808713062f242478945141a291c038827d14422b822eecae911ee17b42f586448baf09ac437451791621b12200c6e903e216bc3ff840084fb0f2c034808b050e1b3435441538c4609f2069c153064d034606880d30359104e575874505950fae038828680eb023c03a40ef8382142414488fd109101a6034800101de1ffc3a2863d152e1f243d182c8859729e406642c98b521a3451482638ed61e82077c0010bae276a066c8b11311027e43a843280d30b2c574800108de124427380690112021c0428adf0bb60b2404e809f05562bac4ae8ae701de2b8450988b1133a186c553897312da033402682870c7a050c1378a970416019c12f85b6819b193c22580cd0c7a263c54b8bc511e629b431482628593139c1658ae900d2021c56f8017000200542478b5b15d62b9c31188730592257406642638d121442077c5db12ea186c5838a5d158e1072066c98f1162021c56f85db011211e44b9896d154e262453880cd0a2e2f141f540cd952e2702034c2cb091e11bc24884e709b613845ad820700d2081c5748001013a027c1558aeb15ce185c57085f504c617741438a1300060134327830f0696111c22580a115321a343a88a3f143501a61af806906c2257c07780cd15d6005c000801515ce188c4bb898f152e22c4573820700be2a9c20946078f46181a30bc5e71429098e038824504c622c44e58aa7153616da309cadf04d600f422945f5930609bc1358adf0ea21f5a209cae10bba284c209825f0a5e16da209cae7009a104c18f80a115f6096c2db441388261a322eec5db016a2b7c135898303560a1a2ebc47d15d51726344866c8b8f09ac297804302861472165caeb09ce229416545b99aa235b441d406980e201a41b044e986a21b4c68c8b7d1aa613a45c883408b5b1e8c5ca42fb95c61aac17d45a58a7a289c36e44eb874608da21acaef089a0f5421a43d7887610c2094caef07ae04a20f7c4eb03dd16763a58f1e812b2b8404a8b8280a30a0417980508b172b8464588b70b7516262ce862886132b9c1848b4d061d0e9e1d388d28a7f00341e1807f0cc908464ba821083a7074c30c8ae28a172b8402c899b14260b92281caf1152e2b02255cc7515be2b8464588b70a510d061a886d31a322df42cb8503147635242758341163e1722250c7530f55120629d8964889307043f7433986722baa053c041014e22645244443944e0daa053caeb014d106608483cb06460b1418443dd80f6037a1d8c5110ba10ebe2c18ac486470c8c33943539132282219dcae107960a1c047806080ef0a045b686cd00ed02c605883e4856b0f04126c30b0152193a11dc7e30b15089e427864e816302c401941ff95be02fc4eb411392ea044a0bcc8a517e905c6269872282971d44417414795d619bc4c98534817f0f041dd80be81eb004c00b80f4822718e422440f587c6175a020c04115d6044c5758a271082010456f89630a7a21ec3f184a10b9e12ac0bc81ff00822b7c3f1896315d6289c420853d10f6173c0b8867d09561a9407a869b067e198453f833b06ae222c1a940f580822b7c32184e703fe173c3f18451029603d452d814682972b7c32184e70bfe173c38987e312c62bac51388410a7a21ec0b887c3029615d434b8aab056a1f320a5caeb1036052c1ee417995e229dc07a89970f16142c3e6814b14a6185c30988910675044e570817915d6289c4208adf12c614f443d87e308a2226408983bb044e27141d7869b0aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc401842c8cb72e3432d45919ce6109c2cd422d8ffe29320c8c79d03221e520e8c1d110f608b42c8466587462172221c5330885197e08f85110c0d194617886068a971c7c2a587148a9b153438f83cc84c3224c39782608c93168c48689048c872bbc311842c8c77079428e41ad8b562a940d6462b95c216ac4ba88010bce18aa31cc737103a074a31bc63f0006086a31ac8750a350bd65168038811f11842d18aa50d1a20dc40a82890ede21244fb404785ea011a03cc079011e19920bdc2f502f510d643a84348c670f8c1f2462d92aa0daa313caef05d61da2312cbd31d3d183627382eb09d5181e35887868c0b2bc442f849e8ba72b8c3c586568b93258c5418a230fd219422d3cad509e113ae19584ea8b3309bc3e6404980920a021e8c35107a1041648b810515c5064e0d781930f2d13a644e8aeb0d3629dc4d944c9850a153c3d7441982421662181c3031a460a8416a8cff19fa2cec692434f955213221a6c34f069901be0378ade8127024c573434188322b9a0f7c1ef06810dde09085c880bb0174574405186ee13a2022c04500a1039e1bb80e681c7038c57345898ea21c9a0d8c1b115c101a60348ae08a7f07b429f4039932200e2045c7dd011503d607a8aee8b031a4c570457b9016181223dc47b15e1159e5ac8af08a8b2e84574450794662f02263c4af0c1912ce58b8ae889072bc426384988733299c57841f1866207c2077c6b501dd01d60578074839b07343ce42ed89662ba202ac2ed00a90e5e3dc858083c7078c5e6430785de2692160c89f0ba5086e2b38e92803b007400c81d283f7008c00f81d281af00fc06b405780ae2bac434886715e2263c232850280af015c56f88670a26128c2d64057873201045718aef05e210dc1a5805715d22b7c49c8397127a0e4405a81e503f612bc3e18aab09822f6c403886910ce2b9c232863d04de1fa43ed848304362bac1608067000601344c78a031642141c1448487060e1442243c57b0b11086e05d826f0c421e444df821b1559120e31e8ae1100a181c31a85a7090d015e3128adf10ce0e640208ae3127a0bc421b8057090a0e5c49785130b5a2bac2c1848302f22b8405e8b6d0bc61512312cadf016a0004289891b0b5910de577842d167210da30bc7530aea294424d45939556164a2a2cbdd0a890f163f1846e84c328c434841b5931e18ca020caef036a24e41cb892f127a0e6417880b50d5615f43f18adf016602e405b87f50ea61d445cb85c515e22b9c2ba84af078a2bac5748545008220e4468815709be26140c6886b0f1209841444425954a21821bec2950c7d0b5e53f8a8315f908ee4e788f883730df457441b58c2e2bc40da842515dd06d630b823b0ea60e5c1cc849b10d2219c0da81b90f860b5c57444258d560f8c1f087b30c422b7c57087e308490f4658983d08c2f08ec0bb87590a2108ee35580b50c2e08ec56f4535952e240a1a6c485069a2ecc29a461781662c2c3d545f395ce05f41788451085906e60dc8b248bc72bc45b687c286fb12bc0f285dc86f70dec1be82b68bbb2ba4043835f06c6260c062804284170514338820a8b331a242e489b513e5072657181c90b3214cc2324571836e18922b3ce9500d61f8226fcae10a9e178c2b8429f82fa2b8a06ecae705d611444b0406395c20eec02c806280fb137c14f406f95d20e8c03e856701ba0d8c03789688acf2ba41d1807d06bd0b0e15582c28a6f0a242aa8b4e8a2f2ba4257832b06bd13663e68b930f9112465138ae315de1e44200448f95c61f8c355853688df2b8c355855085732bc445882b9175e24a220bc567050107c603e81f0810b0214103441396623a8a1fbc66f07ed100643a842e87a334445718cfd0c322dc21e7c62309e90d9e48a891d15f900e641a89a6806b1d4401c8ae30d56262c01a812d025e28943ff42c195ce25dc1558aeb15d220ba01ac2c100722b8c35e8b3f08de12440458145006a1b1c57542c195d2191457540ef8eb20f3a073c4e911b1027e574895515d629dc5138b1716860f4204cc089010e2632045c26f0dae081201ac08b15be021c0458adf006a00e4571846f09221af40f58b3e81270c44185804d00a60a1c1608280811722c401c8ae309ce176c313808b0eba17ca045c03915c61f8c3eb406984fe024a01ac03915c611bc248806915ce00d2034cb3f0dae026201ac03915c6177427380e7091e105c56f808708de145c1af895f00722b8c045875106ce104c2008069116217ac01a83c1129a219c288878b1509022e54d87510696112c355868d09b2027a01acadf010e123c2378491006a0c54045862303e226a43744035816a2a6c3a88adf010e22c401c8ae308de124459f86bd0ffe09bc51e8bc9050e00d400183050dd228fc2d780ee8a2f00e457184850a2d17763a887ff0f550d9e20b8adf01ce00e4571848f08de0d9c24285178ea21aac04f8b3d131604bc28b441780722b8c27388b10d56105a06fc67d10c500d61e5803915c6022c1438281006a037c1378b3e81331aac04c89a304de1f7410444178bb6189c11d875d0be5104e45884e700bd10062738ae11162017a0d6c97507f5039e3a881ad09ce04ac09781311162255428880e7129a23c45348a7715d506b601c8ae3035a1eac3ff427d814e2b9a0d6c9db00720afc571406980722b8c00080690ffe) (q (ReplayFast.packedGroup 6 0xa240b38165110226ac25a46a38cea073c32e443b845208bc44042c992be184a050c7ff1056263c57789911326276c57389e513ce278c4ef80a10f561cec46886b10bde1f6c56f82c915e2204c5e488b511f2085c11086a30782275c570805b00b20b72164cae9014e1a042a5881c8143263c578882515de139c4c8899313b627944f389e313be2b8c050818102fa05fc3d688d10d721c3c40a87171072055c57486a900122bfc40e895112ae1c92050cae310562bbc4c78af1104a138426d84e71322264c4ed880f0d360b2439d88d10e9e1adc2f7883b15de2bc4260849f014220dc4888ae881432bbc0ae828b15ce0a0431182c708660c4421d8911148a02845748bc915bd20ee570897509bd0b26571882b131e2bc457789911326276c2608ae7101e279c4f18bad0d361f243e787a10f4609bc14782c902ba0924311843310ea28a424f8089040e08342ba84af028a12cc55b8ae88e4b242c39248398786204a41bc331102520ae4c781e515e120964c8899313b6263c57884c115ce203c577869b05c6079445a848315d220945718a49086d20965748ae715de27944f189df014e1ffc3558681102a2072411c0a1063e14ba113cb810f7d028611380a08c2b1854431481d87b62bfa409c4c103ca157a408c59716cd203e577844b15cd199e3da8666901b35745b3450d8ffe1e52226c5e70a190c9e226832690170034403c7510f9103c60788b7d16522a045ec47e18cd23464594874719fe2f621fac3f515d11b662d38b690c3233fa1fac841150e0fd458a456f8db215ba20cc1310831060e33481828e17394459547059ca22d2237bce510e151b767278b488da71c1437b467f8e0a38ea268c4d10ded19c66bf8aca8bbf35fc46c4303860635522e0c3031aad0a861508d548b7f0a846ab400b8542002a082c1050b7d16f608285c08b4f04146a9435186a216f2264c3510da503c607885bc893f127c57843cf96a6169a1bbc3cf15dd07be2ef84c880a301440f7418582620dda09ec18502790f5e1eb8aee8cbf05fc3f0420b8ce2082a0dac1b515e10d161a28af0881729dc36e432d8242197a05dc0bb065907862058af082b3264c33f40bd83c20562023c0bd008d166605a859888af226c22b47c5945a017a01cc867115e00e22b7c6db0ade2b22334c0f10da519666ae86090e2915762d58aa5156112d625a8ae28a7f12fc545429f814e0a7a1fec6b5081d0fde4ae85db0d510cb6196855c86d31964571409595c20eec04a4321802614fa006c00d0bb62b7a165c3fd0d121c5c0b2832081df2944520400d95d62b9c577800d116203bc31182910f8903be57780350cd22bac573880711621f1407781e513762b8c1658451086d0b2e33c86b50ffe1da41b440ef95d622c43e28669105e2ba40668575059603bc57588b10f8a19a41fb40ef95c6175c0a280ee900f19a4575882f15d203342ba85e715c20b2c4588ae715de003424a83e10bea2b8c1fb87c593b6212c3e246698eb2276c425866915d5116e344845a8ff72acc33d473f8e7e2b9a003c7fb000d200e04384af0ff307a44cf414b8d161e5204acae100b20252006c00d15d2052c57547f5827604cc549400d8bce2b840f8800d00260f0c05a80730b5e108a070c5d704d6050c14383cb01c11fbe03783a3005513f6440887f090a20aa1e9cae10bbe259a0a6c89b09f904f609e814d07c60f4a3f3c97512991a8e2d5897511f1189673586a30c4900c656f853d0cf900a6014803101fd1a7645d8af08cb70a1428887a3176a18b22afc4af081600d41ea84a484f32cb4716869c84eb021c4c14267803a1ce45ab425d95c225d4186400784f209d4133825d0e3a2a8400344b58cb619721d0c32d066a157c574426d890a220a03ec4b504da0e8403e47e187c628123edc5db14b11f2e5758a270a49174e571812b023e289c29985d28f8f2aac54b84828f7f1bdc70b84d08f3f201454f879e87af111c1eb479f946625ea3c9c1430c751e2618b82268f0f021c08580e1807a03823bfcaeb131d1df657383bb08b11db64348abe8213042454a40a995ce037417583bb00b202a426247479a2218643a3456f8b722e0206fc0df0add127e44c88b515d212bc205c49f16b6102a0e8c1330a72074443d81670e210f461e885c087bf1f6c3f48afc86fb0df410d436786ce3a4a0adc3df02b51bde37b8e2d1c711dae34383428e7f0164228864e85932a9439f82c88c872bbc22886428b2f0d442cb474b8ee21da23a3cd1916f909561dd8ae684a3095411c825115f9140e1a58672868b263c28141a1828a06841a24745811227ea397c2eb15dd1cb653a8aea8e4f2ba444c84f28e2b35ac6c0471397162d5a186cae1101a0c3237ec8d103211b7e3d1877316b9082e0a287e7041518e639c86388dbb15d458d835e85ef120c5744235909208d458282f68d93013c0e181bc88b32b9c16384588caf195c571411395c220042d581128d8b25d421241c184462f22092c8010b56070206ac12501a91ace4de8ae882b305643bf42ab855625da33fc67f17c10d6e227835a878b0f1457142f5850a144417a45a58cea16921adc4bf06b51abe55283428d5b2bc43ac85028d53251c5d489448d4b1dbc4f7436786ce3a5234cc6af0d6210744ce46938ea2272232bc53d0cad1a46402846b0e2d19e61a584368ce7) (ReplayFast.packedGroup 6 0x5fc3348d490542357438a800b0dc22bbc6c48b81070a12bc4af880908963cbc45b8803010e2b8c67e878b0fb603c43e685ef18ea354404584530b7a359c0a280971df200fc2ef85cb08660a8c3698e2110ea19fc32e8165017e186437788631c5a236c6888b0d05be0f2436e872300da01920bfc95d15bd053e57884af0d520a2c577844b05020f0c16382a912ba121456f8a0d010e053c135817e829f2b8c3c58533144e17bc4408a3d1306053a0a8cae9015a1dcc4c889930122276c44c8910829f0c8c18840cb80e2202405687731322264c048898f15de276c0518c8b014200b479786230d762bc40de8e6b15d2385c1788d5d1b1219a40058ea91eb61d4c39d87851a9235d415086e10e2a0dd45c084d1095e134c73f83f715be31d445b8803010e2b8c67e86510f1614cc51380f10b4e04142de87cd06aa172c0f58e1f16ee170c0a28ef90cfe39cc385865d1d0e3a3420981650e7a11dc1b885e90eb6298474e80bf8e3618fa038c0ad0ee626444c98091131e2bbc4ed80a3014200b405f86230ffe262c39d80cb05e21aa417482f115e2257456f880315c619444ae8adf12aa257c2d78af100b605544eb87c909b21f341e083b70ea609bc30d8a4b095e021c5e488e3093e291c1af8363096e0acc038837a819706f457440bf9aba02b43b9828b1322264c048898f13b636240518c8b0cd2002c0508ea9005a16bc7978f5b13ce277c34d87ff13161adc3a9873b0f0a1f346a48d7504de0a84370871517020e140c9898f15e22bbc056877301221a6c4c8899301421ffc4c5873b13b61adc3e687530516112c02c80cb02fa056c21982810a220b1c05f8ae90786053c2af819902a1064e68887e10e1e1c5c40a8d511c5a1efc02d81571ace0d5473f81270b461aa40c98ae91cd605fc2698ae319fa18643ed82fd10c612ac56f8c750c7e2c3446d88b7067a1c8c5ea8e730d423a2c2098625035d06f644c8a48835f293c23b836e832725640ff417f95de2bc4257895f07ee053c56f813f0286021c0a98bc90786184c4e582c307d505461f981bc829f2bc425785d707ee2b7a065c98b0ea6276c5788ae3014e2ba4257808b028a2b8c35b8a27065a14cc377865c817f02fc32740ad805a16a2051c02d0b550286570802d0b550246577809105d62b9a048c02d0b522bbc4c78af109ce1a6c048844b15cd024621b8aef131e2bc4273869b01421dcc0488ae10516028c57780a115c6029c57340a395d21df42f140a195ce1dcc0488ae101422bbc4c78af109ce1a6c33989e713be0eec3ff870f05c6016c1f8864e81432b8c577898f15e2139c34d86850ce627944f389e313be22d419583cf07162ba42a580a115d21a6c577898f15e2139c339802d13ce277c474892b0a8e062c3ff82fd0e1e0a2427d805b111a0c2a050c81710b62d140a78594812316ac016c80f15de263c57889e513ce278c4c989df13221a6c05080cb15c600b421b84e713b61e643ff879511a21d3c048817d0f461c5c38787cd03ba053c0ab8aff0d52002412981af0472095c5f98afd045208bc1258880812326444c78af115de032c571869b101e00b421b80a113c6279c3ff879511a20a2c3a78753119a1e644c989db09ce27944ef843310ea144c04880a302b61aa41fb895f12aa2b7c574826b010e0f0c2578bc90c26291c12f40a395c215ec5708af109ce2b9c57f86c50d520fdc164862b030e25d412988b5093e254c4ad8adf03be2ba40a883f108d22bf404382a5112a13f2048c9db0f46075438b870f039e053c57f843b08b900b65738aef131e2bc43b887ff01422bbc056842b0326047c20d89e713c61e644c8899313b62b9c17582f101962b8c34d88cd0146058c04887a303aa1f342f7802d072e1fc457489550d51028e05088cd131e2bc44f389e30f3226444c989db15de2b9c17782eb05e2032c57189e50c4605fc1e184af00fe2bfc10386a90f6a272c52380a30a1105fe5778ae71322264c4ed82eb05e22ba44aa86a8815b279c05089e30f322bbc57382e905de032c57189e513be26444c7869b015a05f40bf8791051e1e8c3ff88150e2e073c40e86b2815b279c05089e30f322bbc57380cb15c6203c4c78af113ca264c4ef89910d3618d40c9811f0ffe02b40b1815b07e6196c17b40ad823e276c57382e905de0bac1788623137a2bfc57484d7035e18b44208955015a196c57085e10a6222141e082c9052a2b7c1a0826b16d61b341ee419393ce278c4c888d10ffe1e52065c0a115de27944f389e313be13e457480cb0ea61432065c1931322264c4ed86bd0142203c57789e513ce278c4ef898f0ffe1e6457f825315e212bc573879511a20a2c35880cb00b60b2416e40cb81960b141f88767093e136c27087cd0bde23e43f287d90dae08241e083e704b6099412f830b05360c6c57d40cb95e2193c1e088f9093e12f425b8af1095e2b9c32782a50782032c47c88b50c0a136c3e685ef0dae082412d8afb062e0c7c12f44f995ce029c3ff86ab102a1a0440e42c989f2183a0c9c9911326276c05089e513ce278c0c98aef15ce289c35e898f15e21dc417889e70142278c3cc89911326276c3ff879511a21ac4299862d15d212bc04c82070f6a1ee40ea85e505120e5c570883d044a16c416441938ffe289c17887990f2a234435886510a662bfc0c9843b0d46))) (q (ReplayFast.packedGroup 6 0x166c2de8149076d183e4588a9b0421053e6a48cfd02ca3544571810506da0d544968d49029e0d540b3c82902cd074e00d81d28bc71d441b945d59c5a177c42c80e28b4313246a482a10b721c542f1818284b7352464580f11aa2359c5708c7304b60d542ef800515ee2e2c2de430b9a922e7c065425b81e235446398adf1ace0d542ef84670c1d00a6031802901a507163a887ff03890466150855e82231ffc1fb80710a26096a028ce2d00a2357467f8ae319162b845738d4918e6046410a81111ce907766458ae11aba193c7168af5053a0772014cae1009a00a418541dd842a077214ecd4918e608bc6a88d5d1ace0a72244c5a1091111ae3db846a85b31d4c0f289c8853b177c16c829c842b387c10a43af95be17541d742159c5a38d410a45b3960a21ea1dbc427027616ca088cd1102210b9e5ea83b70046006c57b8354853b344432842159a9231cc56f859b01c605241e885b3022e085211cc8dd0471044634f8023003605245aa8af7067a328464f81170222109a028cd4919162b8c6ae8d1118e633fc2cb866515c208bc6a88d6715be2eec028882905ce0a722c8cb2f05110506786859080a3352467f8ae31a2231cc2cb8141045e35446b38bbb125a0142332cb67118e050216ccd4918e608bc6a88d5d1ace344416c8ade8c9f3524639822f1aa2359c26482a10b722b7c2c286710c9e0f4232fc02302922d5232dc3c917aa0eaa065c585019619c232ccc8b15c2053c21d8ca1193e045c0888b4a8ca32b8c67e86191021160e2c181da87d71b1c1f542d985b216ec1aa864f85ce1c4a234c6ab0fb5096e35a8a40828331cc56f864f16cd01466a48c73045e35446b38adf00a204ec0a0882908d101466a4822f1aa2359c68885971696096c02844698b6611a2028c0510e262eea327c81f0b7a096c0a085b28c732d9c46385bc853b35246888bbb053a01422e1cf030b8518a677c83aa8bd32e2c173837c88770b642f4843b118e0412312c5a70a45183e2d985bc8bd30dbc16c45e397162bda16ccd5d1ace0d5416c814e845f132411745cd95c2322c45b81048477273411d41ad915e06b21b2ce9300d60d922c8cb090a4616421c3c6a1070d16463aa85cc84c7098c57541cf95c202cc0e745698aee3a1c036857b0ad1060e07888d5030515a63aa847710a90d960ef8e1f0aee38d403687550a960d9427d86cf1e4e2c2423b87fd0ad23a54743891f0b210eae39187fd00da0eaa2e6c54b1e4e0d9436784fa8b2b3c042ca43879d3a0e1a1cac3950ead170e1ca8f188b4f17a43ab45958bd23c622bdce8d1d4515de74587348ad33a2c751400b80161b822afc00b0db515467ac86d089c73d6427144c39eb2130a2a5cf5b0da114ae7ad84e289f73d6c26144f9811218a212cc25915cd1066096841887bb1a6c1ee419383262bba209c41315dd0c6e18d8ae884af095c57444f78f12208a24fc8b1093d04f60f4813c820b12f4082407d887a01f226cc1e90cbd0cb62f6832c897b05942d3418383062df225bc4d30e55098e23e803913b61cec3ff8aa50d1a15a431e8a290b52098a25ac5e710021eaa0e9c1d306f9120657085e70b0111a62de8bba82730f8c09c440f8f46103a0ffc1ff0b95059e39b873902cd077670f81dd0e090b9e6508653193d094e3e0825315f90126173804888cf35d43da8d728047008c010824a83a704cc09a8a88829305040a48a888037006400d824a82cf2a740e9416182ce058443d43ab88ee3d6c1d5445d91321f9a21dcb9f06dd10ae2158b9d087509e613c8e72817f346405f443b82ce15da215c167169d106e0f8815281a7034c143409595c2188404a828088270bac1884127824e0eda0efce1f03bd0fc65b48b9e842b0a5412541df8cfe077a07ec21f042a03f2050c98f01410fae44e8a6887bb0f544f88aea879f1c7c2e643b791c21c2a1bdc61916d20dea1cbca310e2d0dee30c8d8906ae1af21b7c50106a90d5e6a4814e86a32b8c513855110c61204144434181fe26a4081431f8a9a0d5a18dc08712f90c5e32c8d490b710c465778451086d08c657782eb01e9024602d8090845708ac11880fa85f72bc45b6856685ef3624571861919fa12ac35e4185825a04843b9818485bf2b8c43182890a7612d2164c94505e21da457342c395c61f7417d4139801e1d8c09c42a99c42170a152c7ff10150a8e54c846685371004396426595c225d42f3880114c9096e2de8b67022e2d2a12bc963161d064e273819284a73c7c50b8f2084972abc573423983ba1bda117c1650e8e33fa042c245010908a668887e083ff18e45b341df8e1607767168e34839f2b841dd8304837b179c37141af95d222b44e8419995c6289c32b419395de0bcc278418b95be0e8c295417f8316065c3cc416586a22df45948a810b2d05460438664829f2e7c1aa85df0197140440640bf96fa235407840ad8b9628d2051cb6711aa16f2050ca77113a26ca016cae70059024602c870e80cb1f8c27b402d815a1dcc01680650f1e1aec3c64065815a1dcc4c98091131e2bc4050802d0b5e019405180ad0ee626444c9809113b6226448840a395d21ffc35d87530dd22b7c038c51107ed01960a880ad132614440658071101202b43b98991132602444c78af113b6028c64580a11d5200b47ad869b0b461aa435d87530e761e146ba8e7f029e) (q (ReplayFast.packedGroup 6 0x188423d80c100fa0cac2578adf15ce0bac1dd85db12ba048c1ce8067017612e425f85c50f22014c1eb80ff006614fc08d85411062081a033c01d00521f0c77c869b08f62aac7978aeb046a39fc6c480519c2e322c5708d5d0c9e2bac7168af5094631cc2648d4902320a8411785b90dd613445738d1115be0a740ee8215047215dc0288e870af60dc40a0808d04823a4c74a806b0c0617a448f82a71cd616ec31c80ac80af128c3d1868d0ffe2b7c0478b5d11a2168c0bf8531033a1e5a014c0c1003a015c5778ae1001a2b7c4ae88b115ce02a406e82af0be2104c02c823108a20294310806704fe00a2033caeb007205da02bc01d15c22b9c1dd832b15be1cbc4ae8aeb152e263c11a800d15de030403e84af116200e402b83e307c22efc310839d02ee02ec2ad87910516011c029803307ae119450183410a821f5c1378067049a0d2c22780df08322a2c1428207090e02240b7828880af2bac01c88b115be00745708ae707760cac397895d152e263c11a800d15de030403e84370cf2113c06f8447019a2b9c397867914722bac01c88b115c20eec1958adf12ba2a5c4c78235001a12bc434805708ca280c1cd8419073a14442518487151612e4144820715f614e404484f904f615942d78653020103364a7897312da041c05d80ef1162253c4b68973007214e421580cd0eb21d743d740cd819a1f5c5358bc5022e0f7a077c289052603bc3ae84650f460a2c29887a70cfa016c1378bc50a4e27cc4e0868f109e13641878417064609b2077c03911622a5c4c7800d019a1f5c2438419178a1e8c14289f301de1bfc3d34163931e041c151883503ee269a08bca1d04c1041e25187a30389007600e8adf0bb62574060810715d22264164410795de00740608adf12ba176c08383d5095e120c302832f06622b9c3c8837702c60fca083c8b10591007608b880103e62bbc56f85db12ba0304575803912ea16ac552801d02fa041c0608aeb15be12bc105410795d2210422e889905820bc4434851315ce15143b9869508a21a2c4328af906ba11b42b583af051100761008aa5022e25d463984c91a92046470b8d8906ea041c57585231e1a0a84688822f15ce00c46a885b919fe38b45c0859709a22bd41ab801d03f6211440f821b05320f241b2889910ad0ebe0b08630841700e440085db0d1a1db4468855d0492081c0448a29050a1dcc3d1866d0fa6082a1b2cf2f1d5239ac5ea8e7f0c51080655281170b5625d44008aef15be176c4ae80c115d60d940be82011082117444c82c105e221a4289851115ce1dcc432868b08a20d7457c846d0ad618c40b088568403041c77c8f2f1cd608021b2caa5022e16ac4ba8aeb007220040f98adf0bb62574346876d11a2157412483651082160c26b88990f461dcc33681590fa608d410584550a8a1cc431843659b12041c7978ea91cd63be41b2422590822b7c4ae8224875736245758d4918e6344411780311aa233fc2cb8658822f041c0f98f2f15be3be408b8e6b0582044208bcd890a0208041aa8e7f19162b8463984c91a92046470b8d8906ea2bac2918f0d1d520a8456f803119fe2b9c7168165020a16e46508c9f022e17a45c0864d09a22bd4213865a840339fc63984c91a92046470b8d8906ea2bac2918f0d1d520a840188cff15ce38b40b285b904010d9673f8c730992352408c8e1706ea2bac2918f0d054208bc57385b91c5a08065c08af50402134411c430b80721aba112c7e313760ebc3de4065814e33fa018c7ff15be176c4ae80650d56144c410803083e72b7c251811080631ffc56f85db12ba14f451380650fc600c40f9851311a20894152c4cf0511080670b81df06ca0eaa028cadf12ba385c5758e7300a239ac4dd88410f7907ce38d85a4820f2bac56f81f3131e25742ed850f07ee22c443484791416280c4b9896d14d62c84083863c83e72bac56f8a9712ba176c4588a0b131e29a4535847912da25cc31e823507be2f1450e826114620a2420c848700e105de25187a30549041e51883de815b109c10080ac81bf0d2c59040c195de2bac06f84e715c6289c56f853d12ba176c0f987e300621024247846f051220f406081770c79030657187e312ba289c29e80c10f79037e23380df0616159c574810715d5037e575810701bd059e496816681bf2ba4233830b08f62aac3e1869b15d62b8c3558adf0fc6176c4ae8ae3144e2b7c29e80df107a16ca185cadf15c61f8c577846715d625742ed898d0062041c574830b095e0f543028483116a2aac4ae8ae30fc6289c29e83c5091e111422082890cde0894245851102ea23f2185caeb15c62b7c3f185a108ce2ba45778f2f1cd639fc1858adf15d6257457187e30bb600c457187e3144e14f41e286ab091e0a244b2876f09161b9437889ed07ba1f1a185caeb0a463c3456f895d15c61f8c2ed80311d52385c63984c91a9204641508cfd02ca16e43758d51144e344430c83c5091e165c1858a890c7e38b42688af507922f5477c83aa820f2b7c57187e30af2041a2d0c1070af32b8c5138adf0a7a0ebc2bc844488cf1d4456f8ae30fc6176c31e43b799162b8463984c91a920a8456f85b90e2a16840c184671639073614288d10d0e0732071ce2d1c2e096c70f8e351916352463980e3076e045c2de43b79a9231cc0b28d511ace385c5738adf0baa) (ReplayFast.packedGroup 6 0xa12052c54f061902865aa837881331c743908614812b060c117409186ae071c0a7401d95d600743a98adf012200e425185ac81271d2c577409195d600740f282b8810b1a1c272407d95de0c44052873e80af2bc402b864a803b2bac00e82b880d71bec0d8406795e22a5c4c78a77113a0e6202bcbaf0c5d00ce0fd881f053100a626481650b7e12f45888b8103be2f5432f80e6803b00a402b801c805300a400e846315be00cc0148aeb108200745438adf0fbe258c2c68aef09ce0fd42ed816900ce007456f80290bb6118c44d874080cf12341ed83b50d361f0a019c5db159a1d043a1803280c7139c313405797b62b7a014c029003a2b7c2ed8adf12ba1aa443488670e8100a65758adf0bb600743ef88bd15d22bbc0148adf003a139c19583e908fa176c3ef895d159a1d0c288803905ea1e8c2988a7d099e17643e6867d0dfe1dbc3b287070dce2b6c33b869b051212644248abc80a3129c25c81e080532bac00e8adf0fbe176c23e84a30faa1adc17a401d95ce007457784e715be00a41608110806704c44518a4480632344207402995d212bc7358c730992352408c8e17003a2bbc6c4837515be139c2ed8ea909c2136c01a8f2f0542030457583f71c5a0bc4289886910ce290c018801d15de139c56f83f710d2144c1788e2d15d212bc7358c730992352408c8e171b120dd42ed8ea909c2136c5ad80351e5e0a840608aeb02fa114477c843300522b7c00e8aef09ce0fdc17880c108a2219c434851315d212bc2ed80330f8a017c1b981b7116a127c4098aab068500ce570805900a2204c0af808504fe22d419382b50c3500a6786852300522b1c3e2402995c2322c02b8cff02ca16e473f8b8100a2134457a85010066134c5ea8569005239cc036859b0eaa38d42a58e1f03fa0d5427d81050d9e17a444740319a2208bc01887ff045a044431e8d510b7233fc3d286b5051e16a44598a2909f21fa45c085970f8a186c2fb82071306081448c84d10cb22b8464583c119423be409f84d31c3e077c71a84a30a02021427b82591cfe024c739856908963c3202bc09903460694102405195be04442514047941e22243004045966215ea019c4af1c82390c011801b10e213dc4368a06805339fc2bb401d80520074060862715cd00a6573804715de00cc060817d003a0bac2288af908261a6c56f802915d6011455282c11002210401c85b105ea0144468846d10c9011622882eb06b225d43084033808e00cc0148adf12c62bac42085cf15de007444c876d0a8a011434d805715be2bac17583bb0f3e00e43b688990b92201434686c505822a944688211109e0bd43d18159114e0b2c11e851e80af00e444c82c1154a234408982f50f460562022c029003a030457782eb0cf210dc0238033154a2b7c575884112c622642a2876d100a0b043b9804480672bac257802915be0304019820a80a71ed44284047808e03045748029095e2bac56f820a808f011c014405192ea18ac4ae85ab0b9e15ac089883d112224f4442404795be2bac019c68d0eda0c2a014caef003a00a41758ae680530074060803300522b9c570827f15de05f42098059046211441f080950c42011c03180a901a500a60148e6918e613246a481191c2e00cc6c483751aba0edc5c084d109a62bbc77c8ae915d63cbc3018ae7014e33fc73f825b0e46077c3fe8371014205040468e8701c639ca022c68d12c621045368b5d14321ae431a81d0806700cc0148f2f018201142808e7f00a21a6c77c8ae91cd22b7c4b18aeb10820bb444c854515be2bac2e480390c06385c63984c91a920464150822f0b721bac6c48b8109a2134c3918c8b154a1ffc34682c1044a0eac71687a31c3e077c71a8b5d0ffa28cc51883710a32050412c82b080a300a45748e691c2e31cc2648d4902320a8411785b90dd6030400e8aef008a36245c084d109a62bac4208adf12c62b9c0198e7f1aa2344479784370cf220cc227844700a20cdc19a83330a8a124401c85b1154a1ffc34682c10dbd014657486030e462b7c4b18aeb108239a46458ae10182385c6a48c7309362f7477c84ad023a16ec32c8e1f03be1ff41b888990282151440d808d164e3a1c7398b770a52089467f4045806639fc022869b1df22bac55282351e5e36240284045818200745778ae1005200cc34687ff15d22bac2518aa515ce0eec56f8963108210dc33c844f13d6213c42587a301220b7440a830f008a0cdc19a83330a8a12445fd853102ae0daa022c7ff018219e42518aeb154a1a344f5884b0f460b745738adf15d2258c42085db0936126402b84a9069e1dcc266815715ca110c15d8319055a083a019caeb00522b7c574889d04ae02244b1884114ee13cc0d78b430b922b84577801d0182241c019804507c60f8431084930072280c5e88388808b2a5c575898f0cf21ffc346824716b900ce54b898f0846058c3a8868d11da28cc33c85b713de12ec23987b1040d00a65738aef018200cc0be8ae1003a00a43e183e307c2188423d807d065612bc5758adf05d6176c228895d02460f5c218839d008a14fc34d8aef05d62b841dd8aab138a2bbc175845106b200e40be8af90ffe1a3411a84a3138227ac3d180530f4621a45bf405393fe1c3429b87a70df9011656f820700fe01142a0819f152100ce570801d15de00a43e183e307c2)))) (q (q (ReplayFast.packedGroup 6 0x5140c7804e804302cc1358ae900420e8c3c3405585d62b9a027caf10b8a156c2ba829a805f10f43f5402195d20e8c0dc401f817200ec135808708421e0a00bcaeb003e0074131826b002e22d444c88b3126a24fc4578ae9010e0e8c010801f002e226400e8ae915e21834573402195c218ac2408801004217e406a878315d22bc4273801d0ece2aac017875305b215c41b9402f95e22ba4257808709ce09ac2e28983016e01ba010c57d0f9e05544684017804200bc01c8ae7003a005c00f8af115c218ac4ba804f100217442fc85130f9d013e240805b154a139c131826b05d60154228804f10d217cc4168210809f253c4af895515d2021c401832b095e145c523804f07221dec3d9404f83f2020c1438295034900be00e817b0166007c57884e704d605f4017839307020f9419983350c660cac09f84910be62ba4120810915ce02a43af80a7036500be00f801d007202cc00b8aa515e2139c0be802f10822b9c06e80a905d611441dd8059014e213c57c84c5009e050c4aa801d108209ac0be8295037e06cc0d4824110f624e43248554809f0f2c07a804f058216c4108828511a20b94079868b0649013e57382eb15e2139c1dd80a9003a21040bd804f02f602cc57884e704d605f40e1803d035607dc0d9807b0aea07d42e2404f850e01dc03e8ae6805f00745788ae90c1a2b9a010c021003a179c570817b0bb6250405a801f15e2139c0be815b086a00bc57884e70ace0bec3d48128805f2ba4120819309e20e0c3b040218bd617b43b98aa5003a179c570817b0bb6250449880b5003e2bc4273826b02fa0bd4148868b07ca008401789eb13de0d2c57c804f154a2504498893b108219240b6876e809f2ba40ee80870746121406b887c805f091c1ac402185d62b9a00fcaeb003a007c570817b1162098c15c874509ce00bc059869b092a11cc27486330ab6274c574807907460314070401f802e1d4454d88b1003a098c13589750d26179c3478aeb05721d1427384d906e611340db8021003e2ba41d1832b06be013c24a83e113061ecc01585fd08520ec2027caeb0572139c017c41315cd007e274801e804312bc2398ae9003f17cc3a4401795d6005c0f287530689005e00e801715ce114457081cf016602a402c827f00d2034a00bcae7003e005c575401f95d600745738055017a22c454b845105d6098c135817d131e1d142b08209040a267c0a2801f016e008427383e500e62be410c821308721b2457483a30bb9008605b828f12ea019c356839915d20ec41d087ee803f00741318ae700aa02f43a2899f04d6263c4588a9712ea11441758281003e0bac273855b086d007e03386ad04022ba41d883a3065217741af804f005e027401b40178aea007c2ba85e712ea114400e805505d605f427384af15d222644208021002e2be44aa819b07ca10c421b869b0996156c58c80b700e61dbc2d78161057a150a010c45105d605f40a28af90e59007e0b98af08033006400f8021008502f6131826b15e2139c10f85c50ab602f210fcaf100f60cd405b80730412087c0f0424b87b61fec144419b8aea12bc3ba819b0965091e2288ae6818b1904062840a836b031418d4173916206d20afcd4902bd05ae0b0871102e605aa0d1c8b10b56068a120c03f0c5900ae1b1802b147a25a211ec1df17aa048c5dd423995c216ac1e988d1089108c642784ec826304c43b5422f920e25c41fc415f96c6057c0d7422595d6289c292421595d61dbc29284ef0b1d084655283ff0685083e57085ab09be0d0a0b5c16b10f5082e3b7886305121a0c33341158e3e05841e640ed95d2109c125890d104e19ec2ba861e81970fc4065409b813603b408a8afa84032bc445f875d0c95015e57887511536229402b416784de09ac0b3413d84c62bbc00e820b027a0804006413d827a00d42578ae304d6050c2eb817d179e1254321420b85722baa100c7510ffe1eaa0b4c0f11a2218640b4416791ae2b8a065cd490b0a059c06541ff8d321f6a005c00b0abe18246a482a083f7029c68840d5807a03520fbc10b007a09ac0d580d9074e244a0d4c03f15c609ac0d48a6e83e72bbc01a876883bb2ba41d1831a817b02f41f240a190b202820e8c28306b5071e716812682930dc40a441c589c2113c1df41a9967206a2083c101020e0712046c08d1cfe3a1a0a4c755011a071a050cd5d16c609e401181490141071e58480e701de071627d81fc83632a940d241af9c2e046a0d2cae10bce044a0d1c81908bd067e3558805063d01460288af0833b02242fd80d683072b8c50f87210cb905fe44c8b4682ef12ec130416f95c614ec38f87ed02c905a65ec813882cb2b8c29d843e813f2ba445282bf0a22027a0b1c2c702a5057e0118149024607fa0abcb630246172a0a7c35504ce04e20a0cb0901dd02fe05f85c082730fc41b7880d0bbd048e011801b15ed04663fe80450c06046208ec9730a0d02960528ae082370aa413c41199cd62d8a083cf23020d02164688084822f352404a814e817f08a433480be82230b3c781838c820f3ca42da41059e4e138a080cf270a5503be793831c81cf3cbc2a540e39e5e154206fc4d30aed035e06b8ade812b025421d4091812a0242066c44b01bd028e05183d0818315b400e4017802e04e204ac0950db102ee1a58436815b16445744085810a) (q (ReplayFast.packedGroup 6 0x1dbc4ea816a8023026c510801d15ce098c04e8ae910260cc40088ae1095e07942fa8ae30d561ffc405409d813a2b8c05485eb0bda191457540a98d5602863a887ff0f91027644e8ae703e62924006409b803a007c0318ae30d561ffc403409995c225d4244408992ea068a017c02f15c1015e2f680568107007c571407d95c61f8c32b407995c20494089406995c220cc49140638bce2b9c57080690c1a2ba4575894108ae018c2f688d080df2ba4484859e80d3018c578875080cf21640af4063803e2b8c2f685eb00c617b42f5868905ea2baa031caeb0ee61ddc17a405794ee0faa02ac90901320e5c1a3404f8d1a010c38b88a7146208c2021c71f0e362a4a017c10b135900865748e690c060e1a00fc01f00422b842d540298a5e09ac3c98042804300740148af100ce00a400e801f009e15d4575806300ae16a42d18b75005e00841838ae680431e8c35b8af106660cac00e826309ce008402a83e50c662db426c87f9093a10dc20085030d1e022427f83ef026a2fea033cae90c1a2b9a017c02915e2015c00f85ab002e1ffc00e826309ce0e0401783330716018c0278575016616bc02a806709ce016c2b182dd0c6602ea033c069020603ec1f2863316da043c09f849d15ce14741eb809a80af00740148af10166007c2d7807300ae0f841f1815315cd015e00e802915e2007c2d780b300e62bac027857509ce2f7459185930c2e015c0148af1003a07a4000815315cd015e02b85a90f45015e3ff80670ffe1a1c3e487ff03221e7409681210fa2013c5758a83003a210413180b3004224c44a085db00ad019e4ed87c880c7013c5758a83003a21042ba802915e2098c27380b30042007c2d786b903022b4c03987910ab6000459185930c2e1ffc52b898b14821f4449889410bd6276c343879d0322015e3b981d90cda02144dc866b0fe62dac3fb818b051a0c042f08546809f2bac5738039009e008400e802915e22104273801f0c1a189c25986c311de23b40ba87a30ffe262c34687c905ea1dcc4a08b3d02b227bc4d888c4809f25543a68513003a00a45788021003e115c57389db0c1a253c47484b28053013c0148aeb00ad013e027802915d6124c23a8497066a0ccc195801d04c609ac273801f00aa29dc42085530e8a12440ba8205133e2b641f2828b0d8d013e00e84e700520154027823715cd00a600e8ae900521834573402985722baa010c8b1003a008405988b500aa2bc4273889915d20954455402180422b84402893f0d760ff451640218e9a28b400e801f031222c43a98ae1100a24f449f8935116a04ac14586b70a9e07bc3e68505007e17e40108af109ce0e8c25787810b89008644c8ae8803f007c15c8aea803f007c0338a570e9e01e400f806714ae1ae43ff87cd00523be45758ad30042007405988b71cfe1d3c3a682631a9236242738055002e385c037806315cd01be2898f0d04aa148c17a811d11560e6c7168ae91cd20bb44af88410c062264221894f19fe25b40418c7500de0d4c645407995c209742a78031035901be6ae8d11060608a42dc856f0a5a2e042688af505ce05c43fe814900fa3a1a033c93b0bda24fc552806711a20fea033c5e715c200a400f8ad30ffe0084230402995d6007c35c87ff0ea22a6c2f189f506921aec57085eb0d8e29a453b806f15d1007e575801d003e00a43068ae6805300a400f80670ffe0074131826b15d222644208ae7060e1a342308aa50f420794010824907ca04fc31d820d0aea2762014cae70e9e1d4c00f80671cfe005c3ff8d11003a098c6a483031b1218345748e690c0601e449d892b12ea25b449c8973191638b411485b90ade2e043df817108ae23443d187cd09ce189c2918f0d00aa3be46c4801d04c6352400b8d110606322c11485b91702183457488410c0639a418383bb116e385c22182ed15ea33fc5ec808318ea025401488590ffa0524743807d035e2d8c26581d1106612ac170842f03ae156203cc09d0bce01e204ec079003a007c3068ae9108222641dd874f002e1ffc27380550d1a06b408e8425045e23443d1884f0d4e153c453834b047628c44ee863103ce2be416b865481070f7c060823f15c901f66888bd9012a028203ccd89003a098c6a480171a220c0c64582290b722e042b7801f0c1a2ba442088990c0639a418383bb0e9e019c73f87ff09ce01543138ef91e1a1a342918aa507f638b43df88f9080e1fd446887a302e2213c59388a710c61ca467f8bd90272049c3fe81491d0e06bc2558bf10a3603443198236803f2b844ba84df003e23440d6401f803a015457089750bce160402d806909be099431580670ffe098c27381ad08c22a942ae801f0ef22ba43b78899152613540e58185050a0a3c0ed855b08022ada033c7ff0ea22a6c0338aeb00de2ba40bc406795c218ac13285e712ea183c57381a700ce1602037c01d0166139c02a832b04aa22aa034c181017221e200fc1e504d6139c1d187c3095e007c10f855a80cf139c3e486f30df22bac3138a1a809f00741d1895f11322bac5a18a770c16242457384e909ce0154006882f131e00e43ae8465086e1e8c06682a48043007413180211132078c05981e504d6139c02a8ae7060e183411b83bb099617141d2839f03a20b8c4198575098e2bac2598089119210dc2238a5f071e14fc13d820d052e) (ReplayFast.packedGroup 6 0x3ac57540e195ce112c1ea82eb09ce10da05dc0d315ce1ffc0668ae10b5625d426f8aa501820f1c11c80ba81a72a945748ae7019a2b844ba868d035a083a00bcae701a62b9c053801715c5034e57480cd15c216ac4ba85730e062a9410781ac80bb0b0c02e4005803a007c57180e104fa00141758ae6800b00740708955023a007c57186ab113200145758a2710822b9c069837f07220eec570880502fe02bc08a8351170e0a2413787e50fb22d140ce805502a2151a069c01d01c22bac420801f15c6255408b8899000a139c573824d00b6049409d813302fe2b84069852101d5049657186ab10c60f343ff411795ce0d2c00f8ae3003a038405382eb00c61aac44c8005154a1a343ff870f0e2e016c4318043124e0f0449c892b109e15f418786bf0d820c6443f41138bce030426b40eb92aa210451389bb01d60bd2087c4af04e9042e09b8ae302ca0d4413789208213080c5a0820c80e70f9403982808033079400c41078c062f1a082c1df096d040e14288d102950406011801b0b8d03f630184b681f7056454440f79a220bda07ac1e51132127c0e08ae8816f3c345758ef90a4602da079c01f1d51037e7358e7f01bd03a614c863704e5039e1e089750609038e3ff81cc80eb2ba440183c300ea0a02070cae9010e12bc19583a3001903766c48354815b256424780ac815f05fc0dd407f95ce0ba422c407583da01d4057807f095e003407040b78eaa0372050c595014101ce00e80b700e503760a0809a8027004c19584af09ce07a402b40ab81de026a049c0ab0126041204dc0ab0136038a06dc24b15d10216355808481af300c1f640d589960072060c1210261024604880c081a713ac00e409d813a0072068c28303890336306801c8197077400e400383ca000c41940c79a92032a062c5b90ade089a060cd110b76045a055c0ab03f902f619b869c81772a941fd40b99df2027a055c4c3000613ea054c003043d01a600180688143000c083409f80060522028c00300a1026e00180e68127000c080408f80060782044c0030f8501e60018a2e80ef000c591405780061712029c00308fd0106001849c806b000c34b402f835a08b2015cb47033d000e0018aee8053137455c40159cfe180c5a840119306107a001c01100061d4454d88b100f1000e00e800315d205e4575400384c6000c4018ae3005100360da836280072b9c0068ae3005605f401a8003002a0f843214003805e2b9c0068ae3060e0f0c015826304d618340438011027a12bc3a8805908a22a6c366815316da01dc01e82070b5e2bac3cd8003051e22c417881bd133a06ac19d8a470d5225342f683c10c8a024a001c77f0b120c54143800300a6010411a402f95ce00345718307078600ac3068087027a12bc3a8805908a22a6c017808f01ee02240a98077051e0a1c575824d148e024c17880570d51023e573800d15c600ac0be8035007a00541f08642811300ac0be8ae7006a00541f08642807b0c1c366815316da0b4a017c80900560034571826b02fa2b9c0438011006a1d4454d8003007a022413b8a130f9200bc40485af0dea1032017c02f0d9a02bc1f08642801b2b9c0158087027a12bc3a8805908a2029c25a808f05de0ba431183c30d9a00341788ae70c1a07fc19087511162021c43b80e902ce036a006c0930796142c006408f95ce023c509800c8127191c1b080c701560c22047c02b006a2b9c09e845100b209341e58751096a023c1f085ff012602d405040938a160032047c02b15ce1d4425a86cd027a114402c824d0796142c006407995c2179c03c402b95d600aa020c1f315cd00ae573801102f22ba43ff87510082098c00e816700522b8c00f803501262f2401584a300721e8a020c0110ea21ffc35d802915c6007c54d898f001a16dc405863d0d6a076420e89b314e229ac30d80410d1a254c04789f907cd023e20889f28083143c25187a28057263c4588a9b0ea200342db8587023a023c3dd87b114e228c44f483e70a6a09444a440298ea21ffc00687aa802300a400f8ae3003a2bac458801112be0e8c2bf8b0f15d2232401c8a27105e03ac23240118052007c571809b002212bc04f401195d600ac53b882f0052007c57186ab0eb2026c458800d00222b8c17a84b3099e289c2998b4507b500460088aeb131e2a5c0158ae70052007c57180a715e61aac458826303ca0074043860d15c225d44c38805108608cc2a68bc9028a214c105402b8052007c57186ab15ce00a400e8ae90c1a2b844ba801f15c600341318087095e0cac1b181dd013622c454b8aeb005600a400e8ae9065607742428ae70c1a2b8404384af06c6026c458801f15c62bac4c7800d0082269c22d8987100a07bc36580a8805700ac13787cd0a2a00e428882f50a92289c30381c90a12187447f402b95d2021c25781e515c6260c102802b028a1f8c0cc40a984c62ba419581dd03ca1f242cc8a510699026e0148ae7003e2b8c00e8aeb001a047c097875d176e1eac574860d100a2b82014cae7003a02a43558a2100522ba44aa8aeb14ee1adc35a841d001a29245718b8f0d72263c01a84e910822d0c505867908020c4432a809b14d100a65718ae1060e098c13581e5001a00d42578bc91006149c0f8841b0786156c31182ab1426129401483cb009a03f2054c00d0141027619a81e28137))) (q (q (ReplayFast.packedGroup 6 0x322c07885b90dd636245c084d1004a39ac0ef80df1d521c240138ae308d203dc0018ea904c6352467e82d50542157c70b8c8b01e216e43758d89170213440128e6b03be037c38480b704fe2bbc01081e500262b8c35584c1093e2b9c02c800304c6079400e8aeb007226ec28889db128617bc1e0802b1791009e05b8ae700062bbc13180211cfe385c0128e6b02363a1c0f284c1093e352467e82d50542157c64580f10b721bac00e8d89170213440ef80df15c61aac01780b50c3617bc1e080271792013410b802a805f000c5778e7f1d0e007457181e50982127c0098aeb004e039c30d85ed005100ae11089d6805326ec17a4027803a021c0f28aeb15c6289c3558a01004e3a4c74a821b06fa247c121810a804f000c754870914c60e5404d80ef1df21652012c01315d62b8c075402195c62ba457580eb00272b8c3558012803f000c7168ae71c2e2bac1318d491d52148c2518aa501d6044c67f8c8b001e0b540788af50542157c2dc8bd50dd60114380847701fa1c2400a8395013603bc77c8594802f24441164013823e04bc2f5822c801f098c6a48cff05aa0a845778c8b001616e46c48b80801708a403280f0800f3524296814f00cd000e0018aee800b3524051809110b2055c0d7400395ce001c0a2800b04c6079400e80050746000c2738089010e0cac25783e307c21ecc0668ae10d362bac06b8813003e018c35c800f004a015c42180a8801f2b845718733144e01f41b4823508de036443183d90131001e002800b03ca033457084af003e2b8c0458986800b2ba4001829f000a007c00186b9003a018c007400584c6002c003857500f23c346c48d49003e33f416a82a115c6000c574829f0e8e16e45c0856f0c0639a40f2801d1cfe00145708c8b039e02741dd81690a5e1b4c31d8171012e005c57580270a46008400f8cfd1916362457182631a9205a400e8ae10166002c03c8ae9113239a40f2800501fe0f2c14a801315c2007400580b30455004e020869b0d1a2a941ae8013035d00860e38e870ffa02e200bc4e707ca015a009c0ad01ed003e4ba880511322b8c3468aa5005e010c38c40078006007c35c8ae912aa047444c8ae315d6210451382ed096601bc413872d120e0d4433a87e50fb22a840bb83da8007003c57480550006007c5714003803e2b9c001800f15d21aac1f083e30d36002c112802100061a6c0078ae9044a0bac355800b03ca0f8c00e83e10f660014145804b0a5e001c2ba8aeb15d221045138955028e0f1c00b40078016001400183e3003a0f843d982eb009614bc34d800f15d2089419c86ab0026079457583d5011e0b6c5558841144e255411a872d0b1e093c0b28215150627e444c8ae907b6036c2a38197032a001c1f3402181aa01cc57085af100a15341ed8020802f13cc489882702160f6a009c00b000a000c1f1801d07c21ecc319833505e62b9c025852f001e2ba45758841051611c405e81e50d36004c13185c705b62b8c3e58a2705f2059416f8955154a249c290884b0109004e355801f15c5000e57382eb09ce10b42288d890026322c0148003003e098c5718cfd1a9205a2001c00304c63522001caeb0026148c17584e7085a114473f800f1cd22ba430184f51a22322c05f82291b1215bc2dc8b81002e2b8c35586d302e222642008e17108225540ef87fd000605bc02e402983ca002a001c01d00160014273800315c20eec05982eb085a113c22384f51e1a10bc0078ae90c0639a473f802905fe3904716885916c63a1c77c809e805303fc03483cb021a0e3c07c89af1306297c06180b0802f385c00b401385d6139c2168401001e004c014801f15c5005e268801680530d2c2288ae90d56201417e854d07b62bac4ba811d113205fc0578857107e2aac54780410aea1c9c19f895712a22784348401383ca002a007c00b09ce0cac0078aab00a5003e273800b0656003c1f084af00ed003e014800f002500a657380cd006e2b84175800b0656139c00e87b3003e22ac57183b907660794044869b00522264112802a8053002c195826309ce07940448051003a021c257801f15c6018c57382eb019a2b844ba83a3019612140148aeb0d3621d433089bb036202945164029805203942238430805300741388028806f2b9c175832b003a139c0668ae112ea002c57583a3000a11440f284af010e204c0298051009e022428b8363097e007c031869b07c20acc01c82b705a20b34218804904de09c413480cf006e016c402806b046a06341a8404989ce098c00581e501120f8c00e83e10f66013c2578ae706560e8c0dc80a90091005e0ef81050ffa005a02ac01f04fa2b8a027cae7014e020a005caa50016007c571401781e611dc1d480b680170384069801700162bac34686ab079e013c0a6884b13222434352404f8d1a1aac1e785ab0ffe0d0c2a7886b07b60082005c01f003a018c005402191321352005ccfd01c21aac3ff87cd01a6180c05d8e691cfe362400b8d11191602fc114831717023574334800b070a2f641bd86d302e2098c6a4811d15ce0bac00e8ae10776226445b86ab0c321a3478687ff0fca1f8c3ec8c750956013c02a87ab12da071c2ce87fd035e023474383a90eaa04543c28d75067a00845bc80ef01250456355868d0ffe1e6447e884f1092229c235886281c3034c25180e115c6) (ReplayFast.packedGroup 5 0x4c03d89d90c460a040b185750aae000401a89db11a2136c27b82db0309004e0018263000e2bbc0ae84c115ce061c57080d103ca17ac2f685db016a112c1ea8899003a09ac57581ab0ac20a1c16280130032085c110821d00c21a342018039005a0bd4064840511a2198c2ab838f062500661318aeb0212051401c802d05ea234459e4005801239a46ae8005003e2bac3ff85eb0bda004c01c868d154a0bd4468819101f5005644c801d15d6098c040824500321b542ba80148037098c0f28aeb1082255444c801d04d6008c00d810101da14bc2ba80810daa005648784b2800b000c13185db18ea00740c38ae1116e322c5778ae7002a39a47168e171b12001200acae1116e322c1b6858b03f633fa009c5eb0bda2bac35a82f4801339a400182631a92061c645866905422bbc573800b0b72007457088b71c5a255444c8603000e385c35488671b122e040628af50ffe144c00b87ab0f4633fc77c828f058231d420a85cd012a0b9c08284a31c5a385c4aa8d8918ea098c6a4801d15c222dc6458415012a216457383bd1cd20c1c0ae8281001201fc08d8b631a2200cc255400980063aa40368aeb008a002423b85950a461894055400980063aa400a400780062b8c35580090026001c4aa86a910ce005a003c00304c6352467e82d50542157c70b8ae30042009c64580f10b721bac30c86ab15d6289c00e80130bde2ba425787ff0942021c102814500fa105406384d11aba2b8445b8c750b7a39ac29680090c3638b457a823d01be043c573896d12e63aa473f8d89004a1eac2be800710b2144c3ec87e5008a270c48c84770752114c01f81a1168a0d9c300829901d2172c1ca869f0d42293c2e180ef0125004e57180130bda00a45754009803a000c131889915d2021c2578e6b175222d46a48cfd05aa0a842af8e1715c600840138c8b01e216e43758ae1116e1ffc6ae8aeb144e1aac30c8ea9005617b443481d5065a14cc58385ef09422b9c71686a9168a13f463a8415021e08144ad8953053218dc06381450e022bd42e9865d0306362477c8e7f02e22f543ec86ef0dda009403687fd1a22002442c8477008e094c07485a702220282015cae315d628b44dd40278ffe000c57785e700be17943e284a1093e2aac06040218006098c57186ab003a2bbc013800304c62b8c355801d15de008402f884301e900860128e2d0041009e570805f108603d2012cd8919fa322c0788ae30c32098c6a4813908d21052010ce1710b2009473580031d52098c73f8d4919fa0b541508c8b01e216e46c48b8103be009c23b8020804f04640e987fc8043000c70b82631a9233f416a82a10abe)) (q (ReplayFast.packedGroup 4 0x44578867138601d2007c7a30459003657089750bce017c05288af116600c2005c26315d2200c04384af04d6114c309803b078601d41b1800d0002004412f87531316038a004c01d0006098c40184af04d62bbc0f280f51792017c110822315c2023c197803d15cd0016002800700062bbc00e818715c22b9c183826310060f0c257826b001607940048bc880172a9434687ff15d6000c01c8005000e2bbc00e818715c22b9c183826310060f0c04384af113209ac25187a3002e02d42ed85ed13b62b3c3b988d101c6040c33187d10b5e05140f5803d02121dc41f082ab04bd0026111808e800b000c1318d49030e322c33482a115de2b9c00585b915c238b40038e171d5239a400284770012006c6c48b8115ea2f54083400980063aa4002847715d639a45778ae7030e322c00584a301d6003c0838e2d1c2e2bd45ea81c70246098c6a48d5d0a5a0372002c0051cd2000c1318d49030e322c33482a10abe385c5778ae7001616e43758ae11c5a001c004801b1b121c045c084b101f90026734800304c635240c38c8b0cd20a842af8e1715de2b9c00585b90dd62bac30184a301d6003c2688e7f02e100160018ea90e1202dc0018aef003a061c57380090bda112c1ea826315c2001c1838aeb10822264135800503ca0344260815d002a) (ReplayFast.packedGroup 3 0x15d60ae4001800d000e0014574801d04c6200c1358aef00162f240f6800f000a2ba41318007003a021c135800b021205145e4875315d60614000800704c600740028ae904d6002c5e487531316002414284a2801f054c573400b800e00145748009094600145748007003a000c131880315de2b9c006830707860024135800b016a176c2f68acf001e2bac01c400f81c60a14468825f0d0e003c1f082e90555003e131880315de0c1c1e184af007a2db42d7808f15561432005c00700062bbc00e8ae7001a0c1c0028ae904c6003c001800d000e00145748009003a048443480710d520eb4005400f801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400048008806000088080000000000000000010004010000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400048008806000088080000000000000000010004010000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400048008806000088080000000000000000010004010000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 76, 86, 100, 175, 183, 187, 205, 206, 215, 219, 231, 234, 250] 0x400048008806000088080000000000000000010004010000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
