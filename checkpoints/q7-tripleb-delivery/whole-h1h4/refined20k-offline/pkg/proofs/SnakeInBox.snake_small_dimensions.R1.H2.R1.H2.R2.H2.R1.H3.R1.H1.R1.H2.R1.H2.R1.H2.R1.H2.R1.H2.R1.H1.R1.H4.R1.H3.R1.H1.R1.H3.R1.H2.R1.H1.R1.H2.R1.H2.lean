import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x120810)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc037e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x103145) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc59893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4d81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd7da8248)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762b4558a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b454831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd0d9a244)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe95cb252)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12689c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11e80c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf8dea25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x121892)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc6250)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846e8d1)) (.fork (leaf 0x108175) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdbdb024a)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbdd742e6)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd45a1246)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c53867)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xed5d3254)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3945a8a5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16629c51883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a25449815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11f80e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1288a0)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x20238440861)) (.fork (leaf 0x10f1b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd9dac248)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbbd702de)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023f478881)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12c828)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xd259d338)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1962ac45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xeb5cf252)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639471863)) (.fork (leaf 0x1021e43a869) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c48821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdfdb824c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c868))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4778e9)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xced96242)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63cc6d8d3)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc8250)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x202384688a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x134838))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdcdb224a)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x4f01e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12d8aa)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x20230440841)) (.fork (leaf 0x1e62d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd5da4346)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xeedd63aa)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f43683d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1622bc568ab)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc758723e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x19222424809)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc9d8c240)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239462865)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x142854))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd8daa248)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb9d6c236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe618c29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c244)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a453889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xea5cd252)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc4b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x73066)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12e82c)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xea1cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1de33c5786f)) (.fork (leaf 0x10d197) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcdd94242)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdc5b124a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141852))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd55a3246)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x103153) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d22e454889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xee5d5254)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239471865)) (.fork (leaf 0x104a07) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c578a7)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc658523e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfcdf23e2)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5250)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x101147) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc52895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12589a)) (leaf 0x3943a86d0cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023f460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x123816)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12a8a4)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc4581300)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc4782f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfbdf025c)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x122814)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129822)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19426845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45588b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12b8a6)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec578ab)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc7d8830e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfedf63ea)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x120890)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394628a5)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe45c124e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd85a9248)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb956b236)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b45588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf15db256)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x105603262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd159b244)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb155b2b4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15229c52889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe9dcc252)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc53837) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdedb624c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11e88c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x72064)) (.fork (leaf 0x1622bc5388f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf95eb25a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xcd593242)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xe6dc638a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdbdb035e)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1141dd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd4da2246)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x101153) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xeddd4254)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d2394718a5)) (.fork (leaf 0x102a03) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17e2dc578a7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11f88e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d8cb)) (.fork (leaf 0x10416f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe5dc4250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xda1ac32863)) (.fork (leaf 0x17a2d459895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0x13e25c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12581a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x2023f470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12a824)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcf597242)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc838e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb2362)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5a034)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba15426845)) (.fork (leaf 0x1762dc598a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11b806)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12b826)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc758730c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14620c11803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xca58d240)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x128820)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e638c69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd95ab248)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xba56d236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf25dd256)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd1d9c336)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x19626c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb255d2b8)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xeadce252)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc59897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdf5b736c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xc357f23c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7506a)) (.fork (leaf 0x17e2c45788f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x114a27)) (.fork (leaf 0x110197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xce595242)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe75c738c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdc5b1360)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x4e01c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd5da4246)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xee5d53a8)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc6d8623e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12f82e)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021c43786d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x121812)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xe65c5388)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdb5af24a)) (leaf 0x1121cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x5)) (.fork (leaf 0x17a2c45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10915f) (leaf 0x123896)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xecdd2254)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021e434859) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394568a5)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc4d82302)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2ac5388f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xfbdf03de)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122894)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c718a7)) (.fork (leaf 0x19623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738e3)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023e4748b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x15069928c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1298a2)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdd5b3364)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc157b2f4)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102145) (leaf 0xea1942a845)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce19431843) (leaf 0x124898)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf05d9256)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe3dc024e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc8589310)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xff5f725e)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b441589f489070c3417a847f85560ab412a447d8fce096a037c06f0ca111e64ee845d08ef01ec0d644718b3221b42ba446f8c0a29d42ff435f869e27941a1835f13c625d4235446d81fa03fc12c446b8e1e236444844698efe1e0c12b446793ba06dc51381b288cb0d2443489e286670ccc18689d686530ca43f187dc88b3275c223831704aa08b41324451866e113e151829f04a9111e4eb8317088b01b4063443785520a9c12a4435851a0a4c12c44339cba39b2178c2f1197910c61788cba885f0bc465c442d85e232da20ec2f119690b0e1618bd488370b0c5e9441985862f42209c2c3179d10461618bcc85930b245e3440f85922f12206c2c91785100e1648bc087ff0b245df42cd859a2ea21f9c2cd174d0f661668ba487170b345d14387859a2e821c0c311168d0dce1888b4486df0c445a1436786222d021acc2df16490bb61768b1486af0bb458942ef85de2c1a18cc2ef16090b2e57b831905962ba21a6c31915c90d2e4e884ae847b273c11e433389ea0cca11dc23b0e22278a19cc9e5130e1cb44634337860e0bd219ac60514be180a199c9d7007a031a198c5930c050cbe30485810bb90cb62b2856713e90cae13084ef0f1613aa178ccb1000232ca175cbab0b122eb2172c06d00cd0096132802504d90b365ce826f173d0b265dd8bbd026b167c2d089dd026a2792163cbab14462eb2162cbd70b7e2f62161cbc905022f2a06acb7101a9002e0058b8316e20b1400582fb06222e0c1618b37168e2d640058b8516c22daa162cb4b143e2d32161cb71165a284c597400b86560b1c1888b4905f62cec1788b2b05da2c6c17582c505920b3417282c3001639ac7348aaa8017002c55c42c385862b1a172c2e515a10b361668ade85930b2457742c5858a2bfa175c2eb16190b1e18882fb05be0bb41778b5d16be2d345a38b3716722cbc5938b15160e0cb416582c715ce2ba45718ad7020e2b52196caf715e6151a195cb6116dd0c6618c8ad304ba2b5218cc2c715ad0c4659e8273167d0bee16f82f116510b7e17d831105be0b2c1638af915f62bcc5738ae915c62b5c07c8ad486230bbc58442fb85da2c5a178c2f105de0bac58542f185da2c62177cb0100062c0a176cb0f04c22c42175c2c505be2bf2162c2c9058a2bb2164c2cd05922b72166c2e5059a2b3a172c2e505d639a47338aa885d7002c55b42e585862b1216fc2c505962baa162c2c9058a2b6a164c2cd05922b32166c2cd05be399c7328aa685bf002c55a42cd85862b0a165c2c5058e2b62162c2c9058a2b2a164c2c9059639947318aa48597002c55942c985862b02163c2c515920b1c1648e611cbe2a82164c00b155d0b1e1618abc858b0b141638e631cc22a8a163c00b15610b1655f82c393a62aea005c9cf155900260048a5900150aee0048a5700150ade0048a5500150a2e0048a5300150a260048a490015001e0048a39001500160028a05000d0a060028a03000d09ce0028a01000d000e00289ff000d000600089fd000509be00089fb0005098600089f90005097600089f70005096e4ea89d113e109664e989cf13dd095e4e889d513d909564e789d313d5094e4de800a84a326e4005424f936e002a126c9b50015092e4cf800a848b248c005422b9242002a112c91d0015088e48c800a84432164005421f90ae002a10ec8550015086e429800a8433214400542178e8a001a10ac743000d08463a08006841b1cfc003420b8e7a001a0fec73b000d07d639c800683e71cdc00341d58e6a001a0e9c733000d07463808002839b1bec00141cb8df2000a0e4c6f50015070e379800a837f1bc400541bb8b6a001a0dcc5b3000d06a62d88006834716bc00341a18b5a001a0cec5a9000d066e2d380068333169400341858b46001a0c1c57300050606295800682fb14a4003417b8a4e001a0bcc525000d05b6291800682d3148400341678a3e001a0b2c51d000d053e28d8006828b1464003414389c6000a0a0c4e1000504fe26f8002827b1374001413b89b6001a09cc4d9000d04de26b800682571354003412989a6001a093c4d1000d0496267800682431334003411f8996001a08ec4c9000d046e25480028233129c0014109893e000a083c49d000503e624d800281ef001c24c800481eb001c24b800481e7001c24a800481e3001c249800481df001c248800481d7001c247800481cf000c246800081cb000c245800081af000c244800081a7000c243800081a3000c24280008187000c2418000818311fc00440bf88ee0022059c46f001102c62368008815b11ac00440a988d20022048c4670011023e2088008811b0cdc004408b866a0022044c3330011021e12c8004810b0954002408384a20012040c225000101fe110800080fb087c0004075843a0002034c217001101960a2800480c705040024061827a001202fc13b0009017608f800080b704640004057811a001202ac08b0009014e044800480a3021c002404f81060012026c0810009012e03f8004807f0194000402d80c60002015c05f000100a602e8000804f015c002402580aa0012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xdbc5be47af8f5e2c823cbc7971661210e68f82951a4120de62c868918b51fa66b787e91ae10216132808504cd20d636d84b90c0920be0028258902b325c1038c949013319c6348c5918b6313c51a8c468ce719cc4ee480785e6286417e480593ae031c50a80c4900726344c389e5048e0e8a3ffc6db0d591ff635f86ae87f7243c1fd89e48ff704cc1d047f184da282413446e7846e0b4a36fc47f087114fe11b89e08a27279c1a984f587f20f2a278c4ef09e227844eb8309018d12ae3f287e113e90e7627a837393ae033c50480ca86b310040a583d6840f1b7c4ef820713ba1b9a188c1950326095217dc50d0aa10b7e2ce85fa859b0b8c3f489e08593278c1a183df06e10b1e1ce89e48587097425540d58afe194205ec51313b9002e16387f105860b241768bb9059a0dcc1ac800b05be0bec1888b99170e2e6c5a58b6101aa2d2c5c38b1d017a275a06acb25167203545a68b89165e14fa06acb47166a2d145ad8b6b01aa2dfa1acc35916aa2d845b4437396c20dcc5b58b8100162e6a3f8c2c517c50b1e5fa8bf30fe20b1c5f247f185da2ed4207841b07e70b145f042ed87e61fc41b78b8105da0dcc5b647f1972e0dbc5bd8b71172a2e245108b8686df0bb45b08b6885df0b2c5a842ed85960d645ab42cb86de1fc43fd82ed05de1fac16547fb8f5e2c8a3f8c79716651fae57884c715e5001e651800719491f1666e800519bd1ef66d1884d1b491eee3dd89e31c0623f470247bb9c060f8c70245218a4238bc3818e2c8a43278c29047b19c9a0aec72743819caa002472b437386b22d6c1c0879705f62cda1acc3730f621ebc1ac47b18f2e2cd23d7cb1d13b62c7c03989d68f5b333c3978cd08f5306b44ee47a793b6258c3d1c5870ca11e5e596850f165d1e2e12d877b84e609623bcc5930c011d464f181f503a622323a1c0010e851d163b2875f03ea12ec12d473b8ed21cea3a1c22f044d1d064ed858713b6258c36486568e7f195c4ed473d8b0e195a1dfcde9077e37aa39dc76f04b51ce64f1821503fa2242338c1350a1e19c40d647379bd20ecc6f547358bfe066409d825a8e67278c4498a8711291cc60b3817d0aa5193e32789da833317ec0cc85fe8e3f0a7414b8258836f06dc4ee471193ce0fdc1ea47078a6e1b6c2a8470392ee276a37fc26d004a278c1bc8371010e1bfa380c96110ba255a37fc06304b11bf605a82f68df70f6c1f289f28df31cb43ee43ab93ce0f9c0a683cc83bf277c0c381610406077a098c13103590ea61d483ab04b1094610d81c304a227d237bc09f0146095237ac35d06b60952379c9e10f822a1c3e1414f8aaa053c2a84435886a099a378c7bd13c11bbe44789e28dd71f7426c87d28dbb37a446e8dea8db31ff4400825a8c3318644fa43e387c6279a365c3cd13cd119623283cc8d77277421584230359071e62c81c718b5133e3d084ce8a0f27944ee85070b3a262424588c68a4338b4717852112ce2782351c60314b6180234dc9df0dae18f4359468d8ff21fcc12d467d930e059c3ee45a39086168a337cc0f184919b652e855a8cd7261c3cc86698e5619363ee8a650fad192e4ef85bb0d6d19264f3834f0c8f0fdc2f646458f8a2782320c9110c25189e4f3834f0c470fe42f646218fba299c3ed45118e4e07343ed450793ba1b8c28386410a2107860f089de8c370f044f9461791962a2c46746158afa15d22d1c6e90b45184e4f383cb14960f3a2b3c9e707ee159a2f6c3cb13cd178e0a281690aad0a2e70b828b1c31174e51881e089b3059c26c45cf93be080427b45cd9bd237ac47488eb04b5172e39689870a8d16d641e849a8b67254454289568b630bdc52282f28b5f350c6ab45ad9b5e0a246d845ab9c7216aa28bc5171c8516ae28b8e408a5314a44f045a991ae23544fa45a78b72166425445a5863e27ca2d1c9a9137d16864c1897b13e9167e2f185ef0bbd15ce37186db0dd613dc4ee4571919a27922b7c55714b615620cbc9dd032e276c341867c8acf0cec1e545659356260c37089be8a9727944648a9f119906860d481a10ba9146e4c3851a8a2314444ee45498b06096a2a3c4e90fa5150639087da8a7b0d0c4f1452b8c5e15d2294c2d7147e0b62293c60b0c051496305860f13e9148e6f483ad1bd51486716844d1c5d147e48a83ca8a3b1d9452f87628a371cb43e945198fea27d228bce3d056e38fa28ac59d118d144e37185119312167433944e98f3613a227fc60f0c121384264825a89fb1ac454286b6895f27743c984af1316132433c819b04b513e641c87da89ef277c0c584d489d31e6412b44e78bf629e42fe44e582fa096a271c5d714f21752270c97d130a27d226fc7270eb513761ba8a3f06ed136e3ed8a970fa9136610b825a89af31640de8c5a83c7078c4ef44d583be277a269c1d104ad134636d86b0899f1e7c12b44cd86920ce2265c33b07a101ce03984f513c113263e981f30fb112be4ee898b0ce512a613786370af615d2253c1330731129631b84a392ca253a250c61d0c4611f224fc5990bf5127639587d289371f6c54687d88933261c3c087d288e316e42384497801226a44848983137d12564ae897b0919124e36286c713e912463af8a8b0ec5123e4b2896905a512364aa8a9912a1122e435886d04ad122615287d3130d121e41a883b13e911f63f1847c890b) (ReplayFast.packedGroup 6 0x349469d4007800e343a3feccfb1a1d1f1667d8d14883b10743e247eb98be31d23ddcc5f18f51ec61ff8c4a8f5b30d4625478b986a3142162c2c518491c5e5f48c008e2b2fa45fd46ed8afe23c46c4457f8a5623b46bb452b8a56239c6b0452b8a5623946a6452b881a238469e440d86ce237c6934367800e205468840078a560d9c2068007198d14ae3d68cfc86cf14ac1b388d1191914ae27f88cf18ed13fe21b88cd18c110de1ff88cb18990ffe1ff88c9186d1046305860d09fd0ffe1628863184d0b16162841118210b1616283ff17f90b961308013086e0b92162c387058a2faa04fc15b13be057c3fe406784c2027c036818900cd0a5e14e876d0eee0a5c3c544b18b8a218413785990afe14aa23ac6ed096111ce48b87168817266c38a434d88ea102a08bc475022d08fe239823e85970b2c5bb834d0f762e3a1c3c2cb070e1ec45bc45218fd61482145c28b120125de3f5890092d737946fb49699bce37d24b3cde51be9257e6e28dd692bb37146ea493d9b261e5a496cd6b1b0524ae6b68d80924b35ac6c049239a863562490cd1b1a61247e68e8d30923b3474699491b885a341a178cc8105e1246664182f09223315c635490b98ae31b220dcc2d1881002e0058c1c881f002c60d42cb881e0b2c5a9440f969e2d9a1c0ce4507010fce7228e4a813b02746024357813a300a005c09d0016301a176c35717d9027648583f30836103c04e82ed176d242e1ab8bf0920b0d5c5f743819c920e0228bce3b0a2d14867158520920338a4290484d9c4e213247fce2510990a2e700828a8fd737fc14547bd9bfa1faa3d7cdfb0f5d1e5e6d087968863367c21845ad9b3a16b43de8da88b5b16b46da48f19ae623b66ae88e79a92239669c88e19a46237e68688158f5a33e2216cccd0859106666584188827332420947c5998a10323d6c007102a1f1466187ad19a51f163e28ce0902b33ac67642f199260bc2201cc9108050e2e647838a883b322c1b3400791a210740038c89102a3262003c007194d234663988cf98ba233662488cb986623266118863981a10465fc83ff858a2f9a1c3cb8d06990b163dd82c508220ffc5d78b8b070d0b161628bda8f772dd43d8cb4f16c50c66571831888672b8418c438188660e043d88e5287030e0472d443388661eec3d88e508f770e0472c428b851638543dd8e0a85170a2c70f47eb8fd6384c3dd8e088fd70a2c70e47af8f5e38443dd8e068f5f0a2c70d47978f2e1ef46d647978b5a36e2218c4310f7a36aa218c5ad1b6d10be21787bd1b4d10be2d68db2885b10b421787ad19b510be3e28ce8885b33ac67a4419883210b43d68cd8885b1f14673441999d633ca209c41308321eb466b44198f8a3392209cceb19e1103620684130f5a3352209c7c519c510366758cee85e30bc42068815194110360038cae880710c42018815193d100e0038cac871710bc1c5881519390e2e0038caa86cf10b41b3881519350d9e0038ca886af0d5c20c809d176610321abc2c517bd0d361a6841308060e2c5d8434d858a2f7218cc3670f2e1ebc1ab8319069a1faa2c5c58b13b50d5601e89d686930d544f2834910c6278a3bcce0d07f6383a382c8670afe18dc2ba46199b320c3c6cb445f8fca1f8430c847c825f117422f86f913c9048e1378157025e048a30ac0010e921ca4382453f8c121de21bcc96313c625a44b2853f06f10256130809500f6019a098c98b13ba261c4c6813113c9168e1378614801300242d148c7930e27944c5898d094e2772266c33b099915960048564832f062c0cb41ad93ba0e441cb81ac8cb3258c432894e88e309bc23843cb8796279a32bc9db0cb2298432b44dd89ba278a2d3c86d0b4d13f627e89de812709cc04943998732279233dc67b13b919de33b89dc8cab19544ed46538ca6276a45fc65913b519e633c89dc8ceb19d44ee42d385a6278245ec0010e09224644889e2917323244f248b591a2279244fc8cb13c9227615b89a08e8f00143a3483f918e279223dc8cf13c90aee15d847a8197032c4eb46b38d66277a357c6af13bd14b6139852c8f871f0c4f047bf8f7e278224bc83f092d089e00082268f831f044f0485b8512216a1b8c37113c5226e137812285ab0b544f042d785ae278216dc2db13c10b6616c89e08b6f0a042db489784c2019a062c0c513ad033e06789d6818f031c4eb40c98192275a066c0cd13ad00be12e802e912b0de44f1437586ea278a1bbc37713c5224e1cd89e487470e8c4f243a1874227921cfc39f13c90166001805887a70f4c4f343cd879a279a1e8c3d113cd0f3e1e789e68aeb09bc2ba41b1836227720d9c1b313b906be0d789dc836b06d44ee488f87aa279a446c89313c5222e44a89e29113225c4f14845857626ea35bc009137d1ad635a89de8d6319444ed44eb911a278a0f2c1e513bd079e0f389de8903098427543d98d6e277a1dac6b113bd0ebe35689de86df002424042ef875e0ed44f9409d87b202745c88b9317122e1c5b089d7020a2dc45bb8b6505de2d2c0558b4c813b0dbc5b8884513ae2d845b282ef169602745a648859ade1a346b8487993be1abc53e86b290d31cb424c4859981218446054857868e095242ac00909010cc6304833090a711bc0cc860d04b521461e989e68fd71fac57a436f86de2dea290c5211c6521362908e30908b))) (q (q (ReplayFast.packedGroup 6 0x13fe18c82eb09fe31d2162c2eb06320b121c3c2eb06320e1a165c2eb06320b2a1ffc2eb06320ffc628441b8016106a4bbc43312ed0a2e219828a8f7b10cc3de495f8ef2257a4aec77912b910c630c84308f2f18646ca8796864f1de46e042138ef2370a0acc46107ea0c9c109836e82ab05540ac82548fff1ffc4ef4b0786762792582c16102c60952349c809185e30e2347c6930d1e096a487c90f0bd92c0e3c6878f04ad2ade4b08ab69603177c53785d895ff347c14b8d2095fb279c200815d0bd92bee262890d0eb52be6149803904d501ce03989da95ef18f44c5894c95eb14143eb4af393b613cc348864e8a53278418485288d5b26d442e86168d37277c31e89df0d361b5c53d86ac95e31b6c3024aef90ba26d4445471d84b61c743754aed91e22b5412b4aeb93be056c10081e695d31c3c12d4ae79bd223dc6f54ae593be080c04c81e495c70f9c0a88a4f879a293c1e74ae184ce2b7e147829113e52b763a58839105112ce25984ad058519d633a8a7f0ce52b6e4f286170e5a16a4484883e8c5b18b44ed4ad991ba0ef44f24ad78d7e276a56ac9e312c2103e38586ee82ff212441c85b080170bac2078ad717ee05fc56a800a95af0d5c005417f82fe2f923bcc9e71b760d246de42eb85d6276a219c77913cd0c6618c835508652b56176809c95a70fdc1cc494783e22a8c3584939928e24e441f4ad1814e28c247bc8f711ea096a567c535097e0b0a082cb89020a2e1a566c30905fd2b2e298853504ad082e37584ea83a7082c0e987dc959308440ea87dc806700cc0174121824204dc2a940418aae047c2a84031806201040174ac787f20f5a4e0c9db0d062702562c9db0d06161439f4ac38e5a234a1f1c3e313c52b061238226806f00dc0174abf8c12164c2fe4abd833617f221dc43b0871157e2b0855f13e927ae0a289ea9577277c0f6815103c52ae6304859106692ade42e8950956b0fec3af4ab388ba10e2558c07b00cd2abe0a28aad0ca529164ef820114892ab60b2817b0aa52aae304825a95531f4c51e87dd02ce096a553c60b0bfd2a9628787a894db262c0b4c50d0fa505160b481450aa5194e4ed865314da1952165cb6105952a8e2c389da954333fc6894a999bd223dc6f5417f981205fc6054a9388fa193424d872515252a5623e864c9527140c12d4a8b8a12095a52bc9db03e2295c2c081a90bb92a1e3f385030fb129f66e68dde949b0b7c2ce8a4c8db330c461c41819ade1b646b8416d830205b43e04a798cf2066c3394a678c8a05e43784093830e062412a407980f2024a532c75f15121d82530c9db0d06295a1d3c98708c627921d2c3a70749297e3ee81670fa5297662c868f18b529660f781eb13e515de2bb8574949b048430146818d0229324f5c7310f811cf64ee868313d5093e0f8873d13b5070e0e1824f13e9295e4ed81f10b021cfa52acb89170e042c087825894a715d412b41a383461cfa528c25b08fa1c843ef4a4d8d0e27d2524cd671af9291e65f8239198129160ad84d494830fdc44742498492089a08ec127023a154a51fc0a7061a0bd251ec7210fba08443b24a33946611f43ec4a39840613da51bc7210ec928ce5338505143128c618482f48253175c09485dc859b0b3412c4a2b92ee1ef428b88ff07e616ac1c043a5874a27ca0cbc18b13ba28445338196944b1a1412d4a238b7216f412b4a219872313a4cec99d13cd287e27784809437279c1fc8a0689cb14343ec84c909ca155a3e3c4f30f8d037e06f80ca942b211c50a4a1988fa096c39087dc942b1434262855094271bbc0d18888942327742c886830cf528362ad8a650aa9282e4f3815113ce0f8436541978316065c4ee4a05940a279a504c5090901281e4f3815b0bd928160ad84010bd9280e4ef81eb03ee07920cbc591032d1f0e4f0825b08fa13cc3e1497984b608540fe84ea889b25e422689e094031ac40b6873e93ff1dd43b889f493fb278c2c388fd111527ee35f864a814b0284052825493f31afc1a086b884770fec1e74239847608e44f049f787f610043ad49f180ae014c066470d8e1a18524f7c3e7007609920d8c1b1144a06ca4f6c25713a60b0a4f5c5950cf527a635f89d98b761ae24eac3fb07ee1d6a089c3490b910446089811113e51ace1d78a7b0d65274e2e385c504ad17262e483cc8e37053412a47098e121c6c45e49cf920e183c2ff49cd8d9e1b842d449cb829e155409c89b48c2f185c4f249c98eb61d7c0ea87348683170c2e08256867f0d0419f8254938f099c51e826a938b23f401245a38b82168a4e1c58504b50836445820d0ddd27062c28652937f217c4308256937b056c35f85bf07b126ee1ef899c933f217c4cf49b9889a110c4a949b7814e051a4dac8d911b6096a4d9c34906760d3c4f189b192c6253a4d0c0a5122d267e3858614933b0f34515888e90af0d1442b499b8d9e1af427e4991845a089a4c6c191031e0952118c231044d1c0e11b83ed04c9051e10081ed028e07a2226c703089a278a4c0c85d08ca25ee1ef89e2922f00d40ae802e920314bc24048f190ca219c12b48ed8c56276a473c86511cb1c9c45e48e193be16ec35f86b491bf0f7c4f3833b0e21033e4eb80cf141e0322468c3df07a1233e03880ca919b372c6ee442f9b7e366c21748cb9aea361a464cd4b1ac9218e6a58d5e902b) (ReplayFast.packedGroup 6 0x27925e8c0d101ae16e42be859717a10cae31c832a97ab18dc31c82568b6f160434186090b6d0c5618e8314894f166c2ba440793ca101c2534bd3889a110c4aa495f990e1b24642409d92be02745178bfe813b027460b4a2f9812302c5178bf697a323c45294bcf854228c25e6c4eb17972a6c37745638ac615a412d4999933217b25e4c0a70b6111164eb8255014a1112121c243044d2f1e1ef822f04c9091e39782470eb5129e4f2845d094d2f1648387730eb929061a78a408c6b18d44ed4bc38a5e14cc12b4a918fa62a443ea4bc190460bd25dfc307046e00925dec9df014e07b42e94a39840e13142ff45d393be174c0f147c1861e1f0239eca3913bd19ee4ee89890c561cf4512867a97771e6424e45198fda14625dcc6090b061772574c47d04b61c943ee430b861627ca51ac30705f924464f18961136a2bbc59b858315d122764b6889c921724444858c5918b6314c6238a3518892ede4f189630ddd2ed64ed896314012ece0c58ae495c3029c05586ae939b04e4092855892bb1bec5704619939a272a2d4c9e30b5227d44b688908427186410947978f2e084a209c79712b90e2e1c5841286af0d5c60b495f813a3062109c21312bd1bb61098dd2885f0c9c6ba8d8c885b10bc523831905d61bb220cc419148e10b46844ba3883234122d6c4191a050c9e2d68326886336442184b85816e2e124ccc3fb13cd118e4cc846313b91b2636489da92f3276c4f1858711fa28042ee873f027606a44bc4b8381de2e0a03cc01f00f11ab635689e495df2bbc4f14aed95da278a52bc1ed14ad065e0c681968c5b1df4277862c969f1e245d14b0b87ce2c2a583c6330cb107c60f681f11546177248ac9e7122a2434583888e95c72b8c4f349fd83da07c455185d68e1b217c38649fb87be27f24e8c9fb13bd239e3cc88e6920318c427789009337266c4ef48d191a2279a4ddc9bb13cd0f561fd83d48ff7279422e87fa88d711ac4f142e5801a0b920a4c04502911de63ca862c8d671db438f87770ef10e6e6f48deb0e6e2d3a0f3c1e713bd021e35989de8107279404180870735267e317857b0b8215d23c3c787133d237e46f89e6847b08e411e4713847227443894717920a1c5a467c8cf13ad2dde3148b7696ff2dfc4ee46758cea27725d8c20313b92ebe4c38956975b278c4b0820c975725944a94ba99316254a5d3c35106a6095237cc633129d119e0d9846713ca265c37c4ba582522a4a5d1c9af16612e864b2863709192ade3c08987156d2e7e4c3848c973b279c5cdc3df07992e661a88ac0972f363c2184b95898a17ea5c1cb8313c52e4e024802e9723275c01a80cc971f0d540664b8d840e13525c5c78113161f625c2c0b904a92e0e4da858511212b7e56f826c970318343004b7f8406119a4b9c9731089181609b811f0c092df62c6857696f7062c55940c5819a285c0624a7f93b629fc3584b7993b61b242c38a7f128d2dde2778b5696eb0c9417f4b73816e225a055c0ab13ad2dbe30c895c8293025c0a4803296c71b744f2429b96c60a6c4f942e985d21fa44f04b6d9af22dae1938d8b0b592da64778dea836306c44ee4aab8c1a2aaa5b3c3f913c91ed63d987b50ddd2d960dc825a85d335bc1748d7092df25bc422429b9a3e0a6c6904b639a420a6468f4a439a3e290c69048cb919610ba5afc4c50ebd28de41c8a3696bb21042a846778cf229cc33b444d889a276a53fca7f0c9d0e1e4eb8b61070d2d6e0e384d713e501e6236807894f3276c341865289cb27740208a7909c92d663c8879504ad2d5e3ca850b09012d564f1896315dd0bbe0b1800d006a2d42081c03504c90406080810305de11b2404cc69101231146274b5393b62594279864e83cf079c50b84d496a3095437b802e969f0ee44f944d189a2277a30dcde91bd60efc30d4a3b98b21a3c62d426984d228ec1334b4987be10d218ac31513e52d1e6be8df11b1e37842188b45842637425a1ca3b05ad23761dd88dd13c92d0629d853904ad2cfe564851c967b143c3e94b3b93be14ec599458b93c6162c2754b3990721f4a507c9e105b6283c16a4b3381a6030c59989de8ce71b5c3394a6f94de278a53ac9e5116a29d444f4b3793c6258442e8a6e80e701cc4eb4b3591ee000c12c4b338d7e0d043574b318c6625944ac4a6f912229bc4444b2f8c7a26244ac4b2d8c66276a595c03908692ca64b286b0964f278c11b86fe964b1cac45e4b23862e27ba590c317162521e64ef86330d7e21e258fc03d09c52c764868338963720e437c4b17962e276a58cc85d130e256258bc6330f4d2c566858d2b19ee1ff2504c309054a0bd2316c53114110636316818d13b90146063805101912aee4ef80a715752a9e3698aa6891f258c247823713c52c4e11b83df04c92c46119826c961f13142aa4b0d8202040c4f94b0b87be278c2c388fd0bad2c2636d89e8945723f41e7438785960e1c0828b70927b113c51844d18a6e13423bcc28104b510ce2198a2a8a4310cc29046198c3224f2217c7790c3210ba3d7c4330f5d16b630c85ac920b0bac482441d948e1072209ca470825106652384189237291c48d435785d60d5a176c2eb05d90276175809c86cf0bac523831906cd001e18c82eb148e001a3d8c2eb06321ec221bc2eb063210da295c319148e0bac295440d86320bac523840d1a75)) (q (ReplayFast.packedGroup 6 0x1734631477b97122e1c66d8a548b9b20dc62343c58fd610721e1cde91bd617341e283c30ef5001600285628383316462d81c1188520be4e18732838b316462d8a3b038a07044174ce18dda378266fcd1f0ee234823f5c7ad0fd5300668f8d211802257a58ac72915f5290e6558a43162931f66898cdc93d731f4201480f901e27aa46ecde911ba37aa1c3c3870e29304e6098c2896230a345884cdd9a5232aa66dc2810ac5336619689b4886734b44928ca916de354c4b38d670865320e3378c3a909b1b6c5ca47ad8cde1eb22d5c84d0b552056641881499af1ff418c881499ab34046894cd39ac62d1e6948cab1a9d10ce5a3843298f3358c5b6438b98f20e2a668c66f1876313a667cbd50945333643e864499971b5455c49179bd2327c6f540978eda28da022c045012e245a664ccc710c52a0612b89018a1224023ffc6db0ffe2a041da4cc78ffa20520b6c9db09e605b43294cc5829e096a661c0eb08fa140c2da4cc1861a099244cc70f11311be64b286f88f830bdc2d887c08f47276c4ba87a2997f31643448c5a9763277c0c6862b1762135265ec7210eb932ee10180b509a932e668f89ff1a4132de4238be699430cc412d84b910a50dd644a8375089a3282391c7230eda1d7265ac7250c9932ce30485810bbd2bd63f38af492ff25fc4fa4cb193b625d42c38a7e995f02d439e430386420c0c17b40d592ea0352656c4c3058532163be8a3291cb1c2c4724c438d1209625f6c78117d9212e42586b6985b278c07780f30b0a2bba610c9e30e1e321245ec70b0e5222f260fc70b11cd04de4f289b5116a185c391859504b5047e08f81370bfd2af60d48abc9697115421d4007800e2052474c8e904b5257e3b6825a83f307e40f1430b861627cc136808b05fd1dae396895e8d071a1434186810ed6096a4afc84711ff14344ca8a90901323fc2d5438796960e1a175c809183e2d2c175442d90122d2c60f842c88673084219481590122052491c809124516be40485ae800f2d2c60f80068f632d2c60f87b0886f2d2c60f84368a57202460f8b4b12be14aa27fcb4b183e13fa162cb4b183e0b12165cb4b059519be60f866e87ff307c5a583fe8837307c20d400b983e002c6168c428a2f308428b45ab984216aa655c8091a7d30ae60f8c2a9853307c6144ca990123502336c66d0aad329e39688b4943b0bd450e82fc994b27942c988db08f52b7e1858ade994706f40d74a258d062892650c5890d61103618689ee86cf307c4048b4b06ce2054648840c993f237413988f6993b08e43f84c9b91ba224a4e4c4c5029e2722584cc3716111eee3dd838a9933258c37c4c9790822c3a64ac14f1839324e3c48baa9923290c6854c219842279471a89971c6d308671a84631c6d202669a88091a6a1e1469b480993c20a9469b41bb98aa20220d1c1bb03451a2634481c513b9307e60f818d1841323e4f383e713391a4e4ee8c4718a61a4a5ecc34917b131ee053830d05e931a663489e10f02317a634cc6918f618cc4ed4c7b93be029c4eb4c6998f627943928c69191e1e743ee88490b61323e63d8336991b2d146f04c8b8e921d2c12b4c8986aa0992643c4850c89040e18b8102990b278c46c88888593278c11b82c88e37054c38d4c838ffa32063f5841c9693096401c8b4898f71e4c62f4c77846e09b263ac857160a0f32465c863119531ce4f188d914dd08560ea821514e931b662c81c118b531ae101815103da02640f44c6983e6085c53a4c61831a2a1450b4c5f93ca1c9453a82170c9931765c48b870ada15ac4fa4c57864a026c17b4c5187d20f3a626c9e7068626ea625c25716b222f25fec2af05e52d361c38b4b969602ac5a646359876313c5fe418d831a18d44ef4c49898a211c3b34c418b5a345a61bc62f0c62095a61acc3113cd282e4f38343141530ce4f383df0686223a618c151184f0f9c1e74c25961a04442aa4a8d852e147223dc571151a11ea523c15702ba11fa182c31f060a0bda0a6c153029a11fa185c303061515fe68f871f1a410c9e1c58c6318f10c6668f86b31a410b6e612894c80ab0b4c02a82da85d7257c19382eb148e0c642bf8d8c8717257c1c5442d92be10b220ec95f0839100e4af84029233257c48c42f192be0bc21b3c95f06cd001e4af8006881b257c20646f193c225943784c259506255a19fc9e3067e0ea426e4ab587ee2ad2611c9df0402135260ec8411391306e22082ba9833165c3824c17841a06ec12d4c1192ca1e044a84c0f8802184a251c789094530364d7879312991b666338809106e1b6246ec8dd15b209621a4c34913cd2e0625e8b80980f1a3c4ed4c0587d20f7c3994aeb93ce0f9c0a883cc942f277c5758a171489300e39087e30c41297652e89da8333131436d81989803347c3bb8d2097fb319461787ac97f70fa41ef84ea966b2b6459a4b6582522d942ee4a15942a1b8a5fcc74b09861d6a5fac9e5107e2a6c45c4bf3897a1ddc3ae4bf1802a004423f4bef8dc6167433f4bed92c22c625f5c9e7148228a432445898b12276a5f4c9db09de18e43584be7950e28625f1c72115552f8635e86c313e92f7e28786ba97bb12f430685fe8eab1d5439a4bdb935e18cc5844b3591ba2cd20d9c60d095a2c0202fc9dd040606cc02f87a880c7018c44a4bd98b7e1b2a5ebc9e707ce05443654ad395a6) (ReplayFast.packedGroup 6 0x280427986990d4a30dc32780f902f6156a2a4c9db0b0217740d4865684e3278c4da888b18421522113c22704e209aa251c633135e128a592c63312ca34aa4b9c555029e3362339c55914d2154a0e4c5bb039118f631e8ba888ef056c1eb41c98392275a1d3ca0518c5098e1078476839319cc0e4878104c6261c1d38a9b13b50e9e4c38c61156e278c4dd83491822276a131c67313ca0124186813303921e0411c840104c60d2403f833b06a6278c12a80a513b618cc37c8c110b0e26bc4c583a7176e0bd4515802b007e05c43d448c7935e315a131c9bb0802098c4ed8a071a59098e4f189610ce61e0411c8401135e0f2c6138d3f02ae098c052807500fa231c4b9880710922a1c4ed86bf0b0e13ac09488f684c726bc200888f04c6278c69f8c2712c20c343c0823905ea0bdc03e884915fa00a46a68d3b13b6161c2758bb7025224c454386eb0ea22d921d9c3b9076627ca54dc63317552a065b58cd31af1269e39788c692e72794099839e8ce719cc0e489dd131618f464989da8ce707244ee89db131618f460883490ce626ec4f1467393ba14340e4863d131619cc36b8781080225844a8834910ca060c2f68bc302ae275c4b9880700fa029418682f692e7212419284e490770a3c133448797962fea1dac15b1a3a26f2125c0a5061a0bfa0e4c1c90686278c4ed8587069208e44ba86ef080228ac0ae88f911f629bc1a789e506ba01fc4b9877d1a7209842df815b11ae25d435f85370496275c63e89dd014a26d40c883b50a6e1df42df89ad10462c942598257186e267c4de88ad11521b3c24343b5876a1b3c37084ab090a16d441d864492e734c44eb483b8a1e0b92243c4ab0c9911a629c8b76880f195c2ee8129194d092e29b824a839331340e4424b8c4a1b5c4de424588d22a020e4c9db0d7e08e420089e31a7e25d42c384eb0dde2a6c2dd83591a7604a423e824503922522122c23913c6100469f89db0b0e25d427586ef153616ec35f89d70092091400a807500fa120c2038c7b015635844ee424587962bf40ab8d1483931df42ee82450252276c4ba8a010e7e2d9447b824b039207d43fd89dd0c4220ec2438485134e25ca6b0c6250dae0f6269cc15d1a711ef66fc87bc96d32da46f44d5f86460bda6aec11d0242176a698c07f06ba34c26acc4b304ad355e28487d29aab26d44fd4d53936a29ba66cc8d511ae3362613c14b184d353636480c68d5f1afc61b86ae86b30f9c1ac4d4b8e2e21646094d4991f212126a1c6d705f535062458b249a7f23f444745778b1e15da69ec5bf0bd92bf62008afd1a7217b22a2c5451bd134ee4f180f301ee160c5b284ea9a73055c12a4d3791f6211269ac31f0df5012602489a09a670d0c4474d31814a120a696c6330d7e318a695c953153e253a631c6af14d21ad253bcc63080515c645a8a770ae119e628686789a5326d44484c93935e324a1fdc3fb13cd349e10f86809a4b34b44914d23990220dc4ed476993b61ec441b8c808d071da43414d1d94d61ad268dc30d1439345605084828fb314343ec4ca9889e32a24c9c63d12a11ade41d89930dca1ada544c4c516b91b064d286c10d691f5e3ec8a890fad3446261848a9a1f1cb44238afa9a1b13140a74d098e360f32683cd79086134164ef8b850b9d325636d88411929340e04d8b748bf71b6c2fd4bbd93be05445de4ac59746345a529cd7b086102560c880948f8f1f9c3e347cf93a6294a3e6c9e508fa1f343e78d02938318945128656900b2b144e086c900e6201216fc9d305be095a681c59317e933f65fc825685bf130c36a82de99f714ec29c8b41137e33e63858b2499eb1894512865a8af312f43ad45758af215d2653c1a908f90fce4f28987194d0e061f9838099e727942ce8c6a99e3164c45c4bd18e922f446454cef823e096a676cb890ac62e1a675ca8915e933a6165871499cf34b46144ce5854232a61838a1c98ff1cd43ae47eb8fd6353a63ac03b061a031a088cb8902222e1a06ac9db0c5e0352635c9e5132a1cb45fa405980860162621cd691af90dd61c1837497a32d045bb47db8fce1f6a48ccde9166a37aa31fc4b90bfd0bbe073863f17a1003e008800f05dd106648c841885e30bc420c491b9232246a28bc2f112350fce28b83f2924732a44914c2b99523552614cca91aa50d5e1ab8c2a813b0274615440398fe100a60acc15185130c663a89e682db05b44f047ff8ffe277a5d8c633176122f642f88bc91cb1dfc4724c0f831631aa5edcc3113cd290652089e6976714dc5ed4b83981e279a5becbb313bd28e60798b8280f3080451c401d803a01e2011c023109221042d8463b8b722df22cdc63b10c2166c2d1441d9886107254ac8bb1529338e25c8554800b2e245c3800514a9287e150830905e919ce4ee850d0ce5035606a89da91c7142c50f447b93ca11ec45a89970ce113fe27f841c8a8b238c6f545438a8a1b842a184ab0935257e31286b88f771ea402781b48e4b257c392463598c61eea2e6c5cd0c69336e6ad8d628e4b11f44da872504b533361508336998726d445a478b8612113c17a466f8cde1e2a655c83917f11bce18783170de531f60798cc2988730bc27f445f88be11ba2fdc4bf0bf521ee43d8ccc8e8f14242b747258e4a1c3c3a3467593ba265428686e30b3a19d24e1cd2b19551fae67f8c7c8b9b)))) (q (q (ReplayFast.packedGroup 6 0x2edc18689d69ae7130c3a588390e5a24346a089e707be16f45db830d13ad2dd605a8b74976f1d6c3b382c3052a35f25d7cbb713c52a0e4c38baf150625326a0c0d101a62b2a247c06d007e0c5c2474d2d93be024c50b4cfb8fbe140c0be855899d735344f14c758a0a1f9c4c5878119d62e2a61cc3410bad302e36a864a932f279c1a985ec909f291c3134565898a243424f44fb9212213c2b244ed89da13ec24043a587ea0e92231c463132e2792604c9e101d603cc23e87810f7d28b607a80f319d9059e0be81670ce50d5e1ab8c09013a0bb45f28a2d181520c64f089d7062e20c2158c9e10f0a0ac21a5c9d7007a0d2a2a1cc3913c106fe0df85428f9f03443e74afd8efa33ea22dcd7313bd0556008815487ff034422d42c5858a0ffa56bcafd13cd1d560728d408ea71d4c3aa49c19382276a542cad7150923f647e89e296ef2ddc4f34c279a5a277a54bcc2713cd238e63a89d68f071e0c47146c18d82277a204c3fb081125564aa8a97129d19de33b89dc98ef0aa463b4c6398c6277a480c78312010b361668d6e82df04d40b78600948b00f40634a2993be024c52241b593ce17b4514888e809f1d743d481b5009e1aca6cbc3df004936561ef888e886310c46bc8d7b0fd2351c4314d9393ce0f7c618464793ce34ac4a789e50692191a311c9e71a56253c4f283490c45364642e8bae98e70b8463946058c0a096a6c7c1d304b505a64ca81689b1b0a044424d8b91461f4a513c9870fb91abe6c18aaa87470d145ce439f93be0d04357405393ca0e8c513839e8097014c02581ae9b1308e416942cd9ae20ba41664d879ad62d926c1c7210eba1db41364d818c66258c4aa4d7d86aa099a3a0c9db0b0e18ac3648741025228926bbc23914dd35d64f0830900da0b4a6b9c203012613526b6c3e704d135ae4f1858712c6083257bc9af0f2618f631e8a9d15ed35964f3851306a209526b0c6331a9b258c4a84d3b93ce055c1ae83ca9a3b279c1ef8343133934564ed863313b6161c35f8bb498ef01b404a4b179072261c396879314bd264e4c48992950b01cc58b48fd8b0e258c445421187be31da0f9c1f304221d722beca8513b511c62be847087c723f41f14cf993ce0fa41e64cf58b7e0f32679c3ef07ea2c32669cd711ade1b1436387ef8fde1fdc4fa4cb5831a062c2464c49921a3122658c62b131212325fac9e5121a2fd2114c2290485329e4eb803901fe03221ffc3ff0715321e41c86209653276c35f8b2889bf20e426f4b6b9af62daa63ec07315ae1ac2639c2e70df5315641e849c96532ca44ed46ff8dfe276a5dbc587176d18562458257099e18523d3c96311e2256237fc6330d7e1e9a02ac0550dfd2c664b18793163130e62558c868f9f16643e745c391f6170a5c9ca010346096a344c9db12ea2fa4478401d8d1200725a1c9d7062e01420aac15517250b564f08b4305a91b6661c869318aa1b6261dc1350b3a1ea22e6c9e5121a33ca17cc849107a0be21ffcb4d120a2ffc6098c3b07fe17344ed4c0d86a60d440524b2f8612340a583cc4709fd1f7e42385030fbd25be1a4834312a11a662dd85250d310c4e18989d68fb3276c2778cb080cb20f43ec406180ca01840d7495f860e2c4a476c987181923860c68c2311da2772468c9df170a024c61148559312140433f46f98e922d022e1c82d12dd129e05580a709f9051e29b895e8103020425389db028e0d243c086f8828f276c3198147010210042e1809f11a1170e4ed80810c6629a450288e0894f31340a3406380c60dc222dc48b094d10a6191845b10a90e9e2648a24828f278c4ed89750b0e1afc0408be9028e0e9c2e185c106822c0c58343a7828e276c04087810df20d244ed80810d7e18cc1d3414793b61afc4f189750b0e2fa420081470b7e170c2e08a2b15d9051e4ed89e30d7e2c5c4eb84f312ea161c04084011a5a056c5158781140a0d241a7835b06ba10a41af873313ca1bdc5b28b2f028e27724afc6d712bd09c6094827097c3278c3878c728b0337ac4378580979716bc4924bab94562bb25d4c3db05221fc25bbc013002a2dda4c7c30d08fe340a425c98f10952dde1ae8afc95eb029417a4a8589de1e8a463c6bf0b0e17722c1c9e30b06236c399487389e633d2303caab0c0d1a9642f8cf8844f1ccc1068b64810302044eb40f984f209aa040c08101f20d241138a85130e30444ed41c9969a352a040c9e50d4a03e41a48a850676278c4b0808106a602944d781c908021034186804905ee095413089db0d7e161c32884f310e60f2413d87f090e728ac5d68ad50e660d661a08b6481f310045028d3d1376278c07c886710ca2f0c36d835909f916066f5891710e604a207cc9bb061a231c20085ed0296160469e80f88d4b275c11389af150a0724352834915ea0cec4f289871822276a57ac9e3156e27941a98b99014a0c3417a4ac1830a176a352c6a51376278a352c227135e10042f68157150a072455b89e51582029418682f48d332f842ef40f993c6276c35f858701f1089e11389ae8caf265457a458187d2223a113c22713ad156e23e8cb504b5089e113835d06b60294024848286b31afc4ed422793ae31344ed86bf00920c341ac84011a7a07244f18d3f0b0e175c1aa85ed02ae291c24182fd044e029207cc5d713b6278c4ba87330dde08343858b650a06) (q (ReplayFast.packedGroup 6 0x278c42e8a6701562f3c4f08c21061a0bd45b98bf1121a2f0c472870b1426222438e88d508be04ac3a9813b191e2c0222fc4bd0eba2b5c22f4143966226bc0558849061a0bda08ccb31135e02ac08c88491c4504664f383e9166226bc4a1869f0d4e1cb44c380ab144e297c70f872d130e2cc44a187d3144e279c1f489af0d2a1a7c35389451252278c055811906ba055c67c4119921a046450f8a4113c22f743e64119921a1cb44c387d30286278c42e857913b624344f1811904ae072c5ee8d528af3297c0928579136a15544694e1f979e27843f18e1f133a375a711c30d05ed387e1ad84271bc9375e4868bdd0662096a598c9e310ba261c6eb87811662276a6ebc9e1015614dc5e74d2393c6278411b82a100a92f4e2268bd31bae2782583cd23160d387611b810296e7109c17a4a6794ce004c00680ab0905299e130853b0916299c4f08781135e261c59889da94cf14dc00680130156114216fc90d05bd14f622689610a7a10e2230c2070402021a03bc9e112c21c2c533406b80d601dc151818916e5042e08580fd0e8d0dbe230836e9c372f543164e199556177a334c77f0cd1385e11c840c9b7f279c1fc8a9694d71e044c585b28eab039c2748754817302e405584fc8c0f03c407586d50b3a181a52ec03d0076175a428c9e312ea103a35ac50d107a1f4a1ecc6b514d60f621f0c3e10296214227fc07300da1bc44ed44d3990213fc52e8dbe828305042694e15897e1b6c5064125824a1d6a709c349079519f642485cb0e5a13a433e4a4394863372708c013001a113c19b4e0f986e0ec24e1c34f08711ff666e89c319221ff2681c30d1a0538364f381630c912cf63cd863c815f02bc59e88969c17261c6b04e09889a110c2d94a7b94f6176a703c09d169a2412702c84910820bf2701c9ff04d12a7e2518a9f192529ce5ee8a731701301e63b86f4935b1b2435f81e4921303dc603489186920cec448484b8f022a6a370c3651b9103ee48486e1135a212a021c0ff008603ea2aec4c50dc6157233cc98b0cf1315e1868c569c0300ec1f3830d010937fe0a885d29bfb1c6c1e74dfb97ee21645ff45618db227aa296c5610a59363661786d8982f305c3994d17837206743004c51847233021f1c3e30e210dae1b5836d1981312e084811b0bb51f7e3f387de8f430fbc1fa89f289db1e8427644218692118c21085b297f331444f3472b8e56312a166cd8d05992ce6396890d17f107760ee8d6e923f1cb459c491d923a247c6488d1698931cb46244df790821ca4645875a9beb279c20085ec8e2b2d3438a455d8a1a211c2ae4de793ce0f9c1e844338b5a248468b85af08652ffe5ff8c129bcb0c3457a4a7194e2278a1b0cde90dba0d844f14d4187f636d2476c85d11d9276636a89d8861f19141878d409bc3096c3bb82109bbb01b444b416582ca05ec2b74dd7930e1e044ac4dd587f60fe42dd85fe979b07dc10289f290bf2f344f1440f93c6217c2074bc7861a2f1a5cac3fb1729192e4ef86db0c9532be65789de98cf27843be864498a7314c6334ce38da61ba44fa45b78b2216da17dc6e305f5181e2dd86068b17162c4f149ef8632337244fc22d13dd0e361a48135071a227a2c5c5890b162a74446454b91b6164c2a5476787d2276c6b5876699b326d466c8ce29aab21744ed8d1512c635526e9c0a713ad12ee07884bb02721d722abc5030aae05f43ea45798af22aa26e8c23904d5049609287649b97279c1fb85ec9b8b143441e84c895df20f40b446ad84b62894282867e87a7164c2fd418593c6279446d80f301de261c42e86ad07e606144f383d315dd355e3ca8d568b1f276c319873e8aeb163c2ba4dc39ade0b846b84da9851a36a2538c88914e222326e0c401145536ae1a488ed135e1e4c6d541dd8fde35c205cc0b703ba02e442b89e69b7f31b40024bf593ca05542c98bf5112932562628c949b7b113422189548e070c5c01d87029b77122c54141dd83ba279c1ef83cc97372e6c4f343b193b61afc2be410182020ec41db8b0c99df06646774db98db614dc5444db7991620e43ad4555830a15526dac5bf0bd915560cd873e8273053c2aa813904b536ce37b85d29b6308e411b89e3136a21744484daf99e232026d6c8ed13c936ae4d989e499e332fc6784da9846609aa265c3df099529ee53d85d49b4f1d2426f4153908e350a01bc153006d369626287309707279c0ad8b829b47215c4dd4d3393ce0f7c699448787c6121a6a9cd1510ba258c6a94cf1906e28ec4ee800318da09625bac44f060e2dd262ac60d096b12d430048eb897218342374429840a0ff421441af8f0228244f0415591d633c2051c0a3006a055202bc50d132a3152026c04d00ae06ba2a9c4c5108e1b8c28685529b431e4c54148ff85ee212447f45718ae2279215dc1ef0575367e12b8727189502fe4f3835d133902c64428003059901a603480b1017e27ca6cec2070daa078a1e9c3e907f60f4a6cdc47d0e421df46434d9991e232626bec8f112c625526b9c35d08fd35063df8073018d27f64eb80cb019a00f44fe44b7895a12dc16147678b76276c35f83df07d2278c68a8587155617721aac8391a821d2c4f3872d01a6030c261890d0eb61d9c14a8d7313c621746be83e914460b0c4eb8355061a09ac11c8baf13b535f6261874b10721cb44868d410b7a) (ReplayFast.packedGroup 6 0x1ca43358987108e2b0c10b8db514be2aac30041cd839a072c6874215840e07920e6c14f121a21ac394800101a603940738615039a08544c488d30f321d543e789e105e610ac51f89d685e70d3c32b8989016a2434179890d11b226d455584bd0c0e117c19c85fc85e7278c5cd8d330b7e2c145c082ad05e6211c194851b143202bc1c8853d1bae199c0398a78867316fc5c6421581ca039c0e680b5069e2434435872900021e644c38ac30eaa1f3c4f08215072e223c6da8c3307d22e042c188470dd508564ee820303160d3c23c8b050e7a0f345cd83e70ecd073606980e501ce1854486886b0e52230c2ce88b113ba2aa40c582030ce22eec42483af13ad053e0a78215039a034c07280e70c2a1ca4435890d0846261c3bf813513ae02d44ee820318f62f7c44341cd8e5221ac48681cd0396261c3bf85930672211a10ac21513ad108e4c48514842b053c10a884910720ebe04d8376842b277c08c890d0e52108c25e821510d617cc3bf4215842a250c4a589390bde0eba10ac86b0e520852211c14f121a21ac39480e501ce1d6c3ae8c8b03a21f3c68d85bb13c2289c28d877f0fce07cc28781350b3a1cd410386ba842b2434513851b0efe0fcc2c984d8829f211c21189e301ca243426286cd0e522fbc4358b150eba07445cd85bf029e2434394800105420ab433589e1160a261c3ef87e3169a277a0a7c9d7098a243463d89df02321b6c27e89cf13361b0c0cc84c5029e04e439d85a10429141e4ef863313a1108e072890d098a1b3406987290a0e2fbc43580010a9629d44f089610f021c2c4eb89cb084610ac156866b130e1dfc423847d0fbe1f8c533875d02762d3433889df00f22c1467a8aa31736121a4e5c4c5121a0c3440389cb10921d7253ac0e5121a1314366872910d60a8418382fd10921d744eb89cb85fa2124486854b098a31ec4ef81190db616ec0a789cb09fa273c553873b14ea1b0c2d048bd8f0222f25f7c0e5121a1314366835d00022fbc05289d697df109c17a830d13ad2d9e1a4885d07962d9c4f3424384aa113c12146f9898a1be45874bed9bd223cc6f543d787ce0f5a5edc0a112792a161868a8497a708dc0814ba390b21eb248ecce7123a32446894697851a1a5a5cac3fb111d2d3636d85bb19412cc636486bf03c128be10386db09a923a619d83f71b2922e64f1858712e223ec42f42c98b12161c4f18443059117162e28c18915722ac64d415593ca22e40aa88e88e2f1c5c6098c15145e1c5258ec84905ed2c1e2868a6695d3277c05a820909a90e2e61789db064e0e2c41b8c470f592b5e41c83389553118c22e88b49523236c4da847d09e617ea44cc5491402096c4da8898950b00e44e3405393ca0fdc02947db8d922a8c32747bf8a061f6a2fdc9e112ea1efa2e3c5c70bf529a652f8ae8911322243494a67908e2a42525c7150f591a0e3418a248f2b1e5448f41ff93ba07fc6514a1393ce0f9c684438999f20e245fc49b788c611746b049238a6e3252165c2cb182630545178ce888371b9c6fd4177883605da01bccf7006d221e1bb8ce510922a444f04517910e222448586930a2d24766978c28923734bc61549099a5e248a482cba3123923965d18d188b5b16b448e48e38b5a3462201cc6508050e2e632838a86af0d5c61f400b86ae002a04ec09d1879222604e8c3e910f02740054717969a1c5a165c2cb0e2d20661f483fb111d121e24389e2876b057c1da46958d2a279a238c47113cd1f3e6458ce48d9b039c6fb44bb81de12ea35ecc8b1b3d1ae62dd86cd0d7a1ae21b8c86d06e10f861f089e689db14c427647cd87f22e522a5c54b13c91e0e07b8d9a835f1e4c0d7415582aa27923bfcb1d13c9031606289d68eab034c3aa457590c215d23a9c83d1aad1a963bf86a48c5318a43c1471d81de242237cc14f19dd1a7e1578b591a351a560ad83491302286c4f245c190ba32c20bbc90b02ed15860f68dfe85e3381c6388695187e0bc44f58c2f0db1145e4f582f082ef15841784037806e02745a68904806f002c6178c3d1216145c48d8c7118de1b640538b4d120a352c6fd8be503da238c03989db0b821a7c0c486ff17b6279c4f18177006e368a373c2cb12091a9e3d48463196d1a7e4828d4b1bf626dc5f245c193ba311441b8c528af714344ca8bee87ff189406b85c10af60ffa34bc2350fe11a560058c3f1215190e3968a268acb171436d8564886f10dc58345c9971215b45c345799496387442b447187ce37f208cc11913ad117e4868b8086e3166458e414380b60dc208cc9e702320f7c05589e7093e0c340a1847102320d0c4ce85c908be278422182a1046e015224fc84910320dda22fc72d130e289c52f87e31bae29a20a1c0ab08e2117c24f80ab08e204642218119061a117c0a189e105422a14373449f82862782238c793035d050e42e814311ca2f0a22fc14313ce04641a1872d130e02ac37c8377179e34742e4884913c2289c52f87e31bae1a5c34f8bec86ef0c3417b4339824a2aa20a1c98710da190c08c814317a6279c07380d7068624343e785990b120ce456183ad110e0f7c1bb414390da04643968987015626bc353869f128631344868599093e2b0c30184bd03721bac424830d05ed04664f18b31128a11c439689871662250c0a18a5f144e04644d786950d3e1a9c4d589a51252))) (q (q (ReplayFast.packedGroup 6 0x2152439c4c502a52156152898b11e23582429c0f510e520fe04d89e507f216844ee8625008a346c1bb8849109e262c4b18a970f3a25441a48b671a7e34f40ab88c708a227846018c751555168640f89dd0b421cb457745a193ba2bdc413862513ca168436a89dc906b00f4132465f8cba197c3e947178a161f4a27dc4fb1115152e022854b07561c5a417c5371a8520562cd8bd08fff094c56d447b8a6e054c4ee872d107223ec47c86190fbe11ec5ae473b84421cec28186728fbf1b3c30c825311691f3e09d85d48f8b0d044bc47af9b0e27ea3cac1f50a391d9e11b81028ec3278c2808a01020626d46bb47558eba2a3c3b0458f82522d52225c12911310f765f4825686370f74225831b057511de1ef8476803b00742c7474382062e9a39aca2510a91ca66ba88568bfb2da45f6832d0bf91c765d18c80800b37a46f58a99077a001238bcc77062e227c12a46eb93c625d461089b5105d1b5e6368afe8d9b1c5c219457f8afe10721f6c03b07da08bc66046c39a02344c52141178d36331a08ac11702291aee4eb830d045a11122bfc67d003e1dea010cc5b0e3a316200fc021003e15fa34dc0eb01de300233ec0f501ee300200bc017003215fa337c6d7178626f2336c9e712c618cc4d7809f129e19644338b408cd72174705466799ee11e232bc8f114d518563198b3d1af90f864f383f906760f8219cc9890671181e66387f9063117f66f48deb16d22b9c479855e8be70c3423f8af4861f11f4387830e8bdf12ac44e45cf96e210722d5cb610e2a275c3d684d288ab26bc61343d787f20d3c1eb443988aa10e206cc0d905c9168e4ca850b0f290f5e0a583d6888711f43eb433d867a110a2d0c9e7137a0e5a2c9c9871821162e3fe8d4e8b0725943198781130e2adc2d989e3069226ea0d6cc47035904be24d812f0ce115c61498a848867222428b89eb086515564f189750e1629ba2a7c5551402096a2a5c045180d14064f18a010a0114f631989af163114561d7883714ed14064da89fa875f320c1d7425384a625fa221c2a108862dea00ac015195113f666e891a89f729c42268d8889eb029450f44038892225210bcaff042d0ebe6238c4f075e100a0eec1dd110913a66b782e71ae10dd642c838a80eb1d0c03a837488f333fc23c40bf93c60d0c1ef80be835b320c0d644d9990619ba0eec61f03b913464f28a5f1985133e445820d172512ee2a78b7088f3239448e442393ce2bd41a3899c87e72c0c59243af985e1eb21cbc9e7069e13d21c8c349191d0e364da838c867321746c043298b5637e43d742fd90c2168a169c9e1046e110c16942f38db62c3a131c60d1069085e6788814835b313c1c541938b7e058c0c989df135e13420c9c16313be1afc4ed418f86920cec6d6418593be14dc3ff416984c627720a7ccff11c504de0a68a4e824716ec66540e781560bd2072c195160902ee36d8199039a2f7465b4077817601dc62689e2817f278c4f08443060e348a03bc0e5069e109c05f814f017621ac39480e713c21e044c38077098a063a03bc2fd062601dc4da81851169039e0728343084e0bcc05f814f01ce258418382fd109206b2072c0e5017e085c05d40e785e6053c4f082a1060e064c17e40e585e604dc4ee814f0176000406980e501ce277c0b4815b03160d74091858919f226741ef8aed13c20a840c9830705f90bce0a781cb0e162784150830705fa212458a42179aaa26720c9c0bb017e21240c98c4d0359074668087c4835b21ac06980e70b96140c4da8a6e8327258c4ed418f909202fc09b89dd017621ac394819306ba055c0c78123035a16243ad81d1039633e4626858b0dde236c49386ea8327085c0a7819313ad085e4f080d301ce19f405d8c4d0e1602fc4da8b36839b24cc49d8c62817f243405f41ad87f634ea0c9c2a1000202f20c2c3fb000234ec4eb80bd084e291c487416993be056c68240bf817605a462681cb029e21ac05f83e9175e276a05fc001017e267421380bd13ad05a60a78729024a212445e89e1054228d209bc13701ce034c2744137817604dc4ef815b131221ac3948d1d0c4e06141ae8193121e33e441f81351136162456a89e105420c1c7028168830b04dc4ef8989029e1ca40008b85199a2784583413793121ca40d681191312053c05d886b0e52000467282a1060e333417e84fb0dae21246e981371a72055c0ae8bdb13ad04de48684bb0d3626943138571026e235446b8184835b278458341858a02157c336414f8e52034c07384cf029e2774577414f8176053c0c2815b165a277a0c2c14f125e20e458b87290e9202ec435818500020fec69d8d050c66276a0c2c125136a0fcc1a78ac713f6276a0a7c1ad130e1ca43a480e701a6133c05d8929135e053c4ef8d1d1436281c0ad818507f62b5a0d6cb1913b5053e4ef815b0b9e00041ae8b84817702ec4ef86db0232141c4ed40bd861a2bd205dc90d098a085c05d818d031602f44ee8a630b3a139a05dc72901761e040e8879d13c20bcc57d40bb908e06b410380e5121a073426286cd029e0d3c3948b150eba072c2738abf118622c452f8ac910a604e42df80bb1736333459b89e0842f053c1a7845d072227742ce8799042d0bce1838e04835b06b428788470a3506b648684c5187606b437184e6835b30ec0a7834f035a085e48684c510d6) (ReplayFast.packedGroup 6 0x21944338931178619bc65b899b0866187c0d481b90bde32e209ec11b01aa160c4f286330d7e286c0a3830d05ea02ac325411b989a04f406a8081023603642c386bf120225d42078c3718720424687413d81aa020408d872d098a03642c386bf012a211c4808975027624343ad8c4d081e0d0461c8271021226fa09dc4f30a06196c0bd8672823718cc06a89750b0e036405789e507f21fec18686bf0b76297409d811b02a504ee1ef836904c9046e38788f509d5035664789e1012a1afc2c380d901aa18cc4b189bb023619ac476885d0f361e643ce8955111608341a08337100e26ac4d288d511ae2d9425388490abe140c2fc86728237278431986bf13ca0fe450d8d3d079611540ae815708a202ac32540d5898a161c4b1813b01b21afc18680d510be08e408d85bb14ba09ac4f082a116ee09d413d89910495046e4b180d901aa161c09d885f0d7e343c0e5811b0c620ed208dc96301b203542c3813b10be343c0e58095108e1cb435f873f0d6228044ce814107f61d740fe89790e26046c1a08719027a04fc23a89cd04b60d2c0d0414192c626742c386bf14021ac439f88470e5a036442f8d3d0252175c46389790a0204240d4875d10c222cc12d814103a504ee4f082a1061a18cc63e82d281b30fa44ce40d5815e27844b182a10b0e1afc18689e507f218cc2dd87fb1a7e31f40948a0105a623dc27d86951282309a04dc8470ec5025606c8095013618cc55b8dbf13c9026e06c80951c2e05240a58975013602bc206830d00760f9c6df808104ce2794262872d0a960e4411d80d50eba1c8c3ad8777191e0d0c6988a390efa20343e140d590722c7204ac0d912ea02bc02280950b061e044f2813301aa04ec1a48ba7084229ac01f81688277036404a858313ca0fe431985870d7e25d46da8d3f02761c840a9413b812a18cc06c858313ca0fe41e5813b1a8a34fc6da86bf0b0e286c637899d1376026c0a383771ab621246c28ddb1bf21e047108cf70102342c4ba81291b8e2f9417687e9140225e42038ae71a4218843664153825228042a4825a828f1e0431989750cda26bc31140d581b2160c4f283f90f0218cc68d866d028d0256022830d01b202042c386bf12ea026c0a984c50e5a02545238d7308fe243467c826f01aa18c46db8b1d0eb6347420783b481ab0364040872d008a35cc48684c501360c3419c8b1d0eba291c67c85870d7e25d468e83cd081e065204ac0d902a61cb402285870d7e25d4057820f108e346c3be878702be0d6c37a835f131a098403d8095068201cc0378a7f0c9e035461b8b41191612dc34781b108ce06dc23187e70719057e319815301b2020468d899d1a3a1e1c39684c50d7e25d41eb815301b225d40408d1b1a3a161c4ce83e90f0e211c39684c50d7e057c09484cf10c22d0404f882312f21d8a1ebc90f032a1d521dacc37021230e219cc04501b202046b9890d148e1cb426286bf12ea1e1c3aa8d1d079a06561d887c482a7279442789e5069e0fe469f85bb118e1afc3198d1b072e17ac1da40d98c6603644f2815313c203644f28ce50a79054e33588ed0f3a346a06ccdbf13c2036409d815305460fe40228d650795054e4f0863301b204ec1fc81479a3636ac1e5413b82ba055c2278d1b0f2619b206cc39713c218cc35f834f07f2026c0af8bcf1a7e0ed42f588c6815f02bc04089dd015e1dac4f289dd0b2a02bc09d80d910e614dc055830d109e0bd209dc98b1095036605789dd01b2051c0a584c50e5a265418683d7072200ec1f3813b04ce08ec3be88390eaa1ddc268414781b227742cd85870d7e131439689950b2a02bc31281470b0e1afc4ba862510ba0fe41a785bb1a7e112a0a3c13b102a1df4234878715fa20e44fb8b1b0682027c5fc840681b327941eb85870d7e27941fc834f013602bc4ba89dd061a16ec69f88c70252214c06c89dd0d7e161c3c189c081b3346c58e878518062aaa057c9e10b2a27740a38339098a211c057882f02a602ac66640af828e27742cd85870d7e026c4f0859506720a8442384c50e5a265431280451a3616844fb80af1a7620845a0849d00021c3428782551aea37742268195082a1cfc69e865d07b102be4ee86250b2a027c0a38339098a27841508d1b1a3a026c56680450b0e0c24423872d132a27dc2f68bf906920d6c37a806d09f602bc4f0806d04c2011404d859513ba0ce418484c10d3a0c4406c89fc815f098404389f906221e4405745a190361c5c64544c18b2a277419c859b0b0e1afc423872d0c4a2ccc34f86bd0cbe220439f41478b2a27742d084c113ca051c4f044c18c2a13042998152828f0d3c4ee83f90b2a1afc3128d3d028e2b845e745a193c20c242ca89dd0136168450e8bcf054a18f22d0c9dd13ca168436a89dc8b432bdc35f8625076a189a2cac9dd107e21544ee883f0b2a14342d0872d108e1224262815301560cda42ac9e10ed516564ee88550b9904ee3968625156e131404d8995061a011468d8b1d0f0a0ab41558d73148e2434635875d0b2a33e45198a13027604ac2c38a7a90ab168441f885513ba189455b884f1a3521562d089e1013620fc42a866b0f3a28c242ac5a119ca278241fc9e50b42277441f8887107e2152443c9e110e60c344808975015614cc17a884f0cad21ce262815290ab27742d08873015614bc2998337179e)) (q (ReplayFast.packedGroup 6 0x62c50b42538056277c4f3815b072e2792086c8dd021a0e6a125c683146d0486090811d0ba908ee6b78c731ae1089e3938aca84472b2c6ac42218e5e1ad210bc7e30a81083e09587ce83fb18440f841cb9ade35c417082e714b1045e08b8862823725f442540a187f6091a015c9e70056278c0508633023626ea0d8c3df06f102860d889e7014200ac4f18633130e1e044b2896f137502864f3802b13c6278405082a30395028601589e713c6278451880a1039507764238a8b0b95072e2bc89ba837f055c1c041739b9a05ca0dcccf70b5906c601589e313ca279c19d89ba83531c9c53641a18a5635ec17541959af210ba0c8c8cd1bdd063e376896882f71bb46f14175968a25a20b9cb451bc505c66b48d7e82d3359c49641679ace35fa005c00b1215057e710897682bb388414541579c4220220a5c073090105263958256828f118c45541419522278209ec0eb10a5004e0098bda82770f7c243412f9816277a08dc343031d03ee65d89de81cf0a7c4c840d9949e279a06ac8e913cd02f61b889e4815f16fc70940a38c7213b204fc0f10f05025600680a2810f0a8c558408186760fe423b402b8056279a03fc5af125501be01e8804809f27bc6a74049877623d456c8216807f221430e81dc8057012406a803f010200aa01fc343067627943198ab68057131406a8049009e18cc55b89e506a60d444ba878108420d2453584a3012a211c48080af1b7e1afc2c3813b00de37944f2813307f22fe469c802b007e05c43d4406f95aa2eb41ac88fc809f01244ba80d506920d6c1ae834f13ca1314027814b1c2e28e403780d506920d3c4f28049009e1314423877d1c2e052c3968975061a00ec1f38a9704ce08ec4fb875d101a161c3bb87c71a5101be3968847061a00ec1f38af504ce08ec3c2875d0f7e021a027c0d5069e279439684c506b60d740528847009224044ba83490d7e161c186804f0b0e1afc06a834f13ca1cb42628095108e0124480897506921df43c385370682027c04a8049120203541a789e50f0e0d0429b877d061a161c35f84c506b60d74052884712ea0d2405783e911f223ec03783410a6e1cb43178c371b6e322c259813d058601fc537406f827602f4156819100de225c2878673037e154205ec34f13ca1cb41ad83490dea34e412e80350476095c133875d0aee021a04fc733025209c409e813b0c5e36da027caf50be623fc3c28a47083e10944d080350f7e027c1f48bf904ce08ec0ba8173009d027e428834104e1021e3bb872480ff00f4628404981aa0d2404a89e10612046c04f8087080201fc04a80d506b60d7405289e106120a8417c84c5010e13d405780490dea2634172850f0e0d01fe335863312c614f43cd87990f3a06bc4aa8807014226ac4d284c5152e21241a48341017a0fa46e08d3900fe09ec13640bd8b0e1afc47e858f11aa235c281855f0ce5027e08d89e1061203541a18363068a19ac29e879d0845021e043814b02361cb404a884713c2103401d83e71ada08ec262875d0b0e1ddc4b18db10a06059c26d40878236278418480d5010e0d0c1a283470cd6029429e879d05e9021e26286bf0236278418480870cd618cc29e879d15a2036432540878b0e1afc08d872d012a211c4f0830901aa0d24057835b06ba0d3c15080bd014a036407d808701ce1d2c5e0881b101a1d2461b84610292027c3aa8141089a25b44b8812f1206211c452813d133e0cb40a38256825f13ec446807304721de45078c8b073e0d042ba82fd031604a4346812e8283240c4238c7d10be222c422823911ae25cc452813d05b21b3c3ff832d028105263a58749186e0d6c2c389e106921bd44c6826100da0b9464584fb0a1e0bf4454891e81cf021c04a811b13c20a8406a835d06b602f407d8309014a03642c3872d108e0d24057875b0922039c12e8035013e18bc61b8b590e1a09ac3bb813d1116258a073c35b13c20d2437a898d00da0b9427d850f11b2236c45089cd01ce096a0a3c5090ab105063f7885a827b1cb442388a119f626d204fc0350b0e1afc4f0809f12e222e411c826b0eee1d8204fc5870d7e278404f888b09f622344b6807300e208e445f826b0d661a2c4ff409f908e236c39d8618810f02544f083090542036406a835b06ba029405e834f0b0e046c3968847069202bc1f488f911f604f43a58bc10e9230dc04f846104761d740a0803504d21dc43ef847b0316021a0a0c749069e0d6c42383490dea2634130847b19160d042ba873a827b03ec06c872d108e27844fb849117f2057469c898d00da0b94287867316ba088436785a913ea094c11c87d50fee0b6208dc9e101aa27941a78353181a18cc6d5811b009224f208dc9e101aa27941a78587012a0d24319896312aa26944d58dab181a0cec1a98351015e04cc1fc830908a2379412e815d006a268401882a517f2131c4db85b30dde23f46b5897d047209ac08d85870d7e1ddc5c9411b8236072c389874d08161d3a08dc8470136299439787d10446224c339832d193d039e0b387d481b314dc07340d5991e025406a8081108e342c67b8b710dce2f9406c82cb023638842c181470f0237e44dd89e51bb636141fc8a1b1a7a0f2c0ae8157027a113c6a281410f7e269c5434141918e1afc2c381291b8e25d457382271ab618cc35f8c63134a26ac63787810fd2) (ReplayFast.packedGroup 6 0x8dc0d8826d00c60f441c281548a7b14f44f3454992c6152229ec857173911ee09282530f260e9c4c3847b1b420d24502447b93ce094c630853d08f60d2467541258f260e9c4c385a713ba1674399890d10721cb42d18c8b1b6e049451e85f90cf51cce1d3825313ba133c4f189e70802056c309469b89262ed22fbc98b0b3514f64f3815b1be912866208667154216bc2508b6f002e1a6c29e815c874f279c4f283f90132056c0158045074e0f2c1a88a28831f2dbc524818e874f279c12989e502b627741d389e3067626ea1d3c98b0f262d9c2cd4297931619941d3415597ea2fcc14b81550bee1d520bacd0702e912862028b6f168e12840ae471b9a16108c66a8171080a1c6a395c6390f36254225ac0eb155612d22dbc8db0b6d1b5e68583751542007a28ac8591442342c3d685151882199c67386d70c691c962d68859075d1c760738b048e372dbc0c7471996da05ca350c6a115351c5e4c08bb10b2517061aa878112ca36442e085488d1f0d0c5cd467d8d1e095a2a8cc810cfd13061a4888e82eb104c0aecc8d02ea05721accd0b158a1ac216fc78f0f1a0b7a17ec8630dc9063e4b382fc82e705cc0c742fd82be2e5c2a88380803f108c5a3801f0cfa0bf20aec65f02ba0d620c7c3c5031e376429184c08dcb06541e244978dca125a383cb970e0d1c3663c83c48e0f2a041e2402193d6008237ccb6d07891bbe32f8156837f260c004418f831e06fa1e2cce112d6057c1c081570cbe19b41e28a7c809f342c6208aa10cce05a45b7896702be0e040ab865f191a013c5cb45518aa2055a376c74b0e922f520dfc15f0cbe06fa0c8cded078a06422a8cc8d0cbd0086333855100410f161e28dc880170d5c005404f9492059c6b78d7105d2358c400804e86d30da46b146cf89b20e2a337ca4902e21fa433745fb8bf627822b2c56504891b3652f8d8e8d8720e459c46b19a16195c67b8aa08cf3342c66a86788a83351c2a08b968bab311c2ea86788d5b2ed45c9820f0e891a7e66386208d3b16bc23c885903591a4e0e8858a8d1f143c24e463d8fd218f2211cd0b08450e7e685839e8d1714fc52d83308d0b278c4478db51a7e1eba341c01f0cfa36ba340ca7d0cda14841c083291bda064402488ca8cff07442c58d628cf333dc318467399ee18ba337cd47168d1646512825b0b2219fa202cd5b02d10da667b87ea81eb03ac07a4013880a08141b4400d801a004a336cdf30f7905766f8815c8cbf37c43de465d9b9e377a0afcdf902bd14866fc852082d324240b445af8b5e05a232ccd251249195e48489248c7b242449541bb990606ea318c7fd123518be3fe8d508c4333746a844fb948a275a268c4fb13b50cae310832a88ef1894268424388ee279a119c23304850a361468b4889230fdc248438d871a276a207c40f13cd005600880148c4f27ac0bb81b88c3f149447c88c68c3b1dcc340461992b625f44ac46158e36379a308c8590f5a012229ec53d172d18163be8bfc887f279c1ef8915087d01d603a89e28bf71c2c2fd45f392b625f44ab45ef93ce0f9c38d80d88bd71f243e5875a8baf279c19d89ba8bab216420e45cb8f3221942d945c1927e18e431b8bd50e161af22d4c07b16fd16865ea863a816f02dc708459b8c56353217dc4bf05f50dbe4b2862b06dd165e3a48c1e8b2b29cc2db825a8b0b262c315852a8a0308b428045838f3a1e4c19b40499bd237ac54c80488aef0cec5cd4575831a1e8a003c9dd188a20dc0034559935e0e422a8cc6d064d152e4b188f10919152642e8b9e8a5714ac4a645418fd2292229ec2cd149114c60be85970c0902d605a85b08a572a744a94501853e2e6227dc585157a1cfa27acc690919133e4b185c086fb37a446e837d0f7503d607a862b099d13b64ee85050d0a19da229c43d08a6270a268c9950b3a1b5435644cf8b3a1b8c39a44c18dba278a250c171172d10e621e8438878b0f146e3417199b605c208bcd07022e294a248c3fb19490cae26d832b0c99121e25084aa860f113c18382fe8353211c3cc81a8890319e44ee430186420c02032c7931316019223dc9e70802056c309428d87be08d4146826c88ef2c143094475843a27d2234c0b5064a16c2180c30105fd119e55584618a0615ba05ec0bd03b910965fb842486cf0d9c431413787ce04da22ac915089729cc51940219a1627ac620866719ce0c9c0108afe887f29cc4238a328867258432b442f908e1be2212cbe510b2292a211c6c31a9d1086486859d09cd107e4868abe882b1bec3d0888e881f05844cb440b898a14fc65b417b9b9e05ea1ecc885059a27145dc43d799ee0d9a1e6c17512d61b746ed43c58a462d8a08bc11705990ed63048ac10c010e7e5b68b6b05d2335c43143978b3a243426286e309cd0e463cf8658871b1a140bc865286df262c1b74379931630421b8c3570d250dbe3c0895286d30c8c1b74363892604a21afc073128d0d660ab838085f3142417c42fd99e21c72171cd6f1ae20b8c3f9885905f90d2e42c81a083f307ac0fc434193be061c6114339821e2e3a196c98b0e2d0cae2318aa485fb33c41e242bb887e0aea17cc53106550bae6838cc711910b9e196825a85c30a2424942d39142362a02bc79100ad0b0e397814685171a0433b427597122e1c08785690599094e01589e704ea19d4129427593be))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac23a438d8a0a0e343eb424b849628921fec721167d0fae281873109b50f062818ae6877f2e3c56743458b0e210426284df1446272460e853517aa2ed218acde91bd61cdc1cd83b9062a20ea161c9e707ee103c2c389650b7e16e41f58db50c7213bc1a889471b6505de37185b702ed0a366f58de907820efc06a89e513ce0f7c2df8cf50c260d1c1a2836107fa1bdc3f882c30ba5071e1fe83f1038e0a32232c34910ba1c444f243358cfe020a0cecaab04b6067419a441b94de155411c8257061a32245674401959e095a1b9ce1b04ad07d64f1858712ca1c3c39c8d6b14de20640fa875481ff210426289e10f122594103820301fe0f840b6c867094903de4f1875f0eb605bc39782c70f760e6459a86b3078e3274537404d93c213cc0b68653105620b44058691094a14940c186a28097279442084c515561a8c0b7858d0306096c5d0800317e6118c39782c707520134025837281e303c407b8217143219c449b84a8845f058c1ef8093000208bc12b830d106a2b3a1fcc70f0e721e54537410383022b9c08143eb8b7e16f45d543e1908213140a281f91b4a17ec565432995fe1c1a0c8c9e112ca246446e84f30fce302401c82930de637420bdc17b0cba25ac336852107020644194427d9ba6279c0f6803b17ae30d41f0803b001e09f46b643e1888e1bd2023c047001d0c3e6e985870d7e16ec4f0897517ae0f8c463812914ba0c3a1e8ce0f04ad0c766dc884d0ce2076406c430f861e2aaa15dc31d07d60aea1d3c83919090dd6306863e8063311c5fb8be5006233a41ba40ff83f22074407405981fe01621c3cc2f070e136202cc039052601621c2c20713590d066178424859700545f282ed1bf621645fb871503590ad662382b4851b135c6368cbf062a0a32161c28f14b10ad66178a2084a725ac34042218d7e18cc3c9898b13b214e43d3421593c637242918094840327745088a61042907e64208d0c82cf36740b341e796de29245cb83c510b22db43d6855081e7277450886e281df03dc07980ef0dc616420d5c5a104ad069e3718ab883472dc45fb81ad058a262c2868553170e28b42b48a50832f13f4341863082ef23ac12d41758da2149a0b3c19703c1056e41e8ca10a0616d424e87ed02fa1fd4292856f0c06166456541339b8613a45e64115968e1a0c34940818356069c1108ad280af167431586e30af620f427384b9052d011631586e30af620f44758296808318ac103820300ae15ec286883d1596010414b403188362fdc5f2885919d2334200ac02b04a6279c0ad801513c2259405388e102ee279c04089dd0056056c0538a17031208040f186c904a623840fc801513c22594186869502ea1e045518947049e25445da807308c6011412989e701022774015815b014e1a54470801513c225945de81750f022544231820103c6251c03986c915462ed4127830d02ce205c411854913ca0e141fc8133074e03645fc800f00622e446028c17098e013410782c30ec5011663d8377156e27941c283f902660e9c50d835117f201140188b910562305c0268569011a045415a41778f02188a0bac25313ce00ac0ad80a70d2a238400a89e113c6175c2c989e482cf279c04089dd0056056c053820103c61b245de88e1002a27844b28401170628145fc89e306922ebc6b58aa30afa1c2c51181528207292404ecb97012b2dbc0ae408184a618ac00a89e113ce056c0408b6706f1020e0b381748103094c315801513c2279c0ad89e307be02044f284650b25008e2d18355091500564f3815b04a600ac638801516e21b9c08189e51bb60fe40118d850612029c47083d112c6079c4ee8c4702662ef42e9834117ca30bc3648aa3128e0b2c04e8177176a1b645108a31127a184c5038bf913d60a946ad80311b8e0d245d7895111fa08e43dc84630346351c6008cf7006a025401085ad04d6342c2d7808316de07041938aa109422d1c33789191ac62e5c17486f883cf0f4401180a713ce040c4f283f904a628c450382a503cd0f464f189e7020602044f240238206279400a89e702b6094c01580a711c2008c5de83e1157627744f182070f2620f44c5850d031e209c272402384a600ac05389e702b6238408189e507f202041e585130d2a2fe44f1835111fa35ac1d189630b0e008c4f3810313ca056c12980810d2a00ac05388e113c6258c4c5848c804727742e988d10d92003c04a8bb503462d9401185f10d590e9e4f383f907960d44696438593ca279c1fc815b0996279a0c7c7930b09040e4f3815b04a600ac33a83850cea040c0c789e2870b029c50b834111c206245188bc9127a0a94424825d130e146c284848b12a2258c1c289e28747206c41189b0870b279c2bc89ba820719d44f3802b046e0f7c08189e702b60e8c696420996e221642d541e7869217da0c7c25312c61e4c4f3854918c236420c3cd0b158a199c38d85af05c6063a0aacd0702b904963c985a306aa36ea031c5871a3e348466f83190eea1a6a00ac09913ce056c015806315d200540c380451279005603189dd13ce094c4c58099002a01142c18e111b261a542cd89e280c70e9c4f3815b04a6261c3c9847b0d86243441c872d162e018c1d38253024a1e4c4c3820913ce056c0158c6103ce0624022853d0d2a33aa031cda11b760d2442e863913c634ac4dc830907be) (q (ReplayFast.packedGroup 6 0x83c48b815d19b6341a00cc145155a193a00bc9e713ca103c4f08c71002a2fdc4ee80a70ac22f94176885917fe0dc44f58d0b19ee31046a382b50042145c0dc8b7100622a8420286370c72322c0c687930b0e0c246ed8c471b6a17b40b1844f060e356c000822316c20d6c51d842302e2358c20980250032006c00b8a55198e10c4617834b0789009627485508003278418480a700021c9c582806d00ce35d416c850f011202b427c8bcd0ff226b45b2401f93ce1e4c4f280851366223c1fd805513c6258c4a9898512fa26c4433839113ba278406c8d5b02c2058c41c8dc718e2029c2b08be505da00545fb885917fe145c1b889eb0372342c1848d471bb60ad46238cf7004216bc1c78087160a08cc61780e7045a1cbc1c187f1004a2fcc6f481c1059a0c9c0418aa10e2a007a1c7c3fb0f2626cc00a85bf1072161c18484c515962a9c16d803d071e322c13080a3160a039c116872f0fe20fac3aa86c713fd0e3e2c3803d068a13141fd883916be275441489c90e42086467188fb0769007e00f8d6285b70c240538cc104ce08b4582826100d6111c64586c916be2ed4359408593ca27844ee8393010e351c63889dd13ce029c2b08be505da00545fb885917fe145c1b889eb037227844f280d91ab60ad467b80210b5e18dc31c8c8b031a05840b185bf10721e4c02a8dc713c60c246ed8c4716e2131467482db0692219449a88f1111e088c56583fd195a0fec1f783f5156a28ec4e48b61007a081c133808508b226b414e877b039630bc2c083d70dae232404142db802a131431b8639191603642df88390f26278c4f082db0be626141c78b5f1b4e2a9c5ea8acb195a00f46608e03047223ec5d7439393ce03640b18b05174e0004073888f17aa1cbc1fd8caa871f18dc31c8c8b13ce03640b189e102c2113c2df883906120fec483888f174e01ac03680670a1e07fc01e8acf17aa1af43938511047214743f882d90ff21aca0ffc6370c72322c41c89e3198208e45d788e711f62b2c544856f018a15b4671405593ce27841848d471bb6279400a89dd014e15845fb8be505da21645ff82b518e20f7c11b831b0a460cec19e80d9111e058c0b083ef07ea113c1838d5b0f26152402a8087060230c45ad80e7064e1cbc1c78393070606c44a9897d130a07fc4ee89e113ca279c1ef80d90f260cf405385610a920cec447816300aa021c61880e7070606c44a9898512fa253c6a38c7117ca0bb400a8bf710b22ffc28b837113d606e46ad82b506360fbc1fa8161089e0c045ad83270cce16bc6178cf51bb6311c43b84251902108c0b88d630b0e279c1ef8d0b13c20c246a38cf716262efc08b803d14ba1e5c1e283450d8e1b146698195197233220ffcdc9074a13742c482ed10b22ffc28b837113d606e433385af1092279c48a8d0b19ee2efc1088aa117e60b340418d63168e348466f877509261cfc07481fe80ab27744f380a70ac227944f0854907be03640b18161060e21246178d5b089e0cec44783f507de005467a833d0a460c6c6388be505da2fdc42c8bff0a2e0dc44f581b90612351c6ed82b5188e2dc467480310f5a199c2d7805508ce00541ef8915061208dc2628d831b4e1e4c433852b10ee2b2c4be8985076a257a233cdc908cd01563c9833b13c208dc1ef83091b7a26c402a4551859a020a233cd0b188e27744f38cf7177e084436b808b02e2358c5ad84131902045c0ae43b58b0e00f452e83b5068a176c36382e708cd15264f383df067633d448a83090c6e18e464584c51b4e2f545658b13007a32b2251c4a30d7e161c34445418d7e161c64c887714b914f65558ca10d46149e10386708a4b12ac33442e78abe0b9a290cc2f086d144e24985dc86b72f946178208849308e4000835b17e209243a986cd1446095c30685059896088a17cc2f915d912be315898b09da1b8c41e8d5d095d13ee6208aa101390dfe5b88031188e21645f28bf703a22d8420e409999ee00c4623885917ca2fdc0e88b610839016604c805885f718ac4c5883d0a9614d417d407180e2233c06686c9163d0c566f4831506fe00e41be41fd98da32fc59581c080b301640fe8ca688c317f42308ae6878317f4274856f00060f0204ecd5b09fa19bc202809c89d3237448b80710c1a176c0f884fa894305742a084a087772a845628405094237a46f58a9907760ef447a80b119e2079a1eecb0508b6174c12e86c907b913960f08b3108a62de42718cf309b301cc01e80c4875b1b244f185870d120eb226bc85d116227ea1d6cbaf13c6258c56a87b917aa251a065c9e306760054539831b0b2a096c1d68a61112a112467980ca80132614489800889a3262c41c87930e420ff41968c8a89970d242c38aab0bb620644378594898f01cc27d43eb8b0e138c5808b0b10321aba1a2c8f90c1e176a113c4c510720fac11381f8817b13142c38bb512c615cc1a287490e9602f42dc8a231596131a05ec4c5107202f44f3834f1736129205ec0bd13c90d164f38d0f13ca0d3c1a244c78a122d72252c9e7069e036467c851f12f217745f1875c88f70fa42c3896310ca1c9c38489fb0a3a083c5c9440392f217745f1809a873f108c0b88d63172e084c1e28b6d1ade35c43fc8cf7073d0d1626289631072279c2f6851f13aa2ad41a284d10e4204fc09c43a593c60e9420187a08457) (ReplayFast.packedGroup 6 0x542628941128a24cc4ee89e508ba279c1a7818b13c6161c4b18823102e209c40f80a7017a01541fe80cf040e26b405640cf898a2abc58789c915560f5440c89fb0bb6049c0ce40ad93ce278c2c3896313ba2ed4555868507f601e407b40a380e627f204dcd6302e2007c1718082810b358c623801f010609d420e40558a3e28bc4e4401f9ac6104c685808302ba35bc6b882e90c0e10c200bcdeb0782118443e88e70445000602a89e713c227944ee80a7002e062c150834f14062acc2298441000205641808414800327844f3834f0542062c559844108a6029c50187930ac2278c2c38015098a007c26289e113ce0d3c150818b156611040538acd08a6280c18489490c6e18e449d8c8b01ba02144f380a70ac20fa45d782391ad6278c4b189fb07b618dc31c8c8b098a278456687930b0e0c2404d84df0002147a04dc9e7014e15841f48baf04720f6c31b86391916280c41c879313c6161c4b18bd515962b3c01e826b01161e845e689ad03ca1a1428181650fae05e43ed4085911e0e4c1fd87a100da369c04683bf17a9007e05e801f07b60fa400a84c513c20d3c150818b1566110422988390f26278c0538561025a0214432874908f6137c30c8913021d02161f489e1069e0a840c58ab30882114c41c8793014e15844f1858712c60c245658085126e026c4068c8b0e8e14240518a890296081c4fe89ad0ada1774422841081370f6c1f484c513c6161c4b180a707fa006c36489ad040e08145578c251556042c06740858f26278c4b1808512b1007e06c888f07f60fbc1fa87a1154e0a2400f80d101ae04b43d388f911f6138200fc4c51b4e20e4053830b05b608b401e8b0504c2322c200401793ba279c04d8c2f014e27846ad89e502b21e4c02a89e312c6005c4a9898512fa26c443389b3003e0f6c1f485610b0e371c6388be505da00545fb885917fe145c1b889eb03720c246a38ddb056a311c67b80210b5e02b42df85d30d92251c0e584e3176a01cc38a803d018a1b5c07e8d631232020a056c9dd13ce278405640bd898a062c2df80dd166202f43bc412d93c6161c4b180d101ae219c38287a70c3235ac4c2810f0252153a087c9ad040e2f344e782e0821700f42ed401b898a006c4f140dd9a82369c51140ad8406029c0ef808713c60e441f488390612158456580dd13c60e4456583e91072241c28f8163160a0c1c07380e30e5e02b46458509029627f206ec10b191614240a589fd01ba038c0078306821713145af875b12f21cbc36480e7160a078a056c8290a3a086424989788137351c638801517ee27744f380a70ac22f94176885917fe0dc44f58b710062199c6858ac519d201544f18793002e26c443383911596258c4a9898512fa27944d9801f07d220e42c38dc70a2e06e44f083091bb60ad46238cf71542101404285bf1b6a288c2e983f50a12028c3a3814b0d9207ac11d8b6109c630bc21284d3007a049c36b80c515ce05c4085841300c60bac0ae4085898a1e4c4d983e91072029c2b089e30b0e258c0428acb0f2626cc1f4883913c6258c4f08309014e15840b18161089e009404d8c8b04c214243a3814b160a08cc4fe80e7045a042c2b4810f0e5e0b6412c84f905021a3204dc015098a029c5af875b13921cbc1038991012626b44bc40858ba6147c3648a57025225e45da825b0ea21d72012cacb130a25f41f488390f26278c2c38907004a322c3ac85090e8e2a2427c821f0bd2144a012c16102c62b2c262898512fa0fa441c879313c6161c4b18829004a241c01e8a5d0bb609442f48c96804b009435d86c9003500960b18161089e131441c8587061209ac0128907098a08643b68493065e17742f48138804b026c39787d113222a2422285e903e1006e5da8402802f18dc31c8c8b13ba279c053818d1406007c1ed83e507d220e42b0805513c6161c4f0830913ca005c07d808702b2077c10185bf02c60f241e38b05089e26b4073822d06022974197872f04d627cc5468457025a0edc1d0401798e200545fb89dd13ce029c2b08be505da21645ff837113d6342c67b8c411a8e0ad401086370c72322c0c6801f07d220e402a89e30b0e371c28b81b913c20c246ed8c4716e2131467480311542101401286370c72322c4f3801f07b60f941f488390f262774053856100aa278c2c3896313c227941fd840f00360d2443280af126a23c4565825d159e2b7401e83fd002e08e435d8bfb0d9207c45b285e9044d005e00a87930c6e18e4645883913ba27844f289e707f60ff46ad840f089e029c2b0822318e22fdc5f282ed10b22ffc1b889eb1a1633dc6208d47056a008428b81b916e200c4550840513c6161c4b18dc70612376c00b8deb09d61c4c2398833010a1cbc3ab89911a4211145a386c91ac60f6404140858d9a1f7428e832f043a1b1c41840259b4e36dc5ea8a231596088c397872104ba2b3c4e48207145e07940b083c9185e07c422789911ab61b5c5558b051ac6140c0368025067215ba00dc9e713c231c400a8bf713ba029c2b08be505da21645ff837113d6342c67b8c411a8e0ad4010851703722dc40188aa1080a33a426286370c72322c0c683db07ca0fa441c89e30b0e258c6e383091bb6311c4fd8d6b175e08e400b83c909aa2cc45178133185e138c36b803d02e209ac209801916ca288c393851d053a))) (q (q (ReplayFast.packedGroup 6 0x2b1455086670c7a371c29a85bf0e9612cc567803d0fd22b7441680511056161c262830d12ca279404b89e713ba029c6ed80010f12210467b80171a8a31c42b08be505da00545fb885917fe145c1b889eb0372342c5b88031158a2a84333863d0a6a16fc3a584b3159e00f43f48add105a01441f2806681632dc46238b470afe162a031c2b714b1014600a8c7113ba279c053856116e200c45fb8be505da21645ff837113d6199c674830d1a160ad4623818d039e14ac617805112fa261436b820900c611846218cc7082623240aa40979982223c133823907f62ad427589c9012e1dd468b820719c6096c4d68af280cf27744f380a714060004416882b0fd200543a58acf007a15845b08535096631c45f282ed17ee21645ff851706e227ac0dc8d0b16e200c45628cf71542005c6a286670c7a0c343c48ddb13ca356c524801903ca0144064820501fe0c640868b470109006636481f1065e183c30584e1196d005e4f3830d000227944ee80a70ac2005c0c582a1067a0d3c1648b7b1406114c56689e305a20b3c220802500ce02c405389e713ba15844f2801705420d3c0c58a0308a60cf44f1800116f60b3c220802500ce0b44566830d0b7e27f404680bd179a00641d681e4816313dc5988bcd09c602345c7406787d234fc025c3f5061500964f383db07de223a00bc015098a21044f3830d00021e244f289dd014e012c4ee89e5000200944d1882313ce029c2b08587002a1314420830d002e0cec1ef85491626084448a8cf50c5a00f45538b5f068a2b3c3b884e10a95005e000859713ba27940128823104e279c05385610b0e21044b280150162371c000859713ba279401289a91346208c41389e70b0e21044b285bf02c6058422780d300021fa46858c71002a2fdc4ee89e7014e15845f282ed10b22ffc1b889eb16e200c45628517037233dc55089e51ab6195c2df80251352268c4118811104e161c6748841061a1e244b28ddb188e03440618acf002e2d8401e806707d2330411c822d185e1f1c58287ad041201ac0cb831914921a7c04240678b7e0c340338351015d019e0b18161089e16fc0538b05088a01b403386c913fa143c19782170259034e1b98bd510ce2e84382863b07f225f40698351098a039c39782470a3a17d409c40d3960a019c287856f05ce23e409940b18ba6036436483e917d2138c1d68a23095a006c0c6893f145e0fe44fd81f90339012e4f1831b06760f7c11b85490ece08445cd891519ea223c0b0844f060e022c6c1862d074a07ac0fb8a03012608c439787bf009636da057c30d014e039c116872f04d61efc28e876d0d662aac0f88b42804b1e240b689e70b2e0dcc2de874b159e00f44af878902da165c1b98acb15ba1edc3a5801513ce029c2b085bd0b0e2104012816102c6113c2df858710820c343c489650e962b3c0838829007a1ecc00c834913660f245d388910be62ebc0368067044a143c0ff40258ba6036436483e90aea1ed41a48054803300542df874b159e041c420878910521edc416882b007a12b40b08163098a2594053801907d223e440c85d108b22a9c35187db09c2066c65b40198b7e1d2c567810710821e2441487a50f6e20b4415803d01a603442c3830d12ca1ed400c822d04ca16fc262884101ce1cbc123864d126a009200cc16102c6113c2df8b05088a019c0f887db0a1e0594208400193ce00044f283f7081e27844ee814b0032011c5ba401993ba000400c88230f261bb407e401993c2351c0008b71015e27740b8882713ce029c2b089e511be278c2c383f7003213144f389e511be278c4f0850107ee103c053856102c62c14227830701260984033827b1406143c0588b5d01ee0f24103870504d226b42f0810a8033174c51583cb0d9204a41a4832f003235ac5da825a82e327740008793003203f20a5c01313ce029c0c582a11482280c2298d35159904ce4f18309014e16fc0b18b05089e0984036806711e206ac4fe850f1ad604b62b1856e824f1b1c69b410b807a2c02057c01518e227744f380a70ac200c45fb8be505da21645ff837113d633dc23c8d5b0a2e2414674869d13ca237c4f185871b8e0fdc00983091bb6311c2df80af0ba628ac06c86c903de07ac5d7823b09c630bc11c803d0f5a2be41358da903820a3c640839b066903f64f389e511be278c4b189e10a02029c4d986470162058c0498a02803313144f089e7107a029c4f288df13c6161c4b183f7081e063431b8639140602c41a480f70ba628ac5178b3103e235ac00c8aaa81ef0d24053816307920c1c13d87f104d208e401e8acf0d7902c64f089e513ce14041fb840f0026029c6e5871102c62c141f283db089e0c1c036831f050627cc02980b301520b52000c9e513ba02c40008823102e13144f3833b13c20c6c05383df046e2e6c48a888f02c605843ad83ef07ea113c183872f01ce2c14049806d1aea280c2948449011227ca058c00113c227944ee89e7014e1584058818b05420d3c5bd8a0308a6110405e8159060227cc3d083db111d02c64ee89e7185e029c6ad856118e22f94176801517ee21645ff851706e227ac0dc8d47056a02c44f380a70ac22f9400a8bf70e2902c61c586670b5e33dc6e389e31a16351c4f08ddb13ca311c36b81711ac6104c04d8de91bd62a6430883bd0862218c05886e4817b) (ReplayFast.packedGroup 6 0x311c00a842519ee05641868d0b12ca31c406880c30a6a12cc567822f147600f45018ae51902271c5e381ef198e0f7414d807b08ae017c5bf89f10e3d006e1b98bd501ae05b42a58811134626a44be8066803331c44ee89e7014e15845f282ed002a2fdc42c8bff0a2e0dc44f581b91a1633dc62082b50e2a0e2c5508c2f188e10940cb863d098a1fa44f28dc700a2279c1f48dc713ba029c2b0858712ca006c63889dd13ce029c2b08be505da00545fb885917fe145c1b889eb0372342c67b8c41056a1c541c58aa1185e311c21281970c7a1fa44f281591bb6356c00c89e7061a356c1e4816307b60f941f48c7113ba029c2b08be505da00545fb885917fe145c1b889eb0372342c67b8c41056a1c541c58aa1185e311c21281970c7a161c0ef8087089e2c1418080af16b600e412f8c8109d2347c6638673013500666a280188037174c5d886c90035014606c81631ab601446a28087160a2e9c07380a1111d01364f18dc90a460cec1ef8b9b122a223c6d3806310461d2c667837317aa060c4a987cd0d462e044c2854d0c12085c23e8aab09b60134397804a80c7279c6ad8015098a1fa44ee8c2f18e2029c2b08be505da2fdc42c8bff0a2e0dc44f581b9056a311c3ad872f00963514010807f0106358c38a86d680ab1d2460f89e280a3311c00c404b810e1c7200fc5970f12208c3a5816d06e5006636b8c430826342c6ed89e51ac6020c683861105f9005e6858c71002a2fdc4ee89e7014e15845f282ed10b22ffc1b889eb16e200c4562830d0a2e06e40008ddb13ca311c67b8aa1002e3514333863d0032278c6e4833b07be2e6c012888f02c605841fa801f031611fc15d8b4b14060bfc4f9829b06160444617808b01122d1c11a8d5b150a35bc6218d6316c208240e081170095007e4ee89e7014e158400080150032278c00b8d4518e22f941768bf710b22ffc28b837113d606e46858b7100622b1467b8aa10cce18f46e489e50a461fa46748ddb056a311c61786d70412310c6ad801e8097104c0d0842d02f5006600b89e7000225944f289dd014e158400a858700aa279402889dd0316279c0b1816108fe11741a78b7b014e280c02580190ac2161c00b800100c6209c411808c80c7279c2cb837310ce005426281f50b7e1c1409a8bd50c76035c2c38841061a1e244b280a70f4e18644c2808500c62094406888f012e049c1fd88f9154e150c27082e7095608e442d877104d902164c28135002a16fc2c384c51082279c186878912ca279405381f500c6223c1fd8ab5154e17ac05e8813024e021205ec7891052352404b40558ba6036436483df07d22fa4056812900aa0d241a789fb175a2e4c5b2818d01fe135202ac58713ce03641ef83e912ca2fa405683cb0b0e25945f483e9098a210402a858712ca18dc43381f502a501566458aed156a14d402a8978815b16f42dc8aec80ab063402a406793fe099c3f8803d04720d1423a86448097279c1a78025014e0aec61983df08760db4025406393ca00942df84c512ca279c1f283c713f60e641d0872f07721efc08786848033279c4f28051069e029c0b1816108fe27745bd85bf0ac2161c00088410f121d2c29a8acf007a0dac0468829002a16fc3a58acf007a14d44f389e500a20d3c01289dd02c6058423f818b098a21041868001014e20ac4168063105a20ac00a85bf0e962b3c01e89dd014e158429a84b3061a0bfc3c483e907ca00640334063911e099c1fd83f5156a1dd414c89c9040e338c03181e4811b27744f2845d13ce0d3c0c580150b7e13144208965014e25144a081f5019e0e140564067898a210406481e5011a081c5e689cf13922c3c15b89130ad61212028c9e7002e00044f289dd00a20cec1ef8025122a223c1fa8067002a131405385bf07be24545538841061a0344061874b0a6a08bc5678b5f139200f410386e904ce07944d6829914b20adc4ff89a30b85019e2df84c510821e244b2859706e62f544338ba10e0a18ec0b683a312fa26144d18b5f0eb60754033405193ce00044ee80a70ac2005c02889e702c600542df8587098a2104186878912ca27942cb837317aa219c5d087050c7605b41d183f908c625f44c288271346019c1a883c90126025c47c82e7192e149c2b740978b0e2ebc11c8265007a0ed42f285da80cf20444138463002a16fc262884113ce2794033888f07aa2ad455385eb010b27fc64e8c6680cf04d42628841078e27ec1cc83a111de1cbc173875b0bea325a028c01517ee31c44ee89e7014e15845f2885919ee2dc40188d0b1542005c6a28b61016216fc3a585350966371c00082ed17fe145c1b889eb03722b14333863d1082376c3f48051134626a42308c431ab60212028c0150b7e1d2c567803d13ce14d425980d10b0e005c42080010f1225944f28add105620b40288349079217cc1fc8cc104722ebc44888f919c60f840ce40519bb600043c4884119ee005c6a28c7113ba279c053856117ca0bb400a8bf710b22ffc28b837113d606e46858b7100622b1455086670c7a371c29a85bf0e9612cc567803d0fd22b74416805110560c344f2802500ce0fa447c88191a7e17441338b5f13920fd403c829919c6018c0f240679bb600043c4884119ee005c6a28c7113ba279c053856117ca0bb400a8bf710b22ffc28b837113d606e46858b710062)) (q (ReplayFast.packedGroup 6 0xbb442c8bff06e227ac5b8803119ee053c6238ce90002261c42e8963196a006461787ad09aa08140098a030b0e210c28b8905107a1e4c4f08d4719ce356c2d7801f05422b3401c80a713c20a84566831f16620c342d383e902761bec2718c2d0472092421c843d007a0d746ba804d04d500e614283ce803f279c6ad8cf7130e21744b18cb5014e13541028a2f0ba6005c6ec8a030dba0c3441e879318e2364441389a31352007c4f38d5b19ee161c1868c71027627ec11d823919b22be40758038803f0f3c58883f103fa072c00f4053815a09c2026c27916a10066000885d0f26261c4ee8013002e029c4f3830d18be05840b185bf12c632d4501883d0ac200641ef8059150e017c1a1847f00aa0bfa00cc00110ba1e4c4c389dd0026005c05389e7061a317c0b081630b7e258c65a85610b0e20f42d38063000221743c98987002a27740098017014e279c1868c5f02c2058c2df8963196a280c41e85a7089e0c1c18f832300ce2a1c5558019009a014c37a82e50a1e126424d849d0f560dcc59b84bf05a622b430040678026029c4f3816102c60c1c191831f089e000442e8793130e00544ee8017061a317c2df8963196a280c41e85a71a8e019c02680530dea105c130806d05ca0b5c6ba850f0472126c24e87d3147229bc12b88a3115a12d43464067802a2fdc4ee89e7014e15845f282ed10b22ffc009830d1ab633dc638851706e227ac5b88031120a33a434e814f1086339c0b08163060e0c8c6e3800110ba1e4c4c3801718be16fc6ec8963196a1b742d3872b1b22208c03389630f26000442e8987002a2fdc4ee89e7014e15845f282ed10b22ffc0098d5b18e2145c1b889eb16e200c44828ce90d3a053c4218ce702c2058c18383231b8e005c62f8dd9196a280c36e83e9047630b40418ced16c2358c04c80b080cf2c443bd8099168e010c6b182910526020c0e582cd03ca081c475406393c22a1c555801908fe0bfc03183e900aa1bd41308067014e005425f846f040e26b458081b3021226d420d406784ae1a9424e870b101a143c27f889680c70be448888510186141202fc85d12c620f44f389870f26169c380872b10461a94111837315262b3c2488c8906ca223a02cc9e707be05840b1830d014e278418d82370422113c1838ba9051e09dc19189f3111e11243944055802a2aac18680a7111e243413b8ca104ce081c01e89ad1601014e4f3888f08720fc452c8c1b13e501361e484390df5010e3f88267047200f45678148802f010c4f388df0b0e21744b1883d130e1e4c00a85a70b7e005c4f0846b150e2aac00c8a4109ae27ec45386a28087279c4c3885d12c632d441e8793014e192406c8a2f1b2227ec41389a3135222bc2ab8cd880331c0439588230d4a088c37589b507d2106a00bc0a713ce058c2df83f7081e261c42e8cb5107a1e4c0a5844f0a023644582882713463774287849b0fa615bc46088c5043e05f420886a2802700042d386c31a1e1d240ee40018032005c4f289dd13ce029c023805306a2116c00087e918e200545fb89dd13ce029c2b08be505da21645ff837113d6145c67b85ad002e006419289e507ee103c023830711be278c1658d4508f201fc6818d5b08fe0b0c6e3830d185e080c0098ddb188e0d441e48ba7012601ec5018ae5135a010c0f78315010610946b180390d2618346408b0118da32fc026405380021fa4638801517ee27744f380a70ac22f94176885917fe0dc44f5851719ee16b400b8019064a27941fb840f008e0c1c46f89e30596351423c807f1a06356c2c3847f0586371c1868c2f0406004c6ed8c470e220f8c1f28059084a00e430681290bb607c44d6803d095a0ccc0c6809301921de42a58101100501462278b2e809b00f421a4039838a245c00fcc810669006641e8017000227944ee88df0032279c053856113c6161c16183f712ca174c6e58a2b0d9207c41a48bad02a62aac56a863716a62b2c0b2401b96c2107200cc9e7002e356c0b189e511be278c00089dd00320c344f389e507ee103c00980a703160d3c22e8a410dbe11fc501802507ca0bfc18f828313e602a40294019803e277400080170036279c0b180a713ca237c4f1858705860c341fb840f0026259418385010296113c18f8283160a024c035806d140601342808b0504c2029c0b18307050609ec2c383f712ca0d241e480f709522e8413487f1026a00e400c404d8e220f8c02983e50df60ecc05480b309d608e416e401b93ce279400b88df1b8e00043f48c7113ba029c2b08be505da00545fb885917fe145c1b889eb16e200c44828cf71a8a11e403f8a490826278c3c48ddb188e30bc5b082090d26358c6838083078a00140c88195197e0d9a00cc239028e224200bc9e70002279400b85bf0b7a16e406c837307be015200bc9e5002e00644f389dd014e077c0ac830d03160d3c22e8b7d195e00940b1847f0dbe0bfc19080e900d22dfa00cc015098a20e467b89dd13ce00043c489651bb601340008c7113ba279c053856117ca0bb400a8bf710b22ffc28b837113d606e46858cf718820ad400b85970e2a0e2c5508c2f188e10940cb863d0b0e131441c87e9061a1e244b28ddb13ca007c00c833b07be2e6c447891513aa2ad45538d5b0e5e0754524804b1a8a1b5c6b18d070f2e0f140ca8863003627740538561185e) (ReplayFast.packedGroup 6 0x279c4c089650e5600bc2b386130c360f7c5cd8dd904ee0254370826c805f25944f18dc70dba161c04a80530712376200fcc7113ba279c053856117ca0bb400a8bf710b22ffc28b837113d6000400d846916e200c448280210026007c6ec800d143e30bc6c28c4719ee210c0a7802713c6371c36e809d04120742013c02713cd00864f3801b014e277400985d3185e1b240008d8518e200545fb856117ca0bb442c8bff06e227ac15a8517188e27946ed83f70c92159c6e58bf913c6371c1a485871ad61c541c58905003e27846a282c3065e04a467b8181147611e403f8d5b03cd007e4f383f717f2029c2b085d30d92159c4f1858709c600f46e58349175e08e420783090b621e2c07c802e8037005400d890d13ba279c05385610b4e31c45f282ed17ee21645ff851706e227ac0dc8013185e00046c282b519ee31ec1bb8d5b0f3a21244c3872d0c86297c010801b13ce0004053898706ee212463d879d0e5a297c3218d5b002626041868cf713ba30bc6c28561002a02dc66680390e5a261c6388bf717ca0bb442c8bff06e227ac6858c41121a145c0dc89dd0ba61b2462389e712c61b742c38951031a2ec426a8b71040e13146748031083e1d740f987ad1542096c6008de1032e1014337820f1b8e2e5c1c4801e8073009c4f1402193c235143f487e300422f2c5248aab172e1e5c01c807709ee01e42de81dc80731fa44f38981188e164c5d88b7119d21b5c6b18b6d02e60f146e385771bb1009e2bc8b9a803f376404a401b9bb6279463889dd13ce029c2b08be505da00545fb885917fe145c1b889eb0372342c00985d3185e1b240008d85056a311c67b8c4101b2356c1ef83e913c6371c2c384e300320e2c3d68aa1032e05a45b7801b1b8e361467b8aa11882029c6ad8c2f10b21eb40cb816916de00f44f18c7b061a376c4f28ccd0776351c15e82c1075a128413584ad171e009c48b401b93c235143f486d71492358c5cb8b6d191a094a00ccbe5002a2fdc38a4013800236144f381630026029c0b08d5b0f1627843f48cf71a8a31c400a8bf713ba15845f282ed10b22ffc1b889eb18ae2dc4018847914922e5c00c8987035e0ddc4248a870a2e16b45e5830d1abe120c18285bf098a09ec486828510d2190c20587e30c1a01e40b7801b0a1e0c344ee80a70ac2005455b818d140614f40f289ad036e02440f78b01007a257200dc9e31b9203541ef8dd9111e09b41b080948033376c4f289e7014e00040b0816300261e2c4f087e91a8a356c00a8d8518e22fdc4ee856117ca0bb442c8bff06e227ac28b8c4719ee120c62b88df0b5a2dc44f18dc7179600c45b7847914922e5c1e2809516da00146b1801b0d25005e0b08163014e24f2009cc7113ba279c053856117ca0bb400a8bf710b22ffc28b837113d606e40b081630b7e00046c282b519ee31ec1bb848308a2356c3ce884913c235143f48021179629245cb8797002e190c28d89870fce1f843f187e51556375c617872d121a1fa46ad8be5188e2fdc262840b0dd215343ae8bc509262dc40958ce91602004a00bcc7113ba279c053856117ca0bb400a8bf710b22ffc28b837113d606e46a289e10fd22f2c15a802114922e5c3cb8d0b1bb60f141658b6d1542358c08a89dd014e158400a8c470681004e36b8dc91ac61c62000c013002e0c944f389dd014e077c0008d03008e0c1c23f89e10e2e16fc4f38013002e0c9405389dd03be011c18389e10002261c3c980150b4e20f400c886b121a0dcc3458a9311d631542a688bb093100660098017064a029c4f389dd03be011c18389e11a060c3400c83df000211fc4b289870f26169c541872b1046010c14a8c488033005c4f38013008e277405381df1a060c9418389e108fe00042e089e2802f31c44ee89e7014e15845f282ed002a2fdc42c8bff0a2e0dc44f58b710062241467480130002311c00b89e31b92013400b89e30026277401c89dd002600042d3801713c6006400f886b06aa0dca00fcc71002a2fdc4ee89e7014e15845f282ed10b22ffc1b889eb16e200c467b814f0026210c00085a7002e278c00c8965003e35146738d5b0a2e24143f4865907be1a5c2b885bf01aa37646e489870f26317c3958a830ef6208c4d189a906fe2d1c6b180830a8a0f0c47582230da61492026cc2f0f5a1e4c4f3898117360d0c54189a3068e005432081bf0c2603544c380a718e233dc0e3814f19020744318804d07be0c341088bd304ee0c1a026c9e11a8a25943f4863d0d2632d427a8a2f01aa37646ad815b1ac60a34041403993ce05840b1830d014e062c1a18429057630cc23f8a0307e20bfc5a585a4803f029c4f3830d02c2058c2df83df107a261c3c982370422113c1838c8904ee1304699888f0e562a0c65a857910463774567867c8033279c0b0816307be0c3405389e100b208441838a0304ee06242bc888e802f2774000898710ba258c65a80a713ce006426a82050ba607bc2b08b31145e004c00b8a030b0e0c343c9801f07be19045cd8613037e32941a1836507e2364427a8c8915be209c4d184e3056e23e443f861705ce167c506401f93ba00044c3885d12c632d405389e7003215845988015145e161c41e8793003e11ac5f48a8700a623ec5fc83fb037e328451186a50aaa209466c401f9b8e31c400a8bf713ba279c053856117ca)))) (q (q (ReplayFast.packedGroup 6 0x24344f3800313ba004c607801f014e33344f080150022243400085bb13ba000c0c580a7003e1b6c423868b109a23ac63d8019055e278c65b858712ea1cb423e8463116e11ac3df853d0935007e2dd89230a6e1d2c3a488231611004e4f3801f00021afc2dd80110006029c18681af130e004c6668bb28027278400d80131302278c5a7858716e60ddc4cc8cf9109232945d24021814e2ecc50f401b82c6058400d401f8002000c4f3801f07ee3834207801a803f0054008890d004a27844ee800308ba00042dd818b13ce029c010801f07be0c7400c4021802a00444868003004a27844b28001023216ec4f1802110ba2f8436d842e804b2774001845d13ce0d3c00086bf002a16ec008818b014e0cf415089e31a2a258c42e85870b1e0fa419b8685172a03641ca804b063900464f28ae3000627944f3800100220fdc706840f0037029c5d984828023279400889e10036008400fc9e713ba056400086330006062c4b286bf069e029c186801307be009461982bb0032058c0b081d7003e11fc17f8b4b06422c343d0839d0caa01d40de85a91b2500864f089e30b0e0004319800313ce259435f85bb069e029c010800313ce278c2c389dd04061e04000863308ba062c4b286bf0b760d3c2cb8839003e147c67c81530ea234541d880f119f9008663d8377055a0aac4248b051a2a1cfc67c84a50252130c3448c16803f165c2c389dd040611740c580a703ae007c31980d1018614ec261874b13da0ccc594401f9072165c2c387810d7e16ec68a86ff07a20ccc0788e188037029c0018001176600444f280190006279c42384c500022ecc36d89e10c66259435f85bb13c6161c63d801b055a0aac58284a48033279c009816302c2120a008c0030002029c5d98ccc8007000c00080a7002a00643c080108033279c05380011766000c4f0800d1462282414f866b160a009c4f1401192ca16ec36d88eb176618cc48089870b26122c25f846f0c1211f4549855b109213cc3e0400393ca2b8c00189e511be278c00880030042000400f8c568023000c4f288df0002000c4f2802113ce2ecc05383771092278c2c386db00221afc2dd878112ca18cc262801b005e0fa400c88c71b962aac1a48d6a805f279c00a8bb3014e0ddc13d84c50b761b6c4e780110f02278c424830d0b0e1afc4b286330e221194133826d1366304401e8a5d04721aac4d589a512fa177c53782f3090e1a6410d887a8033075c35f85bb13ce0fa41e4832f061d004600c80108043279c00189e507ee103c0008633014e278400c801102a206d46d5878b0b620a1c019401993ce0fdc207863308d201446d581931b9500462dd89e7014e06bc1fb840f0c661b6c5d9800d0f1616c400881631092090c6e58bf913c60d244d988c712c635ac2d986ab13562694307860b1556138428c850302ca178c2964003803227844b280010c6600543c08003130e1cb454f8d2b0d421aa448680a706ee21241988bdd14d1007e2dd87810c6626bc64984a30236261429d8add0d7220b4415861f0909000e00a800113ca16ec4f3830d003227843c089dd014e1b6c2628bb305ee000c10180e301d2007c00086bf0b76279c18689650c66029c2c3802103ae0e74328402181b22ca41f480a2803f278c19d83df173624540ed84e717ba066409a86a680072794571801500022ecc6c28bf717ca0bb442c8bff06e216ec01b89e719ee356c6ed801913c21fa46a28d0b188e27745b88ce90e4a0ebc5e58c41003e211c00a84c500021b6c4f286bf0b76279c6ad801913c21fa43c089650c66161c00d80031b8e0cec1ef8b9b122a076c0ec84e717ba066409a825b08fa1c84195400393ca2b8c2c380011766361435f85bb13ce376c6a289e1004227945718587002a00045d98d850d7e16ec18689e112ca18cc05381d7000618246598af1098e066c32d402181b20fa419781291802339c081401f93c608541ef8b97122a29240cc8c2f0a29000e0ec81db16de1b6c2dd8ddb13ca35144f089e71802339c5248103172e000c13183750252057409a837d1031006e55681450cb5006600089e700321cb44c3890d0612029c2c1817f0cd6297c4f187031642084401e8bf30b761afc659825b0e46131200cc01b1bb62794685800113ce029c67b858315c603641ef801f005e36144f380d907d22b8c00086bf002a16ec1ef89e30b0e04a45fb8be505da21645ff83711b8e0cbc1ed83e5006e18cc62389dd014e0c0c0ac8c2f176a00645ad8a210f5a300457383af0e4a0082017c9e713ca006c06c83e915c6000435f85bb07be278c2c38129065e029c0bf85830c661b6c262802f069226cc6b586ab198900be4f28ae3098a000436d89e70036029c06c83df0b761afc1f489e30b0e04a44b1817f0c6617b428f87cd12f232f42a740218c6a13ea00fc3e90d7e16ec4f185870252231c4b1832f0c6626bc6d585591362147c4338b41176a25e44f4825b0bce1c843aa401b814e00044f3816302c2113c19b8bb280271a3c4f3400193ce006c00f89e10f0225946a280210002029c18289dd0026174c0f581ef0d923614638801517ee15845f282ed10b22ffc1b889eb0a2e33dc1868c7b06ee260462b8d5f0b5a356c4248b71130e1fa40188a87179611e45248b97005e109c3658b9b19f227ec4f18baf11062fa4029402f930e) (q (ReplayFast.packedGroup 6 0x5840b1800b014e114200fc9e112ca31d453587810692000400a81230b76279c05383771092300c5198aab14e620641ea88c712f5002e5d980038006002c00b800b00061cb400080150b3a16fc22f89e702c2058c48689890c56029c63d837708a21e7442489e114660cb41bc8d110a7d005e000859d13ce260463d877f0f3a03642fb897a8017000c0038001099e278c486859d13ce13345cd4007802a00042ce890d0b7e05d424b85a7131218ac2d181250e5a211c3c980231916268c4698c870eca1254115400393ce2794001833b000e16fc5cd40078016001c4f08003002a000463a878113ce029c1bb83df109224546018a7304b6069a008c5530dc613142868847034e273c3eb8a5109921f843f2860d023a29cc48982e7038609342ec400b93ce2794001833b001616fc5cd400b8006002c48a83df13cd002e6ad800713c21fa46a2801517ee2f94176885917fe000400482f118e20d5c315837916c21c540dd89eb03722f2c082809f18ea279400185231bb629cc2ca825b10ea067468b8dc909760b1433380831ac61484211400793ca000c4f3833b000e2e6a004ca15001206a42dc8aca800f001c4f2800313ce029c0b18161089e005400085bf127a0024180831b06760f7c11b8915111e0e940f581fb03ca002c0d8848f070608c4618400b802a00042df8a7300121e4c4f3830902c605842278847131618ac05389531782268c4d483fd04960c2400089e7014e0e343298073019500263c9898b0aa628540d486e300ca069c6e285311595001e4f389e500060cec5cd800b13ce05840b1800105de029c50a81a915961142001c9e312c6161c6e38ddb18e20004315801517ee2f94176885917fe0d5c41b89e7014e356c4c5800705e200c41b783790f021fa41a488650012363428f89eb0372007c000862b00620de41a489e7001233e400a851f13c6219463a87811bb6001c001898b014e0c240bf8011180603cc12d801714e602d451885bd05820eb406f81e2803f35145e5801f0ba61b2412786890cc6198426184e6803f3114079801f144618a4277882716f236140f1871519a20c9c3338a49172e02546f588710de20c4c37e80ec801300c46ed800718e200542df87e9000231d46ad8dc713c62fdc5f282ed10b22ffc1ab8d0b106e30bc1c3800b0db2189c53b83271a8a199c1ac8a49082600cc0008c750c560de44f18963002a0bbc4f384d1004a0c3400440339b0a2e5c04a83c515322db460083688063279c00a8bf717ca0bb442c8bff1bb6001c17880030002262c6ad89e312c62794638862b06ae029c4f08d4702fe00c400589e08063363406c89eb07d206e40088c4509da03cc009834910ca147c00b8d85016a0c244f185871b8e00545fb8be505da21645ff80a701c601c461789190e2a1b3c0c3402f84b61c840e9820a802f18ac4c584ed05de063c26889a31352208c12d84bd14e61d7c511876f0ee6142c145401392a212343ce8a308023279c4f280d907d2029c0bf83090002262c4f189630b0e0054177862b02b206940cf85d30d9207bc5bc824f09c601cc33186650cc200f4062810100220d2428f82c709ce1cbc26185468023278c4b1858312a1002e4f38163014e058449e8793002a000417784d11316258c315848d0b7e0c241c68013001301bc26540078002262c6ad89e312c600541778dc718e218ac5fb8be505da21645ff800b06ae342c4f380a716e2285428681a90dc6211c6748b61159603bc0dd8d8513d610640dc800906f21e0463a87e9042e28cc0d18c0106b233b408e8ac516de132c2df8a23027e2de42e98c450ed219e466a8c2f1492001c5cb86210e19002600a8bf717ca0bb442c8bff06ae2dc467481bb001627ac20c81b9000206a44f182ef142a2b2c6c2862b131614340778b61108e154c2c38dc71a16279c05389e11a8e0c24518800d054a0a7c2cd87d709922c141a4817d19da158c67c82c500e22b143338c2f123210dc38d40038002262c4f189630b0e18ac053800300120de400887810002262c4b185870c56029c10180fb15ca26b434485bf14c2093c0d98665088500461008011003d00264f189e513c20c2400189630b0e000431589e7014e1b8c0178015098a000437181a912c60bbc31589e701f62b942df8017049e273c004402f890200bc00a84c500021b8c0d482ef13ce029c2df816302c2273c004893c805f03640f084d516620fa45bc80e109b2138a00fc015000218ac1bc834913c61e042c389e7003d00961b7898b0c560e9c4118827096e18a42a5401f931618ac28686e3098a32dc24087d717ba273c34387e1122620641b14013861200044c58963002a0bbc31589e7014e16fc0b18161127a113c246818f09a22f041a4882704b62aac26584b714e600f42a5881916ae07c427840099596063c00480650aba268c69340038002262c2c3862b13ce029c00a850d0dc6211c077800313c20de43c08c75196e085c08e84cb002316fc2de8b310d11000e000862b1316143407781a905de285456588470dc6154c2c389e7014e28c400682a5053e166c3eb84c9160a0d240be825b166233e409040018022000400a80130006007c50589e713ba062c0f680a702a207a4103830d186a2bac01d83e7069209f470b89e313c225d42dd8a6f11d6099c0a082770c09007e00a80010022) (ReplayFast.packedGroup 6 0x37a454c8a4900c20ca2008ccf71a160bb45ff8715035a2a841b889eb1882311c20e87b10baa29245cb80110789004e67b800113be00dc637802b17ee2f94176885917fe0dc44f585ad188e279c004800b0f3a278c007830d1b0a161c35f85bb0cd6376c4f289631ab618cc4f08d47053e0a8c63e86db0c96131461386c1094e14bc29989cf13562d841bb88f10e2a004c0d6869d12fa11e462e839f083a2dc400ac0e301da03a45c880cd04aa2e9c52e813100ba33e2007c9df0c6626bc59d8d990a7221e2004c00b002e00644f189e7002e0f9c004800b17d6279400a800f0016002400b89e70076278415482a71ada09fc238401593ce00541f3803b061a0ab415580a504ce11c413b8376802f00044ef86db002e278c00488df13ca046428340178002277c35f80090c66005c46f89e50232192a00bc9630016109c3ce800113be18cc2c386bf0b76279c0048c27039a192c4a080ab02320a8424f89e513c20fdc54386848013279c00089df0056002c00480170036278c1ef89150d7e16ec15089e1055e1b6c42381cd03322f745f3401785560ab415089e7061a00ec1f3840d1c02005c00c801508e2099c11e80a5011e09041bb834d0182102200dc00b0036279c1ef800113be00ac48a86bf0b760a844f082af0175006e2c3800113be1afc2dd800b054227844ba82af13ce18cc21386db098a211c613864b039a250408c8a8713ca1a146ea860d0c1232da00cc9e7068605345cd4017826e279a004c00113be26bc0008008802b279c1ae83aa802332345b683cd1ac6057c317838100921bba005c00b061a00044ef82f50c6602ac36d89d0801f00044ef89010f0e274c00089df120220f429b802b096224343968787191613142b2830d176d002e0008bb313bd00264ef85bb0309001e591822d0bdd000e4f183df046e09cc19d8d970ece2c9c19f844d0b122802000c00300020022001c0030002005400380f50cea18ac2bd86e3014e06bc4ca859d001e000400a800701ea19d437189e7014e06bc4ca85bf02c6058402288eb0f16002a007c64100ae139c25c855b052e278442485b08017156c4f040038006000400380f5014e06bc4ca89e310ba317c12d80150972029c0d7800113c6001c42e85f70cea1b8c2ce88eb0b4e139c2dd85bf133213dc213804118f5000e00a80070002029c00181af11be03d44f389e310ba17dc520864907d216fc6b58176800f00040038009931618ac28680ee800f001c4f3800313ca0fdc2078009001638344c7400b93ce000c00389e507ee103c05381af0002278c2fb83491b96058c02889e11b6a009462b400991be000a003c00313ca237c4f280030002029c4f180070c92372c1a4862b035e262c6a6400793c6279c0a8858702c616fc000850d000627941fb840f014e001c52083e9001e00042df89e702a2278c2c3862b014e000c0d7896313ca29041f4800b0012006c0c589e513ce0d3c000898b014e000c0d7816307ee103c0f280810905003e25784828017279c00189e514820fa4000850d014e278450f8021029612ba003c001002a16fc4f3815113c6029c00181af13ca0fdc2c2840f000e27844c58c75002100264c589e30d921d0420387510c99001e0b1850108a22c1413082fa80070024003890d0002167400189e7099a2baa004c00113c617345718002800f000c57189e48007005400083970012001c00189e713ca0d3c00589e10d7e00542dd800113ce029c63d837700320abc15682ab1092278c5828c030b0e25d428f8cf9027a2d942ca400b8012000c0538ccc8013000400a8007024616ec4f280030016279c00080070daa189400189af13d214ec11080be800f000431589e7000627941a78007001e27844b28009003e008c4f28007001200544f3800f13c20004001878113160d3c0538016804700040538c7b173633e421589e31662161c3ec80ac803f00040538a6102cd005e1bb851f1092112a004c003001e27843c08001131618ac4f3834f014e005441c80090e7a03cc51984bd00162e6c1e58d4101ba278c285857d0c521f5c33b86c7104e20943f086b70c3a2ad2007c003014e0a8419b80150006279c1a78017000218ac4c580a700121cf4276879305420c2442382c917360f2c56680d919f2278c1f2896301e6139401784bd01ba0cb439780e70622003c01a80db01920d7c06240178006000431580151316279c05380090e7a13b43c9884705922e6c28f8cf913c629cc4b180f3005d001e00189e702c6029c0b0848313ce001c4f0800302c2058c23f85bf13ca0054000800912ca18ac4f3834f014e002c1408ab914c2081c0f28a7906220e74114846c8017279c63a809f155620e43c0898b069e0e9c21f8a7313c6244c483881905de161c2cb81290bb61b1c36284ad0956095c2858b8a800f000c4f3816102c6029c2418015000200243c9800313ce262c4f2834f02c6029c0b083070d6a03a439780e7160a03941724003802a00040058007000616ec36a890d149a0ffc091847709a2005a003c0150002000c36a800b0842130c1ff801f13ce05840b1800b014e001c228401f93c20b7c4b283f313261aac314848a8017007c00589e5000600044c5801502461afc2dd89e7014e31ec1bb80d90f3a21241f483df13c6161c4b181291a2a00ba00fc00b0002000c4c5801f13ce))) (q (q (ReplayFast.packedGroup 5 0x4600089df0012002c3ce89e3001e27842c386bf0b7619ac4b1831713ce000c31986db0c96129c297853305ee23c400883e913f608340948b928023278415189e513ce1c445d3803504f609a2003c00d000d000e423800113be00ac26286db000600ec4f38011061a271c1f6801513c20f7c00580090f3a18cc48a80130b26261c396872302262a1c63f401393ca004c2f740158076257c4f3400393ce00441ef800b0f3a00044ef8633005616ec35f8003002a1b544c58123025e02e424f8454802b279c00a80030002277c0158bf717ca0bb442c8bff06e200646ad8cf7006e31bc4f585ad1a8a006c6c28dc90b7600441ef800b00121e7448a86db06ea066465b8715130e06b467b89e51bb6148c027401b8002277c5d9401980060054008800b057e005e4f383df0ece08dc151844f0af2050c013400393ce00441ef89e10ece08dc18b80150002277c35f802b0b7618cc00586db098a211c3258bb301722454006893d1b0617fc1378aab1786000c28187270912279200ac00113be1afc01585bb13ce00441ef800b00121e74319866b13ca0cec00a80170daa262c091812f18ea02e41ea849f17ba286200bc0150fd2279c00089df00560024005879d001e004433589e5067636146ed8bf717ca0bb442c8bff0d7e16ec1ef8d0b1ab618cc01b8cf718de2774623837113d616b462086db098a192c48086c1139e2d8429983d50e2a23c455381ad1ac2138455086b119be172427e8a49172e084c1e28b6d1ac62d1c3108d45198e173c4f3800113be002c19d858712c61afc2dd83df057e257c11b876705820ae45df829f0546297412a8cf900b60dec00e83a8802b00044ef802b0012002c3ce800f1b0a19ac6ed858717ee2f94176885917fe1afc2dd80111a16356c4f3803719ee31bc4f08d4712be00f42a08a5d16020d144d589a510ee1834305803f0bee3584270837119be27ac4908c411796339c5248b9704260f145b68d63168e2a8438a81ac8023004400580090f3a00044ef89e30cd627944f380150002277c00489e700161e7433589e5164601f415185ee802b1034700807d047a08fc15982b10027002c014802d061a279c1f3803b01b205ac06340118012278c4b1800113be18cc35f80111316171409785cb178500466858cf7000231bc4ef802b17ee2f94176885917fe0dc44f58c41006e16b4004800b0f3a278c0078d850b0e1afc2dd866b1bb627944b18dc71ab618cc4f380130fd21b6c32584c5184e240436084a70a66273c4d58b6106ee23c438a8d61035a118c4be8aa10d6231745b7801116e203b40748017061a0a7c1518c7d0029005e6a2804f08f2) (ReplayFast.packedGroup 3 0xac5fb8c6f17ca216435f800f0392361462b835716e22404325853319d22d8421981bb035a311c4f5814f0b5a19645b780050012001c00089df0006002c3ce89e3001e240435f86330c9614cc47885bb13ce161c33589e512ca0af4006801107d208340a940059a8a11e45248b97078a32345b683cd1ac6057c3498381083a055c002865e8023279c3a18710800f00044ef800313c2001c35f800b00121e7431988df13ca19ac4c385a7002e3824325886b1785001e4f089e7001600243ce800113be278c33589e50022004c4d780068027002c4f38003164601f4004879d0002277c33589e507ee18cc4d982a30c29)) (q (ReplayFast.packedGroup 2 0xac46f89e5153e164c4c38c5706922f64435886d07aa1b6c5e182451c2a171c1e9811f152900164f38003001600243ce800113be278c33589e507ee18cc002803b07ce06d46d5835306a2029418682f704f6099a002c00b00121e7400089df13c619ac6ed89e51b8e001c3f480031086356c319803719ee) (ReplayFast.packedGroup 0 0x13b6275c00580090f3a000c003800513ce0f7c00089df0c66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80400008090000000a0009000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80400008090000000a0009000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80400008090000000a0009000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 156, 159, 173, 175, 204, 207, 215, 234, 243] 0x80400008090000000a0009000000004000000084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
