import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374688cd)) (.fork (leaf 0x1b616c2981b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1b434865) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1be17c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2644a893) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd8daa248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb9d6c236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x102a03) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf1ddc256)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x13e25c0f817)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0xda1942682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd1d9c244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb1d5c2b6)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xea5cd252)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc32863)) (.fork (leaf 0x1422644b889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e61ec39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc2d7e23c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12e8ac)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746688d)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1a432845) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e234466851)) (.fork (leaf 0x1021842e851) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2644b893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b124a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21a433849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x102145) (leaf 0x11d88a)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2022043f879) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea1941a825)) (.fork (leaf 0x1a22c448889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac3382f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd55a3246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c23827) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb5d64234)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee5d5254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31843) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4778ed)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144858))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61b43582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc658523e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x15226444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfcdf23e2)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3446684d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21b435865) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcbd9031e)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1a432845) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1a233c668cb)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c66891)) (.fork (leaf 0x10c15f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xda19426845)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021c436831) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12589a)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbcd722e2)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43685d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf3de0258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11a804)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12a8a4)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b635c698c3)) (.fork (leaf 0xe619431823) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e440879)) (.fork (leaf 0x1b22644a889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4581300)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfbdf025c)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xc21742d855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728e3)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x129822)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1cc2a853)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b324a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21a433829) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023e470881)) (.fork (leaf 0x2022043c841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf85e925a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x620bc1682b)) (.fork (leaf 0x16625c49883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x124818)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb7d68236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfa1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc7d8830e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x13623445883) (leaf 0x14c868))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfedf625e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3446684d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44888d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcad8e240)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1a432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x10815f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa25449815) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021c437869) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbbd702de)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x112a23)) (.fork (leaf 0x1021f43d875) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c828)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba16c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae34c63897)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb2d5e2ba)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeb5cf252)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x11161b268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22644b889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdfdb824c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x107147) (leaf 0xc357f2fc)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda19422825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c6b8d3)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021842c821) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb224a)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d21c434867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbfd782ee)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c871) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x102159) (leaf 0xf75e725a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xc217c2d81f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x13625449883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd5da4346)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee19c31847) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6d66234)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c69853)) (.fork (leaf 0x1c61cc33863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758723e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12f8ae)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3346284d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4888f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b435865) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678cb)) (leaf 0x17e27c4d88f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0x1021842f851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xde19c27847)) (.fork (leaf 0x10f195) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb024a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0xd219c32829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf4de2258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xba1542681d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xda19416825)) (.fork (leaf 0x1a224446889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd45a1246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde1a433847) (leaf 0x139842))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb4d62234)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xed5d3254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x13583a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22844c889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12781e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f80e)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5d03a)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xba16c2a84d) (leaf 0x131832))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba1540e815)) (.fork (leaf 0x15e27c4780f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43284d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be3646b897)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe95cb252)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae35469853)) (.fork (leaf 0xce19431843) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20238440861)) (.fork (leaf 0x110197) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e80c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xde19c2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb8d6a236)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19431845) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120810)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2444688b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xff5f725e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3446688d)) (.fork (leaf 0xf616c2581b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x19a2344580d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xca58d240)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1a432845) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x14227c4d897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x108a0f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd95ab248)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba56d236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x104a07) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf25dd256)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d84d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x4207c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1b42682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c698c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb255d2b8)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeadce252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b635469893)) (.fork (leaf 0xd619431843) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1722644b889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdf5b736c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x101147) (leaf 0xc357f23c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xfadee25c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3746684d)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1a432825) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e634c59873)) (.fork (leaf 0xea1942a835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x101153) (leaf 0xe75c738c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233448851)) (.fork (leaf 0x1021842e821) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdc5b1360)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21a433829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x103145) (leaf 0xbf57723a)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2022043e879) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x12d8aa)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de37c6784f)) (.fork (leaf 0xc217c2d84f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7e0dc17827)) (.fork (leaf 0x12e25449883) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1bc33863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb6565234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e42c839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31823) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1b627c4d893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61bc3582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6b056)) (.fork (leaf 0x19226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12f82e)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23344684d)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x116a2b)) (.fork (leaf 0xe21b43584d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121812)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1a432825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668cb)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1a233c66851)) (.fork (leaf 0x1021842f859) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x10e195) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdb5af24a)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x13b846))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbd5732e4)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf45e1258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xc21742a81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x14227c1081f)) (.fork (leaf 0x16224446889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0xee1bc34867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4561234)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43b859) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xecdd2254)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023f44087d)) (.fork (leaf 0x1722844c889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba24c)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4d82302)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5b036)) (.fork (leaf 0x13224444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfbdf03de)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7a0d40e815)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc728e3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1298a2)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae35469893)) (.fork (leaf 0xe619c32863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61cc2d853)) (.fork (leaf 0x10d197) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdd5b3364)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21e434867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc157b2f4)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xf8dea25a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x16626c49883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x124898)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8569236)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda19431845) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xfa1d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac3182b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc8589310)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfedf63ea)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3446688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x130830))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ca1b434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c678c7)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x1458da))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e2344678cd)) (.fork (leaf 0x10aa13) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021c437831) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12581a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433865) (leaf 0x126645274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbc5712e0)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12c8a8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b924c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1b43582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc3d802fe)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef3dc)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e23c4580f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xcf597242)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe7dc838e)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae27c4b817) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac6686d)) (.fork (leaf 0xee1cc29833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdcdb2362)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21a433849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc70881)) (.fork (leaf 0x2022043c861) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x104159) (leaf 0xf7de825a)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe17c2d84f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee19c1b827)) (.fork (leaf 0x13625c49883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac7186b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xce18c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11b806)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d439835) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61bc3584b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x11e23445883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfe5f525e)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4888f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac3284d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219422825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c6a8d3)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f821) (leaf 0x10de14266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe16c2784b)) (.fork (leaf 0x115195) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61d439863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdbdb035e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11d80a)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf55e3258)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x15a29416825)) (.fork (leaf 0x16228448889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea39452865)) (.fork (leaf 0xde1ac3384f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1a433847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb5563234)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43a859) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeddd4254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3345688d)) (.fork (leaf 0x1b22e44c889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12789e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11f88e)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xfcdf225c)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1742d855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19e27c4780f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x140850))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe9dcc252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xce19431823) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd219c32863)) (.fork (leaf 0x13225c4a889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdedb624c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21a432849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11e88c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12e82c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2781f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd85a9248)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb956b236)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf15db256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1ca19431825) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394568a5)) (.fork (leaf 0x17626c4581b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x120890)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2444688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xff5f73ec)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x482191c7df123e24fa190c59307690c7e51981dc863322c44f9430b869e27ba184cc0d18450c0e62b826918b10bee48189f285f323fc46f42f7916e29e445842f58b1208e2179c2ab10390bc636186b885df38ac09d8e2c85db103c52b840a82c7058c4f242eb9a86355a174c9690fae2502173cdb9027236ea172c96912910b8e72682e285630ac472b42e385623952170c90913e50b763508a710d4504164f386f3020a1bc2169c9f50b460a72168c3b914960eea167c96912810b16392872914010ad609d82b4857337e42678dfa856b142426385250a950ace72085951c850ac6728813d1ca50abe3a8874f02390ab6439887102390aae422884714010a9e4df89c114010a962518a4b09490a764fa820f05390a8e4f988b5152e22ba150c9ef106e2a2441a429f8ef227b214ec5810add0a6e3c78774852f255414ac96905271f5c4a0428993de0a24526834e85130d4c4f742818ad627d213ec9ef024209643de883c84f3127c25380810996047a139c9e902de14c40ba426d82de12e2135c9f50e9626c44cb41db83b627a212fc75f04b32124421812084af168c2b3424f9176093a128c38b071a046a127c8bf0241091e42b885b023909064f5825d146e0962116c83b13dd08ae0cb822987060dfc08d4227812603920cbc307032d08961ac835f023d088e7398e8282ef05dc65c422182ee32da10fc177196908760bb8cb2843705dc65840f381e62f42100c0f3179d07fe0798bcc83c703cc5e541e181e62f220acc1591785075e0ac8bc083a305645df41cf82b22ef20e6c159177505760ae8ba4839705745d141c982ba2e820e0c15d173d06be0ae8b9c834f05fc5a141a582fe2d020d0c17f167d067e0bf8b3c833b03c4590417982f22c420cdc179161d05ee0bd8b02830705ec580416195e6060c0b08ae48333060c570406993be01a20cbc41d081906164f4872114ea1c7a0c0c6790ef505f635786b1140105de6568001195d05d60eb89e882e3247c490811c82c7195c4f9415d9732049c5cd4159976e2ee40a1c17113d505065d38a2f175103ce5e2812b178d002e0058b7f16d9002e0c280f302fe2d140b98b3702fa2c9c0bc8b1702b2050c0ae816302ea05040058e811cfe2a9a005c00b156905060a08ac282eb05d4566416382c62b6a0aec15d15d5050e0a18afa82b305dc58440f382fe05cc078817902f62d645ad8b4916862ccc59a8b2b16462c44581818102c205645718ae515be2b4c0798ad083032bcc5778180830b2d745b5418383062b3c0918ad08307056456941818d1227920bfcb3902522cea0b9c0f102fa2c92078c17f030205cc0b0815915ea2bdc5778ae315ca2b7c56980f115a106060bd8b0482ff05e4589417d82fa05ec0bb8b0682fb05e458a417b95fa000c57f4179961604945864177828605cc57c414382ba050c574415d82c6057456c416382ea058c565417582ea05dc73f8e7d154905de0058ab282eb0504560417382860584573414382ba050c56b415d82c60574564416382c605cc73e8e7b154505ce0058ab082c7050455f41618286056456a414382ba050c563415d82ba058473d8e79154105860058aae82bb050455e415982862b140ac815d1cee39d454e415d80162aaa0acc1411571050e0a181591cf239dc54f415980162ab20a1cabb0283277c55b400b93b62aa2004c00914da002a09fc00914d6002a09ec00914d2002a09dc00914ce002a09cc00914ba002a003c009148e002a002c0051422001a095c005141e001a094c005141a001a001c0051416001a000c0011412000a093c001140e000a092c001140a000a091c0011406000a090c9e113ba27f208fc9df13b627ea08ec9dd13c227e208dc9db13be27da08cc9d10015045e4bb800a822b25d4005411392e6002a088c9710015043e486800a821b1f34003410b8f96001a084c7c7000d041e3e28006820b1b8400341038dba001a080c6db000d03fe35b800281fb199c00340fb8cc2001a07cc631000d03de315800681eb18a400340f38bf2000a078c5f7000503be00385f30009038600385f10009037e00385ef0009037600385ed0009036e00385eb0009036600185e50001035e00185e30001033e00185e10001033600485dd0015031600485d50015030e2e68008818316c400440bf8b56002205dc455001102e62258008816f0be400240b585ee0012059c2f3000902c61788004815f0bb400240ad85d60012055c2e7000902a61598000814f0ac400040a5855a0002051c2ab0001022e151800881130614002408783060012042c181000902060bf800480ff05f4002407d82f6001203dc177000901e60b9800480ef04fc000407581760012039c0b9000901c605b800480df02d4002406b81660012033c0b10009018e057800480c302b4002405f8156001202dc0a900090166045800080ab02240004053810e0002026c0850001012e03f8004809301f4002404780f60012022c079000900fe03b8004807301d4002402f80e60012016c071000900ae0378004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x323c0bb41cf991a073a0e0cc8b03810f7e643819e843716ac10d83df190a105c64a43df87be328a2d5cc6f0b4b316c2cfcc450b3330bc2c3cc210b07302c1f1cbf703c306bc5f141cd971206620d7c3d107c607840e68bab170e06ba1f1cbd317a90f465b883cd96962d7a0c1cadf0305088e56e8182834f088c0d383cd1cd1069e0d38e708447088c1e883cd1ccd0f460d38e6e85df0bbc71483d11c3d0bbe1778e32878b0f1471383d11c390f161778e3087530ea41e98db687530b9c6e2422184420f4c6da422185ce370a10fc21f07a636c210fc2e71b7d087610e821f0762335a10fc3d719c908761ea8cf283ff07fc10e83b119a908761eb8ce283ff0f5467841e383c607fc1d88cd283ff0f5c67041e387aa33ba0e8c1d103c60ec466841e387ae337a0e8c3d519d905de0bb81d1082e32720e8c3df1955073e11081cf082e326a0e7c3df1951070610f81c1082e32620e0c3df194d067e10e819f082e325a0cfc3df1949066e0cd81ff02f62ebc0e8419b97a62f620ccc19903c6073c0e08bac83332f4c5eb4183833e0ea41e2819b030606641f1457d8086278a170c2e113c90516093819302d20512046c125012202321fbc9ed0f1e0fda2bdc9af136a0b2c253457187ee27b2178c12705e10dde09283768673133419c42b780020b0422e82b6801300244ea456f938609b44f545358a6a002421b85bd0b9d061e09584cd02ca07940a981868ad727d42b78a5b0ad515b63ba89ec817b04a405e45698e3627a22b3c72113d1157e2b789f48ab715c44fa45578e3e27a22aac6f913cd153e00087a6827b04f44e3454b800a1f422a4c83513dd04fe09f85ca81d303a44f145478eee27b22a2c77313d914e645a89f28a5322bc4f94523916e27ca28ac001056d144e09c89108a1720fc4f744fb907a27ba27cc83913dd13de093814488af04e422b44f5824a0232071c0e313c503b607689e281cb03944f140e781ce278a075c0eb13c500c6091803083bb07744f444f38256061a09dc13b0a9507660ec89e8837b06f44f341b7836e279a041c003010506ce0d989e6837306e44f341bb8376279a275c14313c21b5a154c1270d71095612a89ea800f001c154425b84b627aa1a6c34d13dd139e37a89e689cb1bdc4f344e38de2279a270c13f139d0d561aa89ee86970d2c4f744df916627ca26ec8ad13e513664cd89f489af26544fa44d58ef227b2269c99d13e913464cc89f4896f265c4fa44b58ad227d2259c1250c7912ae35289e488f31a8c4f244778d3a279222ac69f13c9114e3ba89ec88a31dc44f6444f8012173a0e4c9e712aa1bd20d0c9e70e52256437a40438086181c4f3417b839206845c78b5d13c62db45b98b6102f62d1c0658b48834306845b643279ae20c9c6b9444d8ee627b20dac1b513cd112e4f4819302d205d2224cc070e563022223c9ef11fe1f5441e444188ca046a21fc945151624f21f1c3e315e106860d08b7685670acc723443d856639121e2c3c516390ea61d48b2c8877388429f8e22887308dc518823a86c3347c1b08d20886b35c44608d72885308a42108412884727a43c7860d0e41105e64981591921102e6338c431895101668f884b1a410fee2058a2508290fe63c7877087ef19e43b843f38f021dca1f8c16f09810fae128857287d327ac12d8253098201841b943e78c3e27921f2c9510749077e0ef89e886a326ac4d28a0084af0b2c2c9849e834b22f445c8a00833b095c4fa417f93d6098412d41738a6e0634283415d8fca180440d415993da1e5c4f2414182b60cf2079c35113dd03c609185fa81a3347c1b88d20801705041f280f302b205e45da815d034a067400580f102e605fc5ca8b9716ba0f9c5a38b83163203444f143e796422cd41f38b49170a2cac34189e487cf2d0c5988b4116ae2d9c5b68b7a833b06745a88b5d16c906965ae81a516ce2df40058b9687cb2f4c5ee414197e22fbc1f28bdf02822f821f2c1791762075c10081cb97a62f6a0bcc1cb07ca06845be8179034a2da21f2cb9303422ddc5b641a182f22d745b2417b82c22d320bcc161033a2d4a0b0c1a107ca0f9c0bc817b07c605821f3c3c5163d0f961d48b2e87c70f8c4f28aed0c3e2bba1f1c9ef07c62794577861d15d90f8e4f48aef00ca2bb21efcc9f000e32821ebccd9000a336a1eacce707aa339c18b8ce887ab27bc3ed8ce887a727946d582e11b590f4670b89571c310f36731813f1cc9069e73580091cd906960ce8b57034e0ea40b98b32833b06941e683c503390f361d48b30878b2c644f1809f16350ec64f983b1199a0b7c66543b193de332c3e18ccc84a7094c4f543af88b209e21d5c16503ca077a1d4cb2902c62caa1d3cc07181201f40fd811e874b2514546893e87431f5c4a78942873f37e426a8dfa81f327a438d839901f204821cec3970ec20aaa1ccc9e9066a040c38d43978ec61d9412c439593ea2654549899a84bb09744f5439380ea01bc11a43918f1e1a6a1c3c6f313cd0df6105820d02350de6131815104750dde106808c86eb1fa43f7811c86e7132c266811e86df2134429812081f7279434f80fb0d350d6603d8089097d0d4e132811e869f1e244f1842d069302740724347851a1dca19fc94f0fbe24fa19ec235143608e219cc15305490cd638c89e8806700cc4f1432f8fba0472193c8c9118a)) (q (ReplayFast.packedGroup 6 0xe1a308c9e700820a1c308473193c6109401b80e48e5f0b7c291472d813a164c1d9472588420b42390c9e90f1e159a38fc1830d9a073418481e108922fd21aec35b06ba27fa38ec8f911bd1c6e11282d906a91c664f180e7143603aa35fc6bf13e51c5e04b826504751c560b781de8d73164c35c471393da114c26a8675055d1c4668589ef1a5a34bc386c3611a2633d467e4703856210f417187048b8702744f1400b8d9a170c3868bf30e0e1c0c005470d8336002a383c1ed17bd19ae6e384751b9110ee21d89ef1c4619ac37941838306278a34ec69d13c51c1673081a68e0705ec0bc47018a5e141a37dc6130c7904362248be0821714bc25c410982ae06d2028c109021a14e2019c051006600c2083c10b020e14e22a0c5410a622502313c1e50c4d1be62a08531128d19ce339867702391bde4f3811d0d8203da027c033009e00c237ac5310a0d1aee4a786ba8de725a44f446f192ae2502377c2c30d551bae4f789690c361522355c2db0a291aa635586a91401021e043811e86cf0d9c08f46e98b4615ca047c0a1011d1b9e28489fe8d6b270435a46e58e46048235cc09d0d711b8e6f68dfe8dc3301c0fd8c088dbf11245fa84168dbb163409f46db9a9e35946bd416196ba0582249c49309811b6602180e4844707d409980068307088c02181828daf33f468946d3980e1ce460446d18556198201fc0e9007e03920f6cc0703da30220dec9e7023e182c01d81bc8d9f199c25346cd9752056c5d342f785ee27ca365c5a90b461342363c4bd149a1302361c9e70d8e1ce427246bf917e194c26f46bd9bba37b235dc95512ae1adc4f34277812e09dc21c46b982ae08ca357c91f0d5d1ade0ab84a48d6b259400446b192aa24fa357c7ad0a9d1a9e2a089e88d4b0c54187811a8d4727bc27c8a870459183e30784f885d3255417446a1980e1cb4604469f99760b3465e469d9b3610c46ce46678992199a34dc6bb05511a665c28b830d2f04c409b811e8d2b0aa408e469383f204ea347cd691afd023e04784f48d1735fc6c9468180ba18a233fc9ef04b204843de850a8cdf108420640f789c603dc272466d8792047a335ce210a82388a334c5b507a60ac421e81cb05c60802333c4c713fd19962088a4f0819198e61a8c4a8cc32074542881e8cbf180408e465d898e14ac26044ab895629e422a465b8a2205ca259c6550965149e29385068cb3031c064811a8caf031c06486188c9f03c408e42198432085c2fb464d81e205c208bc10f1402044c08b89408c9725844a58946837b279c0db8a2d03791926299852f0a91191e31e82ae8c8b063c08d40f98a9213e408480f88c83164c0ab83b504660b0c1be463d8c0203c231dc45f08ba046a31cc035069111d6491847513e918de0a5816b09ed18d64b4893c8b2b16542bf84d08c67011402480ea8c6327a431782728a8f05642a3431f93d20c7c0ed45fb860e03242fd444188c611021a4c9e3050e0d22317c291053227fa316c09905a118ae3c6877f0ad90afe15f85148c5300d4064818b0061189e0a981ba8c4b086410b811a8c470b0c28a462182b2114230fc78d0efa151a0b4c16909ed18662398471023518464f3852102ae06cc51c81b48c1707940f4811e8c1302741da460792aa0e92301c57f0ae517fe4fa89ad122612da2fdc037032a00c22fcc671096517de18d831d023517d64f1804311d6039404e45f39236247408e45f192361efc2a745ef93da1e0426a45ed93c603b450e80e68bd70264074421f9b9a368410f45b39aee362a2d8cd4b1acd16be6a58d608b5b349469d45ab833e343a2d2ccf91a1d0f7e67c8d1487ab0f7c1ea459f98ba31c22ccc3e3188d161e6188c468b0730c462641e183c2308a0d7c1af17fd150e5f28bfe888706bc5fc441797ca2fe21ebc3d70b6635e21ebc3b10b62358a1d8c3b10b5e35321d8c21b0b5a34f210dc1d1082e349a0e8c19f07ae34420cfc3b1033e074410d8cc287630ec467d419f8886067c2d58c8888870fcc2d28c7287e70fcc2cf8c5e87e70f8c2cc8c4887c70f8c2c38c3287c707842c18c2483c307341f18c0e839b06bc0f08bfa835f07340d78be687a327b40c683f313cd0f36170844285df27b43c786750ee106664e286d880db150c036416182c22dcc0cc83d1171507360b081cd079a2dd2159c2ef056516d62da82b28bd337dc70345e79bea381a2f2cdf71c09178e6fa8e048bc337546f345df9baa37922eecd970751176e6b78d848bb335b46c245d79ada360a2eacd431ab1174e68d8d308ba3347469845cf9a3a34ca2e6c21d1a0905de63e81768b9731fc0bb45c998a631a22e3cc5518d517166158c3c8017002c60d45c3801630620b0c5c302c22d3a2e1cb4b16c5069e72d81a6840339640d341d79cb6397a0e5ce591cbd05e60bc8c02833705e4600400b82f2002c602417b83362fa20bcc5c3039608040eb817b02f22eca2e1c19b17d917060cd8bea834f39740d342b19c9e0ac2159ce3d056510f671c843c85df385417745b59c260bba1e2ce1107890f4e70783c4875336a41d442219b4e0882173cda505ce0f4c6d942e785ce37022d9cd5f0b6335242d7cd390b5b348c20bcd0d07af0ec467b421d999208720ffccc703fd078e66281e287ab33040e843b184360f541eb8cbf0762333a1ebc3d719b90f561ea8cea82ef) (ReplayFast.packedGroup 6 0x318463a488d810a047a445c88b09ad01be1da806f077907063b081c087ab1d841ea41cf8ec2073a2e5c7610b9505de3b0817683a31d840e845ab8ec216aa10dc761043512762c98157093a297c24f488b9506134a43fc4410a1e141a2f6c9e3007617b243ec0650c2605d2362c9170d8921e60aa84cd0949159e2c982328aaf301c3a08c08873327a430d878f07310d9e1818c6081a3347c69080d106cd14ce2b3855700ca14cc1a548778aaa21d653784e490df1dfc3c38a0090db098c11c40818102129a434c16f0f61005e133826113fd004600b801104a1219e29f826c8f171df43c584d48e9b252c4b189488e971d2c3a6811c90c73774371436f9a3e0dbc690485f8fc224fa42ec53d04d9215e4fa882b09ad214e2cb857f09b11d86641828d190105e63b08179109a2ff20bcc179182921366038c0917ea28fc5f946b38b7e0e0433746ad8d5a1acc090408b8466022c11a446f841611bc3af4843813a0a1c41fc233107b290411843bb815602b41dd47a791ca23ac3d3883b81620ed2113c9e30236196411342d785ae1452136c5a304d920e64f4818d02e920de3388675023920d60f581e713fd14a64f984dd151e14a23ffc11f06a6026c033c0670fea1ffc05e4833805a01240ec48319af635f421a8d5d0b5d20be4b489488d93279c39186c909c920b647e82e1081d019603289e485bf0b7c4f9482b90ea27ca30bc6170c2a0d2a414c6170c2a0c2a413cdff0789171e2e38c43189d208e472886111bd20862cb89ad0f89207e338867502e1205606585448bc3185435145df9a3e214469043a9875217820f1c3a90bbd07060e081e28337066c60a476182f2305a2f0c7610bc10b9e3b08de2843b0b9c6bb8d9083ff07fc34f821d1a0d1f2e0ff8d028ec707fc68042e785ce1d8a110cd9504411a9e2d489ea8a7f14fc4f7896b0d4d0a3614689e28de3120424287ca8ddf143c37846b5861e0dfc37746098b261822004c9670011189e31389e68d5f117437746438fbe1aba31bc50f12ae0e9230fc61f13d917c643885f08bf31d1432185f88c57062431b44db8c5627b21f8c5a307e10c461888814873f37e46fd839f09b5194648086b48c7f1d14328863f0bf1150e2e085428bd717ac4f1451d8a3a14644ff481d9362134240cc747096d205e4d689f4902b11b435548139b260882135c9f5124209aa407c61b0669203602e803081d7278c01b80ea901705c426b451b8a36131c2534805922626b426946d590b227d2362c6c505511b3e09f86ce8d371b5434d446788ce11a408d40cb8196278a2eec5dd0bbd18760e681e1061207b45f9406580ca18744f447ff80b6018411b47fd9af61fee3b18d8f05cd1fd60378075046d019e0338071046d1fce45d86e58e4e1b920fbc1f7000d0f3e6b883cf1ae51fc6010801f0d32278a3edc0670fb51a2e34582208fdf348468f836b0fd310144f747dd9a3e295469045b38b66087a197c7e3065d1f6e038823489f3186c27c47d18fae255c4a347cf899a059c363473d8e7a278a18bc3170fb627ba3e6c667025e04d41b947cb86e608cc03582388f93312c630423d8b26027411e43ab875627a23ccc03b03d206fa004c79900110d4e13183528f8f0e042c28572815f12e405784c08c73278c21089e3019218e23e2c9f50b46083c2b547c390d221b408e47c18b260b241d746e78a1a1b9a16ec2dd13c9136e26d89fe85370a3414d89ec8f73278c04e4047808e012c07147b7840a081c4ff47b59afe38046c98df104421ece3b08de08f6314c425c47ab8a62130233dc67d0cf604723d4c2c9076d1e9e47588e507710ede1de8a1d076d1e963a3814713d5027e04f89e28f471d1c4d8899e828f051c131833c8f43278c099828301c51e7e14382328f3b1f0425c479b92aa25223cbc28d04651e4e022802b03b91e263c480e3007a278a3c2c7c109851dee33c89e481cf278c3c0878513ce00ec07341b78f021e140db477993de1014694477788420e14332452781ca019c07342098a12149a101cc071812080c104811e80ff08cc03f823688ab186c22a43e7816e047a032c06507ce27ba3bac50f04ad1c166f485e30b6a0ac46f88e0107a610f4171870485bf1f0c16f89ee8ee705845b647718b021ba23b5c2290cdd1a7633a866b8c2a18f2334c58507690a6e33c829a82f71b345fa89e913ce2f840f6817b17fa304221dc43b0cd1177634e85dc843f19ac34e821e85cf1a7417345c18d9a17021eac69f07a9067e366869f0306067c68a41e38d3e078a1f9c6cd03060fcc63b41ff8d3e07fa2e6c69f0b99066e366819a8ecf1b340bd41af83061b340d741798d9a05e21d8c1830d3e1b341d88d6083a31b3434f818303a116ae0c186cd0d3e16aa2ccc6cd0306166210dc1830d9a1a7c10d8d3a8887060c36684428ecb060c36683f318e10786366818303c10736366818303990586366818302c10f8e366818307c631322e2c00b0b8916d621d85b4856710ec15943c588760f121e9c43b07a5178633585e08bbf19ac2ef42218d3a08821d4c69d1b320ea23b1c66b1ba11d863358dd28ebf05b427b475d93da0bbc3c7811d0ce211423adc1b5008a06ea1fcc3f913d91d5e0b7825a8ea70c0c63247498a0a382239fc35d08ae27fa39ec0eb142603a239dc86510ce047239cc0b1023d1cce4f3855514fe))) (q (q (ReplayFast.packedGroup 6 0x75c0d349978fc2250218cc4df150e0c624bfc6790b3d1f1e6a78df11aca25fa28bc20f0f8d010628b80408383310c0e040418082265a17cc67905f1270e6bd822093171f2c68b49019afa08820c7c98b06dd052e0c7814a8403342c4f78cff1202344c67a836112b5072e0e58200937b2e143568b829377058420b49179a2e24266968864920b356c2d748078b0a027411b45e199ea240219ac7bf0c8503fe4f787d70a7e10fc48f892102e203fc40385e081ff27bc4f4878f0436186c3df833501fe215a480c3df12b6242c2028d0b0b491f1622d85810f8923962c287c4917f22fc29c46ab8c1a15a22e5c38b0d5507fe2e581fe82ef05dc0ff45cd8b961732158c1770b99075e15881d683970ac40e545d592021752454c9011aa921964808d528337066c484417982f224220e7cc7b039d14ce6098904830b06142994857922e27b22d6c5ad13d915de2bb89f48fb3215c4fa421b843627ba05bc0b713e91f06010801d0f811e9610887a488d311640c685110de9085e23482168af316dc2bc46b588ba1ad234ec7d90d39190e432864280d301940344599915227aa044c07501110f562cc83d481f727a44f289030c36228c1cc80fb04b10e761ce89108e3b239438e49b9913a25024dbc091046509c65c28b8304e21a624dac381084219924d9c581096914566bf8d5b1ad10b5616a851493630a342a249a18316062408d47658eca0f52233c38d08cd2466129806104b5119e1288467042d22a662188a887e7356c6b241c187e607022cfc8fd12310c2618485828b331664181859e85bb195416e48078a7a27bc3eb8397100e15020dcc1bb142606e20bdc17b1209267e26a8a7b0a89242e695890a933727d40b888188c3b199c30e499988ea116c40c4997884a0cc24bfcd7b12fd187630e899492b32e145c189590d3126562538a2d094115e628f8579084e0a3c09f4169831205a24c5c12b01a126064c083d484e30014356426f98ae31641378270842f062410b46db8db61fea1b3c36713d525963f58964930b0b9c6f84981909e167a4bfc2210f6525f65f089e713d22fd40f689468ef3242c3ee877892f300d44f149779a26256a4bac0cb08a125ce09987cc82ff27ac148817e92e331e40e7423982ae08e24b5cc11120925964a08a991279256e694890a92b304ac3564947882e0c224a1c213042a046a499c291000d24c65208254887734b42eb89010bba354c2f18d69087524b61848c36909f0c242c345df9a3e34842ef884f140124ae67f8d12925335943dacd291216353a21dc7b50875249e6b287fc924b31d40e04923861230dc625491d8b1e27fa1cbc837023a18540784217842e05a212fc39704bd07de0fb84e6923724342d7491991ca1f8446f4917906e16b2488c11d0bf319542fc45ad8f1e0fe454084528b5716ac0e885ad121f0d8467a459b884e04fa2bbc59b0aee157a486c5a50b5920664fa89b1103123464f687470a8913de0a784f68f371f5c3cd410d97e627a4221810c904f178c3d98826919f0f14381427184e2047a466c073023d0436184810d043d0976130825c904f37c46ee8e011bda209c381414b829611ba455c5a90b46134a13dcc5704f631623b0c12902411b360b384f28d3f055c1eb443d8b5616b2116c9ef045a29cc28542e3887a0b8a2bac9f50aea166c2af461d8aea15e44ff43d78b2e26b424f421f919a22ac30e4183919e22ac4668761043e1a7c0c186cd07ae362a382c8d10e091c7e46688ab0e3d10ee468843a8b5b233c2d6419f919a22ac3b0819e87e722ac46683f28bab233c2ea42eb919e0baa0d7c8ab035d0ec646788ab119a1d841d845ab915623342d54599915623342cc44439156110a3b2c8ab119a1d920f0c8ab119a07820e6c8ab0399058645581608613233418443e3919a22ac1f145c5919a1712005c8cd001630ac61f42b191a20ac2171c8d105c5242e4678d3e921323346144905919a309a480c8cf1a811bae2cb8581096d0b964a789130fae0b921cec9ef120618542a4425f873a097c155455b93ea156c52284b48437240c375415f82be13da0e8c8cd119e22ac0e885ad11a6086a381c8d105661c0a47fc4750de923ee10789ea91e3180443e80f091db254449f48e78c3603ec07c48578e9e248442b48e193ea26bc40c48db829e159a46cc94f122624fa05bc4d11536215a044c0b70112047a46bc605024123560ab856691a734243ee8d0a91a339243538e4a919f34d41c28d3688173144205427f82861a9c363427184e227aa13dc27f04f6047a0b4c14d02d1233660e8211183d1d4e4f58c43189e1d4a108c21113d5128e2538a310945232e1a98438917b1e3c38947ed8f6637c23f3c7e70fda0472322c42d117906460c886449193167c1ea48bd807a0cc211dc353023e026c11d48b98092038a45bcc2d060630d43e442398b0208e245ac9e3013210b439e471782ae0a1c38b44118826294c20848b390b227ca458c11d0f86153a457c14f028922b64f7853706260d2a3b9c77311572d1c0658b48915330dc62583669147186c481884091431d8c68b489f8f22280235bc5110d6d22763ef87e502391d160ab88428e871d0c3a2811c9137055411a4899855e27b244bc193032a094244ac4330836103a449c9e7007600bc0d94891823e0b2413c444d93da1d1c226488f8382) (ReplayFast.packedGroup 6 0x16fc44b82d30422160437489ea8103020424f45658c560cf2169c9e505a613de40d89f285a7278c4f282d30f02273a169c05308c2166c16985370b7e207428384f7068e27c432c856504a200cc37883f113d515962c085bf08c21ba44f542d385a61e044e742d385a621ea262c2d909890b4e2c085bf0196225429b8461103a141c286820905a615944f58535002e21fc1f842d388c216fc16989ea90ff121419e42f38fae0bca43dc5bf0b02118443d820f13d521ee37489ea903b11842df88970b0227c437489ea8e170564385481b90aa25fa3edc16f13d51ec615784b68f5b0c444eb479785d6175a36fc091023518ae1a98369002d0cae3c3832a8c2f1964206457780aa094a2aac7730dbd138614687968913132c24084851429120e39384e688f321bc2aa446f928626ca1b8c2d9023d07de3d68a070a9d035629b8313112e141c28682090716160432d832d041e0a742bb85a104a2196402e8031112a15f400b862f0dce283c0a080d503ed014e189805280cf0d4c033811e865b082c457432988f229ec23b430b82360df445742c186a604d400b429182de1eaa029c05313c5097616f852882bb276c08d805d04e502ae0f9811e814b015c185405985220972029c9e508b227744fa805313e616f42dc815d13aa0cb419489eb02de216429b82c106fa22bc08d8659024a02444fc837113ba27d44f9805302ba274416089d513d60df4457811b024a0cb41948659012227e44e7874f065e14dc2cb897b13b201642098055014a0b7c055437188de0dc4455446f8d8e05fc3e6862a875b0b7c29c432b91de1382192c135023d02f6363817f0ccd02ae3a7889d0c860abc41b8324814b02ac5058a09091e09943ed839301790166048816f05c20fb41bb81630a520b7c50587b1091e092419e405388b227744f589b702ba27d44ea832d06520cac29b86f503260294160887f0cb20494332840f00b2014c170843713f2273c3a3874f113a0eb424784c70992122404589ff051608ca1d6c9cf0e9e05bc50587ab05be1a9c3218529106e191c348871282bb120c27e815c865f19e447e832e82bb05744f1432f865e208a0aec15d13c90e8e4fa8747103905764ee89f513e621644bf895502b90af630b864682bb27ac1d68211115e120c2de85b902de05742d486c702fe199c21983a282bb27ac0b78537075a27744fa875113e6120c42c82bd08de120c4f583ad042222bc0ae83a288df134c1b8c50302e224ec48f881f0c7a1c4c0ac887c82bb27744fa89f310b210cc17087470ea21d3c2de85b9059a14dc23782830cce282c16f872f0c8621ec0ae82ae857b14dc4f580ab075a08444ee89f50e8e22bc3a889f309062164146876d057a0a3410889dd13ea1d1c45787510e9e27cc42c846f07450af6269837113d6120c1f683f502de08444ee89f50e8e22bc3a885370a0605c449d81230c0203c415e811b10fa02441bb824308710dc60b8893b0246180407882bd02361984414809106e2232a237c5970a6e02ac2de85b905c210cc1ee83f5103621ec397846e90370b34508889d103511be505848f14290eb64f5816f13ba27d44f98859139e1e041468a1713d605bc29b80ab090627744fa89f3139e1e041468597111215bc2d480a313be1b1c32e848f075a11ba50bc4d1013a16a4363848f09121e5a50ac4c9098e133433380170c5e08c404b82238446047a3cbc83d0f2d11be281846f07450eb60b785bd0b7210cc1fa8667002e05fc118820d06fa025c4ed8033023d0e8e1d183ad0586284e32c841294231b6404e49a993e621640b8881f0caa12cc44084de815702cc0558a0a8907120c4f144e193521382241c9dd090626dc4f2448393ca11642414a0d8afa1c624dbc9f513e621644bf44838a6e25544f589dd0906084445789f50e9e1d4444e82bd0cb22832241c53712aa27ac4ee89f513e605bc444856f0b52028c363848f09061224283819513b6273c146878106fa26da052c433112a0fec0528658857b1d1c3a782110002028c15e82af106e191c505869d0c02019424784890cc203cc19e837106a5201640289f4911327cc4ee89f510b20b342688395103e220c444815d096605c2507c9ff002e0a0c11b4a0d874619ba29ac5a7053214d2505c16f097d282608f822506af015c1ab4a0785be2172488c703078a1b8e6f482b90dc5091e123891093b706544ed470b82861c2c0ba4a0580aa046a178c2a905e2056c252462b86520cb438c4213842618aa501c6df0e0e25aa4fec437081d27ee437838680cf025c0334325864a20a431e49f9851a03924fbc9eb0b4605bc129475793d6168c3ab49f1841e27aa3e4cc350f92249236fc54312d61b7c29944f78326084c0b584f693c30b7c26e49df82ca133436349d984c6276212dc9eb02de096c139805706a5277623085bf062614dc4ef889713ba141a4efc9eb0b7e083c2c086e893bb27ac29b848307e121fe160887f13b7064c08d49d982aa0cf24ebc6590cc9275602e85fa83df07bc0fa811e93a7005c19e49d18e8e1e044e7c54514f613524e6cc61039d272e23a893c937324844dc49178ec6245a13ac27509e5263e4c7893c9393006c00c801d0379271e69685d4938b27bc68484051219172e4f78d0b06c225da2cdc30f0b9504261438108895314440ab85930951075e2c7859a834f)) (q (ReplayFast.packedGroup 6 0x38a0f9c72b03e627a2169c28d04221512162c5110c4d0b0616583be857b047c1a986cc853b0dd41cb42818ee617045fe896b0b3109de6218764837306e44f342678122023212ec67108a1096e220830a848733d44e2420393ce0b14101886f10e9080e4f382c508f104ee1b6813a8157301c604820313ce11244f486e10155042608489e6844707a402b831e8403147c36e41d79bd2377c6f68e0312210726065856c835f0b7c25c417f8c0a1cca003c313000d03562d18280800f03544fa80070f0205fc46841a186e60b64261417f93ca03544fa800713e6216440f88188273055426684a0817b27d44d6838a814f05c43cd4007800e2792029c7d50e3900c64ec8066800f278c22c89eb13e605bc29a803101aa27d429b80f7000e0684108874f0ea2014c2d489bf138215bc05e82df0272136c4aa8643113a0cac157864714021804414885106b61982029c0d513ea06843a8874f0422001c07b845913d627cc42c8535065a00c4029853702fe03544fa81a10ea21d3c108800701ee27ac018845913e621640b78535065a014c29b8509065e06bc284821108b214dc0008311014e0abc505869d09961204242856506a906be32c81af05be0b6417b88c1039213042ce80d513ea1d443a7853709da22743218899112a1424278862f11e106be50584cb0902121419e83530c560d5a0bfc8050946131c264817f019a106c3e68955113a06bc16f82f70c862304157873f08ae18041b58660835f1d443a7889d12aa106c0d78001066a19641aa836b06b6283433041c989921204242817f067a106c31582c108ad06be15e82ae834300c44f584510f1e056406a89f508b227cc0b7832d00a614dc1a381a10b5215bc05787ab05b606bc0ae820d04b506864f5803101aa27d4228878f08b227cc42c85ff068e056400380f70a6a0cb402984d70b26068425188790996072402980d513ea11644f589f310b213441968031000e11442ff878f0342128c265859310f2135c1a38159032a06bc0eb805700ce0df435a41d793e622b4481869d1351072613988ff00ae01741d78067012e0df418883e107fa0b4c07441af832a05bc22c832d095e0b6c32c837d02ba15dc12141a18f1e05644f984f109da206c13983fb00ba08a2003c0f701aa27d44f5845913e621640b7853500a614dc1708433000e084405e86a70b3a05fc50582df0a52058c02c86e7100a128a003c43301ee27ac06a89f508b227cc42c85350062014c29b84510342056402b805d0682282c2b784c70cce0dcc26b8017050609dc096848906fa001c18881c307da23fa0d0c05308b227ac19681a107de0c4432c41a1806211440ac878f04e627ac0188347032a11641968053048608a20bfc4c70996133433380170c5e0a0c13b822281ef14342dc828b03ad00c622c8030811b055c3cf40318062279202ac6df13f100c602980cb0062084406a89f50cea0abc636874f0e76310c4f5876d16ba278c3388679103e27cc21a8d5b02de14d415c8de9060630b43b985c102f230e46278c650b8a171c4b881ff1b0e38d44fa853712aa0cd444e86431a16252416f879d0f76282c2b788ab098e132c266880516da165c34c8dd7035e280c45b89250f96345c2e787110baa175c2ee85e300aa1a7c1eb8bdf02b61c7c07b84e50b0e1c244648bf5040222a46b48d7f10261ecc6f88e010e060f143718ddd0ff635ec6b28d510b561b4c3b083a680ab14342768485112a274a018c9eb01aa27d40b7853513c6015433c8a7b0196207c14f8395051a1a9c3d580310a1a13b444a8488806303544fa89f310b2207c25b805307ae056c29b85070b721a7c1ca856f05b60b7c0b786a70f5629ec4f1829f0efe1e1c14686eb0cea19c41c685350196190c41b82a90062033409c841b0f9a0a9c38c80e90afa025c0d0879304f100c60b787ab0992197419680bd0c5e0df4106815d00ba00c437f857d0391015633c8675019605fc04680d513ea0abc00089db00aa014c4f189eb01221d3c39d82110a6a05bc02c8267051614dc2818643112a0b7c3338a0a811b03544fa817f00a6278c33a82af0002276c1088679019602340b189e313d614dc121853505060a2c14e89eb02de0b8421980bd0cce1a9c12e84be84cf27ac0b7853513c614dc21c83d904ce106c21386e7017a199c25186a710090f6621c803f04ca0d4c1b982d9097d05fe06580d500a6273c14689eb0a6a05bc12184b500a6032c4e7828d01aa27cc121816f0a6a27d442c843307b20fb40bf80d513ea27cc0ca853706fa000405388370ade1f620bfc9f50bfe13c440f83950dd61a9c0bf86ce896b12d40ca80d513ea27cc29b837d0002029c41b856f0fb112d64f18679019627d4281881f081e22541ca84270d4e02f21c6c9f510420e2e2f984b685a704b43e6424382de14d40ca89e30a6e0c444ed837d0122023421c824304920fa401f841b084e02f214ec9e30a060fea06ac9e301aa27920fbc14f0679035627b86f105a6084423085370b7e141c06a87470abe27aa06ac53708c21bc42df85070a1a255c10484b507160e341c782d3042216044f5832d02361964091889503ee035414e857514361684507455f87e2168c240855e83ef1d3c3a88991113222740fb481d829e046a25ac58105a6084423085bf096a15cc4c18993132222ac4f546f188c2) (q (ReplayFast.packedGroup 6 0x26544ba82c30a3e046a0f3ce0913d2016c4358313008e20ac32d89e30842118a0dfc5bf037d07763a38e09062627a44d784d90b7e06fe230865a835b017403287471c12063418987e50cea03c44f18043136206c44d784d90b7e26d406381ac8363278c2108e090a22214c23181b5018205344ca82c3044d06ae4f681510e8e382402d89eb008e0c444f4818d10e214dc4358859152e20ac18f81e5139e06c441b8621035506c63a381271c120c4c4f186290842063429b885308c6196c2df84d90eaa0aa438589750a3e046c16182d500de047a0d6c4410cb506ae4f48e0902de20e20a8c04713d6216441589e30c72108404e82870c8104164f1809d08420f64304897509c20ee439e81510a1901ae70489e9008e063443889ed00b614dc4f58a9700d60ab415789d1139e170c37683d913c60aa42708421028606ac0d8834903be05644ba406b80b627ac02389ed10d6216454b882b13d238240c685370fca180433a80f100ca0c7c0f281ab035a079c0f5869d062227444f183130842210c04e84150b1616441ec89ff042210cc11d83bb115901a64f38105139e1804157404793ce21cc43889ed13d2382402d853710d60c4c4f5882b13c610844f2809d00d60a340df815914660774023803f00ae25d43a782af00ea20a41fa8069032607ea0eec06b10b2279c4f6882b13c627944e8842103ba18220fdc31f0f2622e20eec28d10b2278c04e886b0842382402d831313d227ac41584630b260cb439282c90586138432c815505ad06fe035828d10b227ac4f3887310e227b402d882b13c627944e8809d084227a454b81bf00ca015c02e807512421d3c1ec83b5077202c41a9823705860df20dfc9eb10d6382402d83131056278c21089e90a6e112c13985990a060b0c30b4075823a227441b863c80d727ac4f3887310e227b44358e0900b620ac4f189e513d214dc33689cf0e261d3c157876f113a18f4032844b00d2140c139406988420c4c35a861680b727b454b89eb13d205bc4358859105621c470481bf0e8e016c4f387810cda14c415d89ef10e22164415886b152e21cc0df805b13ce1e044aa89e900d201ac03a812913ce1e044aa874710d6216454b882b0c020ab44f186c1102a139427781f303f6047c04e855e80eb138c360829d13c901ae4388873037e2164415886b152e016c4f389550f0201ac4f787d70d8627ac33687471c12278c0ee881504fa14a403a42bb83be0f44065852913c501d6032827280d7279c37b85fd0e820e1a034c42113c5016e3a389eb13d205bc704806903d2079c02d8747038e18844f2881f019620dc093885313c610840f281e91c12147c2fb8629081a046c27e82bb079a182a02dc05b13d638244f4818d04e6019429889ef02de214c22c858d1272278c21081dd05420b7c25c8a0b0b4e199c1b983c30c59016e02d8913135e13642df846b0dd20864234405b93d207a4704851103ca116444889eb03ce016c2d3859d088a278a02dc4590a621304031805b05a210642de846907b6113a02dc06b00b60952031c07500c6095220cc41f0832199a222c5110842026416883c3106a0a3c2b243cd858601ba0eec90313c901b6164899480d338244f4818d0e8e05bc29881df03ba0a64336862113ca274440f80cb106e278c2778127037206dc01a803b00d201b422288531c12278c210841102a6278c210851f02360f3416180b907790b5e46680e8837f06fc21089e2837f21c44158859037e125442c859313de06fc4f3887113d620ac4f289e30c12027424d84e105ad12564f289ef13d638244f489e708b20cb42c989e30d3e182404e82c305ae1c942708659092a055401f857701d11a7e14689e713ca0b5e4e7869d055d06fe0df828713c506fe70489eb0b26055c16b81570a2227a40c6816f0a6206fc33084a88cdb056438989e48cc3098c0c341bf93d207a43c981be8be7055c2c9883d11a90b5e13282d68953116408f8373059212a22d4c5bf0b46145a2d0cd73079e19b220ac5bd086e10522ccc9e91c1214dc22582730a061eb21c8c9e50c2619d41c844639c1213f423284630c2d021e3ad80868b0b0b2c30443e785a2024c04c811b023e048c3d4817110a50306247815309160edc03783e68113055c04e8593054a1c9411880c10172022401d87b7037d04b63e68973025a0dca2bec5ed0bd60dca2bbc073112115d622c8667054915962dc86dc8abf38243e0891307b220ec1dc45299c12140c3a4866e8a3f108404982350e7a0ee4286c0730e7113be70484ef09da19ba11ac42101260ed204dc09b04690b5e04d823085770aec16b44f78586128225ac85512fd00be0ef802f02e912262298a8108a112164f3828702ae042451c81b288f328e40ec442f8cb21cc408d4427922623b215bc2db056d106e16c885c87f735ac2ed85dd0bc616d40d382e307a638046f887b310260f861f98d8087b3165c2c284d887af253c49f43b197e627a44f38bdf0892251a1d3c8c3118e28021cbc9ef0a5e0b6c1a54183876216cc0c1838d886a351a0d0c1a1023d0e2e4f687470bdd0dae140892486c705c44aa882e86b735f43fd4357851a170c119434783f607621a0c28d046d0cbe1b18016858b0634162431193d2063429b822286170a1c1a9806702a20cf206ac0d513e908062178200825f278c04c842b025e) (ReplayFast.packedGroup 6 0x16964fa858108b6083c06a458592b6242c46985a4885b10b42c2432185b6217204ac09506410de6143837885bb0b744f2464d82ce133425e464993da1d3c1fc46418422032c1fc463d8c02138a040c2cb0a1e11640408279044a1912316c0cb08a109a613489ea874727d442c83a288f311e40ba46299a1627bc2e785d3121e1d8a1b2c365065d189e4f48bf3089217e2309c75312e1183e3c0897913cd14b6353855309ad1496292852d13fd030606085868ba300e408f40f181e208ea2ccc5991ae111ce16c84cb00d5084e23982128b9f173c2e888d31a2d115622a89e4882f1dcc20b447782de11da301c5b70b7627fa2fec9ef0fae19fa21dc7630ba6345c175843a86cf0d9c49245f997fa25aa2e1c20f13d516e645988aa89eb164c4ec4457812613d205bc6a71056156405b44458042008c00e857f08890f0e1e184568b5325a44b245a1989e31922cfc9ef1a1210144bb458b92d2162a0c0c53f0a6e2512030c77d0301011e4f5816f005e1d5c4fb8061008d166e3a186c488ef27a429e8174814b27bc112853d014a11da255c4ab13c913e627c89f48b330e9c6b9459182aa21b22c6c9a5137e13422c5c80f13d115de3c085c311b515c628786f48acb0d4418f44b390e612ca2afc92102e20ab425943e98b2e15fc18f41318262026407141818f1a06020afc9eb02de0fa20a4c14902bd15260ac857113c914ee0a7875e8a53059c26041138a92044c27d418f9a9e063c4ad451f8a4a131c03542018b720802286c3810c05095621086d880e30aec4f2405f80be01c412a44ff93d214ec0b78832823b04743df88b0833b08443a3819c89f3244c27c4319863227ca27ec327000608ea023c04702ca047a27cc9af063d0ce619c806c89df05c44fa44d993de212430744c385920f241d9449593ea15fc22d80d48913168c22d87ce88ef1c6c08f446f9262094a231c7fb089f24146be444b84221d1c1f3444588b601b608f837300d910be0b886b0883f0a342b644198a220ce220ac9e90a621c52208c16f005d0f9e14386b883cb279c0a981e503710f6e027811a81831dcc060409b8b26026a10fc71f043e279a077c879149204e2070c0ef01c226f44f243d9860627aa1e8c11d0c26193a07fc0ff13d9066e0cd8c0702f21d9c5f08bdf147a3022034c06913d90f3628f89e286c71f5c1b1415d82ba27a21e5c20f0ee10eee23585a8850310bc4f141e183c20a021b5c1e106d50ec623789f4873321542cf439193da1e3412e4223844627a21abc78106ad0cb64e889ec80b301644f5405390aa014a020c30700810cae47289f4865314fc4b6431f93ea136454b84b6862b12244f642b7933a27d2147c2fd056d080614782008623257c19542d788ca0cb216ac32913c90b1618a86808577273c4f642a18f8a27d212cc4710b35095e42d85f8847716846b8423789f227ba110c01d003202aa0fdc023003e02aa0f5c45b07e1079e4048cf483bb056412941bf808603920ddc28d007d021e2528087037506d61a884d083631e2c4f641ad92260f5a01cc35500720d2a0b4c15702d106ae48988e082d3148412b410d844235ec6be84351a8e16ba078c12b064d030608683b080b71ec44fa404783be00bc446403590e22164415887313d6011c01a80c102d2032c0d589ed13ce1d3c157889d0c0203c402d41ab87f227920b4c9e3084202740b48a410c12292c1dc81ab051a05444f241ab816203a401f8073023e0554118416993c6027421085930c120b24082828d13ca054645e89ec820b278c01f803081f725a43cd40c1806a279c1c5804713da1e3c4f2403593ca21ac704803513de0c4c4388873008e27ac42c8a971056278c31c842113da0274143878f0e26030406788570c81030670489e313da0a1c04e842102e20abc4ba86b3007e13643ac8104811337fc71a88ce806b27940238a971206186c0448921019e1f5c4b4803510e227ac435882b1c12278c21089ed055e1e3c1cc897510a610443a284590182278c21089e5120622943de84770d5a027439e40c18542228c32483130eee0d0c20a825900d616e4389812906e604b407340898fae011c4b4803510e221cc08e89e5120627b43c788370722229407d406b898628dc25f403593ca21c4435887310b227ac0238e0913c620ac54b806b13da0544210818d0f1e25d4277841105de0ab4093803513c61e3c4ba8e09031a0c5c18984ff0bee27bc172836309aa0ce414688531392147a01ac6b3081a135426c85bd0b7213f41468597018202243c0803513c60b0c0b484a6806b272416281ab006a22420d5c597051a278c4ba84210236089c01d81050a3e1e0431341a98f22194201ac0350a4d05a6096857c81830a344f18975084203020a8c9e30e8e027414385f2818326bc04e803f020901ae490898d0eba279202dc61313c9011e4f58873105621c470489e900b60c4c29b89ed008e06340358475127605c4490898d024605bc357851113c610844f2881f0c4226c443e80750c9a010c11381b500ee05a2035c9e51c12016c4f58047062227a40c6887313da14dc435831310b22a5c415806b02a21d1c0d5805d035a0ab409381dd0a22214c0df84d903ce16f427e89cf051a1d544f181b1058a0aa421081430182108470485110352127c16482c3023e0f9c1e58444818306ec0ef80c102b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c19d84128447088c4898475065627aa111c46113e620ec2b989eb0642088c10b8658844705144f2822307ae10fc19f87e50e1e166c42b422393e620ec230857313d627944da86190a7a088c2cc432188e20c8230cc145129e27cc41d84610842062419f893f04321f940498743057606ec2ccc5a30a7a0b141c0821709121fbc22d8219034215840474573828a27bc4a787d7127d12363be87830b3111864f589f310760e044f3878108c208443a3849488c3267c4f2439f864e1cd439b431b99ea0e7a0a2c9f3028a16fc41d4219858a18620f5c9ef120613ea0a2c145107627ca0a2c46113d614c40f581450432225c24386f48433083c24641458a62168c0b78219063a0c6c246825108fe0512246c53103d6168c246857290ab1a9c4f0806a8c331864190811a90a719e43ca83148c97037407845658fae192c2b2483580ae1f2c0ac83148d6727bc35184fb05be1aca3f7c9f50d6a189424a405f80be17aa2f4c18d0c5e20d420a444799ea27bc6848405122d097e4f7825f088d0e7e67e859e83af1ecc6f48df10bd235ec3fd882703ae0e7c2d987ef123517be032861b04e505ee2f7817a808f05640234843922a0cfa249cd0913de262c421447f88fe124a1edc6a507b52146625832904e224b22e5ccff1a26172a21ec405087901863a3806084d331641348c56909b008c01080d081bb036c06e836e9093006400d80d0815f134422c86a7015d210e2028908907727d43a384f8826304c44f1405180a2152a41ccb6d07a909c60fd82708cb7105c427865a8ecb279c5ef86d30ec920c62c28d4e8e772ff439d482b8e8e27d23cdcc430f3627aa410c2c508cd10ee38d86f112e210ea40dc7d711b1203e6a38908900b256c2e747e992aa25023f3c0cb0a891f5603783388fa701cc168430593be068215fc305057d1cde39b83268bab262c2ea47cd99fa1d82123c615048d1e6e496879a861324b418447378e6e1662388cc350e2105a60b485e08f9705bc29e84788f930cb44fa47618b061d823e2c961129a25023e1c4cd08b6059c2d184bc8f7b032c2a245f18fa617c2280c4750a0224f23d8c95707490a4e4ab82928583164c16047af92ae144449f44558f1e11523d6c3730ead17be3c785ef17c20c02211c9e90e4e108a3d4c9eb18860c0c4c0418f9afe0f841e7818e8bab242438685d48f3f0c0c3e4479b98961e66181888e889f113c3fd417f93ce257436486e502fe04823c5c52f0d9d1de643c88908eef27b433c85ac8cd3027433447738f0213823adc593013a13d40aa82630eb507964f3851103c9019e010801f00320a343c0806713c51dc64d0876f87ee27a22b1ccfd0ac5127e0c68798828b003c312814487bf33fc1ef430d861a06540cc444f893e113a2f8c7af0be1034606887e88caf031c3b540b38cae02ca3b6c3010c4e2f823b2c9bb109d0e6e6b8823b0736098c44d468b8f6608ec34546fd97e61bf21fdcde907f51d8e67e85dd0b061c143d988131afe35a43b0c9090baa234c689434d93c61d443a7889d0e8e08444f2881f0d62279c1f3404581e6293c1a6402b808a00ac0ec475f850e1ac44f3475b85a608c22c4c58912391d5e22c84a28a6708440ac845086030c044b58533109a105a23cc47913d11d2616f84fa84ab027412a4741919202ac427473f86061292304c4210c111cee4b5870702c11cce47a873191c6237a392c84f0e0e0f4238fc6090b260b0c270814f0cb111b62c98842821711b416d810a8e3b14bc035436d93e6194c45f432f865e0db41a9462b92e218a2197c32f0c551c6e25787528e2b105c42744a59882213a17ac9ff002e0bd2250c4a514921282388cc4b139905860b0896b0a6621344dd46fd8dce2ff4299862717c226ea309c5c50c251bc625384af0b8e1d4c37845d59a5e21922e7cd2f1151170669785d48b0f1f2c2e745838f9634622b8c7630b9d158e3b18d18839f318c0e7454398c624920cdc19b187113ae0cd8c3a8017066c005417982f230e2257c1791875129e0bc800a843f087c2c143d1843e161a194c21f186d0c063b9854283c31dcc2e0416182c2150a0e0ca530ac502061808080808f011c4f4419988b215c208ec7e70239045641b83d0820707840e040a98dfa0454081832909d606644b740a38152028c25784a68aef0a342bb453b841614ea1e5c45b079506ae0d589f489ff13fc4f6470b911627d220fc0cb083d1c0e47e87c311bd1bfe2cb86ca8c27171c30946f780e60eca379c7d70c691bc64b881768c27184c0bb46ed92aa1ba63f0893e874325a41d0458b8b1627a2373c1610b811b86114842c87cb244c1f246df93d6310c18185a08dbb0b6c07946d9833630b40058c390b8d1b3e22c84728d9b1ad432c46c58b2e160415b46c3851a0aea27fc78111a10a6609689e913d60a640b784ff00be0dca360c87713cd10c64f1843101d1158e10c86e88a0f14440c88506881b1094183840e84cf227435840b38aba158c2064015802a00344a18266810f02cc043449f8b6220c2059c0b3093d1ae60ac84508d67219c37946ad97ea066c005817b1876171c4f489e30ee625f461b840b12e207fc2e985d51a5a345c3b1861119e91a7e18985bd13f91a06065856c8cff05541a9823c8cb70c0c464444f9a8e16c422745cb8b961de44ad4567813a159a327c82b13e9) (ReplayFast.packedGroup 6 0x38240c681e504761a646bf8c4310260f5411f8826819b0ae46eb821b0d161c1201ac1d30842351c4f2804d13ea0cb44f3830516ba017c4f587471b0e05144f983e90352342c1238511062614d4100845902e60ce404c8b6d006a1e3c36189750bd604b4039829107720e1429640359bae279c0c681e50476356c0f084a7095e171c6368cf505622f8429e86cf0d320ca420589710ae20bac2eb85dd08b227d41f48511067204a40f6816f1c6a2fd411a836b006a33f43e6852d1a2635a4621865d0d8e063c1ea84c9102617842f48d4f019a35940eb4247809a27d43a389f307d22794196805f13ce0b144f5824708be18ec36682290cc20f32123ce090352342c02689f50e8e05144f983e9063e074c67a805f13ca0cb44f384211a8e0c146368b5d13d6356c0b78de91c6a361c11a878f0b5a0bbc0d886c3057625d43388755048e10fc3ef870f0d29091e4f989f50e8e0c7c3aa8e09134a26ac0a283e91a8e078429e82b91c6a375c3a687af127a0ce43878967091a17ac04c82a90d2a177c03982ad076610ec29682cd0f3a153a11fc5e10db508d629e847303c2129c25785c718da0ac44f381ed17c2356c15c8dd717ea105c5b6892d081625c42b882eb043608ec03686990bae04a41b585dd19fa1f343828d131ad21ecc0c78812843719844f341a9809a27d44f98747063e26944d5814507d22d740f084a713ca0cb418284af0b8e31b40e98cf50562017c4f384211a8e2f8429e89eb1c6a361c6eb89030fae06a421082c50a7a05bc52f845f0c761b3411483cd0676061c25d8249047e115a0d4c47304de086c0c68511062614d410081e502e6224434c809916da0ca420589710ae20bac11a861b0f1e06a44b481b112ea0aac39e8841025a091a11ac18d0a7a05bc71a89f5046a00d426b852d0ade19743638343068a0cdc264812d078618c210dc53d08e61f740f084a7095e171c15881ed1c1218d45fa821b082e2db434c892d06d60f8c2058cfd139a160c2b889c70469091e16f871c846b2db45fa81ed1ab614f415c8473043608ec34c85d706d61d8a10dc53d030e1f3c1ac8245068a1f2a0e9c9e5009a27d4196861080bf01344fa89e500be27cc1d1885904d6206412b89eb13321a9c48f81d313de091c40f837503bb27cc4e089bf13de240c3a3861f057603fc3c1856f05561d220e9c9ef13e6095c1ba893910d20b7c1ce405f843633d40ee805f007607a442481451a8e27940268e3513ea361c0e9881f03c207b468482b90e8e375c636832d060a16b45f084af17ea1ab420b892d0432102c67e89710b3e1d846a783fb1c120634288823483a7279402681d313e508d60db8544843707740a285210596127202fc1e1094e27bc02f840519ea351c0ee81ed13ca34240a282b91bd201344fa8e351b0e375c636832d060a2f8425785c70562174c175821b103e16b45fa8417125a102c4b88447043233f42cf8d4f1ad60fec1f085db1c12204c0f1818d03ca209c11d87fb1af6356c6b2421b93ca01340e989f284330cb41828c6d0f35074e4fa8747063e1d6415d405f83ba05141658521093901060a282cb13de1f5c4fa874713e60634183804108d2212c02f881f127218842f786a280bf16f422c82010596148421089f50e8e0fa40e9805f075e04b41fe88b483bb279402689f50e8e11844f341d590aa13020e9c9f50e8e0c7c31b857a833b11d431d83e9070608d2041c9f513e6216404140ed89821bfc250408393e60e8c4cc86a70125017e16583e90c6e01bc13c404d93d605bc22d85a30cba279402f86c70642106c26481d313ce15e410b8821058a086432c8625011e024c3058057007603b42dd812d01060da4301862f050a013412940ed8c4a279c10b85a308b606741f5848109161b0c0d9404d809a03b20e9c9eb13ca0cb4150405f93d605bc2d1845b13e6017c4f2825713de240c0ea80cb03a627ac4f2832d0541074e4f3821b0b7e16b418a81590f2a1e343eb81d30e8e158407f881503ba09b423c878302c60b7c03282a30226069210dc9e713d6032423383ca83ab27bc4f585a308b627cc02f89e504ae07542df85b70436279c3eb81d30e8e03fc2b986c307e210842be430597c20c0210dc9eb13ca0cb415041d587020f2c4f541d38afe170c2b540938a7a0c1202fc05f13ca074c4f382c50702108422d86b513d61fbc2d182170c4a1d1c28682190d9a166404981bb0575074e4f581bd8afe0e0422d85fc80bf11c42cd89eb028a27940b785a3088a116c4f787d70afe0e0421089f30bfa0ef410d85ad05be1efc065867504da1f0c3a181d503a61b0c02f81bc877b27cc4f7890302de168c10b85bf0af2116c2bf838108420cac3a385610d860aec3be8783097a15f4065897508061964310879503ba0b0c3118163077a0b7c25682a308f20e9c0328112897b27cc4f7890302de168c22d83f1097a14fc07f82df087e263c32a898909b915f614c857c8bfb0cb410780d489b327bc48187d709b201b419c812b12ae1f442fe863f1371186616186248b370e041e589ea8ae716b440f863488e3279c22d8471065a2792238c32b13d511863c082ba87af23144ac433f91e61cc2111c1591231051619f8461058a27cc41d8381028a244c3f789ea828b088c0a2894f10bd0cfe4f5833f08ea244c195433f828a27bc4a783a48677)) (q (ReplayFast.packedGroup 6 0x3ce4f782db05fa03ca0f4c02303e60af20f1c50f0f5907761b984c5023d01366168bdf009a07720efc53f105107761ec888e83a7212432541cf84520b020e5c4bb14be12e204ac41d01290706616890d109a2124068827b038106de5f981b713d107063f881d0837b252c4b189968373273439f81ce836f279c5ef84490e2905160a28d4e831b244c0c6409b84ca026a044ce010111068e6ef82e2833b279c193895d0d9106364a889448317342421e89ee831327a44f788e713c9061e1c083ca812b0e0c04a417d83c21db20b4c4eb0ea5022615f808882a70d7c3224009938200220a2c5cb063504f616d84be822f19cc1cc411384d6069a088c971131503fe0be8120819b0cdc18040af9c120f4a04cce010789020e33b866a80df0f241eb406387820f1c4ff40419a8e1ff41ad8d711ae60f3c2d783c90e82090a01ac9f3006a010425a89e480c3160435d4041837a279c01a89f313ca19e4020847508b2116c52f845f08ba27d44358747096e1c2c4f589ab0d4e05bc031853d09761f8439982d908420b1404180cd023e182c0ce815308f606e4280806100de1ba2031c9f313ca00d433c804108b627d422c84750e8e27bc30f806280df044415340638fd627d4435870b13821ccc2b24041828a06f44f3804113ca27cc03189eb0d6a1d1c01a80cd058a21ac210877700de020c0c4817281071b34114833a80df14f4239816f023e182c04981870d4e09142ca813d03bd018e02089eb13ea168c24481bd13ce00d429e89e50cf21ddc11381a108420b141c08328808300d44f28679037a279c1a1874700c614c40c68511008200ec0f481b713d61ddc2a38410808306f45f0876713e6018c298803513ca0d0c435814513ce14440c689ef060212bc20284190e8e342415c8de903da351c6eb823b13d605bc63687771ab61ab45fa85d7082e24b4205897100de010467a84470d1e078c2f18c430f3633f42cf8d4f1aca270c3f68e0104da069c13583c50dc6377410e85af0486020c5ae87f11071020e08f83390b2e02ba037c57f070216fc0e086f480c706f44f3806f007627cc4f280350cf20d0c43589ef0fd60be421087470c3e044c0c581890576020c03181d304521e0c2ca89bf022e0264203862311c60b7c15389610459026604e81ba80c70d0c3a3803513ca19e430f8777037a279c03781e9007627cc435806313d605bc4f787eb05f210840c581890106074c36185490452000416183b5013e12cc04c84070c46238c07f82df0aca07644908065053a200c0f54113837a01bc4f38287139102662f680ff106501be4f989e5006a19e41a1886b13de1fac17c87470c3e23a4471806f0b2a0a9c4a58961128101be0de89e7028a00d44f28099080210246a38be116ba0c043b3806313d61c6c636897103da1ddc5fa84170f36124c378830505d62db46218e0908420ae46f48dd703460f3c3f8806f07aa0b2c6ad8cff02d2090c3478112834706f44f38145006a27941a189f310d61ddc4f58747027a0772089cd4f0b620b9a04cc5931a8e06f45f08b5d06021d9c4f98145006a279c4f2834300c621ac4f5871b18da25c40f6877717ea105c3cd84930de20c141758b6d188638243a382b91bd2375c04c838306fe0ffc6ad8771055a07741e787f10d1e0f540f18cff02d2072a04cc9f313ca00d41a1886b13d610843a381bd13ce051408986c3027a02643e985ea82270cec08981a283bb27cc08981a382de01b41b9818707560914260413d83160ce41b98a2d034613dc04141138a7e1362031c03513e60d0c43589e513de1fac17c88fd08421d1c33c81bd13ce05142bf838100c607a44f5816f042e1ddc30f823f080e196431182c311d2238c16f8995076a0edc26784ad013e12cc0e9854903b20194359811304be07741558351074e04f211fc9eb0b46279c01d85790afe0d140c580830d860b0c11f8994868b1b0c4e44063868627ac4f2803513de168c0b783810fd610843a3854900c612f21a1c32b13d50cee04c87d30e7906f60de832d13c9072e3e381ca836b0a9c0da406386e6026403182d085cf0ab42d781e312020b9a19bc7070bf10cbe12381a6865327d42bf84950c3201ba0dec9f513ca06f44f541cb8bce072a182cd0913de10142e942e78bc61fb40e5c26f1c02072c1e9826a843b35ec10e42e385ce37ca15fc7b30bc90ace6b58d80855b35a42ec42938b8a1722142c4a70b8d002e00585c684f317142e3426f9c6a16d2136ce35056509ae71a82e284a738dc2da42499c6e0aca123ce3705c508fe2be89e2846b289438f4227906a27a210fc01b0cfd004e0098656838311ac0e0417b82f627b210dc47713d1086622a89e48403144414941e58f9627a20ebc365065d074e42989ec83530dfc15f418f88de27aa026c04d043d05ce22f853a80bf1754249404d86020ca201ac05f006a279402689f50e8e1ad423080cd93ce0b1401d80830d862722041c42103121b0c113403593d6017c29e816f13ca01344fa89f3065a279c16280350746216440c899901061a9c2b7881f05b60c541be8222806b2d740f084a713ca01344fa832d060a12bc2e389e703da2f8463689eb028a017c6ad853d057237a471a8d871bae351c0e98cf5056200d423a881f08e616b45fa841716da24b410c840b19fa25c43b085711ad20bac2ed85dd019a) (q (ReplayFast.packedGroup 6 0xb41dd8011065a279c4f189ed006a27a4421857908b60c8c4ab87df0b5a207c3a382bb00fe02c416f864313e621c41c089b50a9e16ec16687d50a36039c09981350c3900b61dd89ed006a27a422d80010b5a207c21f853f0e8e0aec03f89e3005a27aa01dc9ed077600d44f485ad103e012400883bb13da1d1c01a89e90eba049c2d6881f087e14fc19689e7057601fc4f789e3062e23ec05989eb0b4600ec12c82c2807706440d0803b0691012649f895713d6168c1dd89ed006a27a422d87470eba049c19689e30b5a207c21f853f05760a3403f89ef02da0a344f389ed13c6039c0dd8049007608bc0d9416d8342149c307821504a20c3c357404b8022154c2ac8664805b27bc4f684b902da08540d080e7005a012c022421593da0a34293860f0c4a064614689ed0a4e183c128808f023502c600885510a9a199203fc0cb07f22792023c9e3113a1d7a014cd5b086a249a008c9ed08160eec4f1841d013a16043f08011024a085400a838913ce1bb421789910cfa108417382d1016201fc3fa811f018e00fa008c011041e27aa008c7e108160eec4f1841d013a0f9c4f386ed0fd2264448f89210a7e19ec21082e711b6004408d89e50702102c04e858100fe19a405883e900520fdc02381908023278c00882c30cd110ee4f3803b0909107620e89e488570054109811a883b27b425a89f287770eec4f540b181620ee220dc07f07d110664f382af0ed218f2043c9e313ce0a1c0434411802e10e2184c55517e631b420b830888170f4c4f1440993220fe2078c5af0b6603c4424823a880f279433c89ec88070abc4fa41f7841607da1ffc80b13e909be4f6826e87972d74221426f84de278c1e5844b13e909be13789e913ca1e3c33c845087fb196401f43fb8c720df410f43f382ae11b21e5c38113d616fc1e541b5836a27d2027c0c9009d09be4f589e3006a055c236410984de04540218108816302c433443eb8a7a11ca031c2c900c60efa192c86b13e90c7622489e8825f00d46168b6d06a2198c18e40e3885604bc19280e284d309a444743e9877200fc3fa873887c71f9437d43e1913a09be32f8114810b1e2c018407b93d60c0c6218c2d0dce05e436f826e80f301ec03c8230806b00d44f1407d80fa021213ac0350edd02be4098d6507521ff4057406d851a0a7a011c021004600742c9806c84df0584388401f8046007c0f78274815f26142f3826f015e069a1ecc2c30c1102160428230863b09a444741b9985a1b9c0bc86fd0ea62fcc4f489e717be11244dd81b8809f0c740ca804e87af013418481fb0d310eae4f683f9103e03ea0fcc3010cc6248c61681f9082d04264f38511021107e601a8bf2802b160400a419193da11443bd40c383f2064201ac03513d902fe05f80c3075505c64f6874702e206c415387a287a727b401a89e90eee27920bdc6fd02f62dba1e2c92b07890f2602f88d312110f16402890f06090c9e194870d064d0f0e31a891f0eb908fe11f89f2856727b401a8bf317c22db44dd86fd13d231b462182b287830afc48787b4835b27d40d684f90fca1f7c3a543bd813a0b02089c7971212044a0c4c9e913ca1e3c0c443b782ce0752057c26b057202ba1d7c4cd0a51037634780dd065d0eae05c89fe874f0a340df40ff8d5203fa1d1c7970f9a044e2ee868f02250e862ee8113902637a415c811286cf24241b3435b900a094c197835a86e31b1c38e816706e1027e04f81be873b27a439386aa871b050c2c540878a22055c04386b686cf094c3da836683431f3c0d04367843a0d6a19dc33b13cd0ace1598366816b02d42e843458a4a01aa159c2b30d42248a19dc605090509c65b68bdf13761d9413842b396da058442889e484e32db44f2884f04e20aca020c9ef080a351c4948040832307c408f4149888206440a4426d8676179c13681a704d60d1415c8dfe8133218c04c400b86f6002a1c2c4eb00150dee06684ea86eb0d44275401382aa007c00d837300250c261848799094a150a197c68f043a10d4197410d85f208746b2810c81e3060c2d782210aae03c42d94369874e148a1b2c9ef080a0ca21accd0913de24ac1ac435b8bba204c089419f900a0ab40f485dd1a8e178c21a819e857f0f7c41841138fda0afc08941459a120512089c26f015e044a1acc40510090cde20282f883d320143da8253043a07a2197cd470f6909de3ca865084a7356c19b41b9861206e20f4c5dd102607a20cfc68f04a6204c0cf81a683d31fb415f8249015e0cba0cfc7ed015e091a081c10304ee33fc0cf40138036007c0f4400d801a004a066c1e1019a05f21a8c6fd0dce1cea136ce0304d90d1670183c48687380413642499c020922057ce01015d0cee6ef8dec867333fc2c142539c12094a137ce0904dd0ab64e382ac866f170415642eb85d60ab2194c9c70bad0c9e2e085d6863724b420543058b0a173a17ec5851aa10be64ad8d5085cf0a342a241bf837e278a09fc28d027d0b8e2d5818a843f008c10f40838fc6020a159c725018100264838008808b01144f7429d83fe0c120f5c52b06f607aa13dc375105d097e2c689f4848b017c1d08d0a847f1ff41c6822681bb0374193422d8fca24fa113c5b108c508761f982b283fb07f415a421786261c0204ac2cb012907ce21984370ccd07b600c801b014907ae26385190d25) (ReplayFast.packedGroup 6 0x23c47e816303aa0dcc053c9e900ae18cc0ec408588a215b4108828d0209020e00989ef04de279c054808304220fe44f2408393c6164c042829b13c9014e129821d074100a618889b1013a17cc0d883150f2206d44f9401393e627943f588f9064a237c47188e900a623ac4f18277002600a4015806113ce1a7420184ef023a029c3df82cd12c21cb426d80e706d100a600989e30621004e2c989eb00a600a408780a900261fac4f182e711f20c9446f809d054a020a05dc2650461020e4f1809d11d623a447185f5086200fc15982cf0592132c261872d017602b41e3895513c6027419287eb13ca00140418a4104c208cc0ad84e30efe0b743e282a101ce195418c42dd81ee11641a242cf86a60012159c8eb05a21e9c46642a5880208d43de42018162038c268410f93ce00a63f5826f13c623e419288df0052164c01a874513d500a64f48635059e00b4059881100522792009c7eb11f20c9446f81550402279c4f5826300260a9418f84d10d9611d4071807f075e19343e7853f05be142c0878801108e200c4fd42a581520b9c2cb87b9046108063f5826f02aa13344f5866113d225a42d489cb04020a92154c53f02de20ca072c82b01c909261308932834f106c1da417b806a05ea0cfc1a704920d0a008c35b0022067a0f4c367002207a2040c08113c506360c689f484eb0c9c1b242698ebe278a125c5a30b7227d20edc42113c5073e15989e283070cbc4f94175871627d2086c44d13e903f61e0814481cb09d44f140dd878a0d62054c4ff13e9027e1e989e280ef109404e81ce800b27ac21c85930462055c03b838113ca25540ad89e3084208a406481bf09ce0394012802713e60d3410880a90b2608c421c807706fe0e0c1c089e5050233d46168b6d0dce05e40ab8bdf16ba0c043a98c6d12e2278c621866304d2158c14285cd0ae225540ad8421045203240df84e701ca009401389f302aa00fc11d80e9069a08446f48c571ab603dc22c8005013e04a43f884490e460fdc1fc8335039a1ea41b78d8703ae27bc68583df060a243419484d70d3e037417e810d0d4e04b46b283a905221ff45f98985030609b204fc45913c627a44f58273049a0a641484005870227cc1a684390422278c21084590b2608c403b82290192055c0aa815b13ca0dcc08f800501fa048c108893703ae0a9c299809f09c6139c4fc872b004a09cc4f540fd89ae27ac353878b052227bc07d89e8800b164c1188155023e00141c089f3069a10e410889e30842116403b82290192048c0ab815b13ca05d4024893703ae0a9c3bc8533013e13a412584e701fa039437281da849727941c087c9013a27cc1bf8383069a10842c98439046201dc0aa85f70452196408f81230f8213b427484f1105a0dc427781d701ca0b740ed4175823e10e41b9845906e227ac125824d0f161eac4f780fb13d102a60ba895506460ba400483f90eba075c15480a9128905d64f4816f071e14cc0ba821b0a7e091c4f7438f92aa0c8c0eb883709ae181c4a282a900fe02a20edc02503b50dc64f584150872084426b86a708b20dcc1b880fb13dd0e263a986130c550d8e4408318848f1f5c4aa8940834f091c0d3434d871e193a135cbf513d200d436c419b97ea27a401a8c2d0335091e1358011048d00a601489f4869310644fa4323864627d219ac3ab13e909de13b89f4849300441244009801227d2196c42713e90cae40d89f4864317c44fa4317869a27d2188c44b13e90c3e1f289f485cb19244fa42c58a5a27d2157c0110b4902de05b89f4854f157c4fa42a3896627d2150c42f13e9096633689f480d301a44fa415182a227d2128c36313e9035600880d484730c444fa40a7814e27d2117c0110761087e19a89f4842b0044150421380220caa0f2c0110ab5078617289f483bb208c4fa41d7903e27d20c8c7a513e9061e38989f482fb190c4fa416d8c8e27d20afc32313e904d62b789f482670a8c4fa40e7854e27d2071c9bf13e902ce48f89f48163268c4fa407f938227d2031c98713e901863a889f4809721844fa4049922627d201dc9a713e900b649089f480571d3c4fa40298eba1d4408a401783c21c6c36f817d02f200d46164015805227ca008c9eb041e0eec00a85810b46248448f899108ea00443eb89ed13c610841c0809d0a2e16dc2dd89e5078620dc4f482e7006a05bc10f88d5100e19744f38261002e255435c806301c61504015815e802b116c1dd80110de627a43eb89eb005a0eec00886f313d227ac10787d70d620052016c3f100c21be200ac03513ce278c33087170996278c08f87b1087500464f589e513de00b44f480150022015c02489e703ca056401d4011802a00b44f4816f13de14f42d18011041e278c22d858113b20774111803a80930eec4f6895506460aec4c8822d055d00564f7802d13d2168c008820f13c60a340c3854d0aba01240c385bb0b6e0a34008802d13d2083c4f789ed13c6015c02589ef0a7a083c1628213002a08e421586a503ae1b72025c9e70642108404e857707f901260b7853d0062276401081dc805b004410789ef077627b44f1878f005a10fc29f845b08e6160401d828d006200444f789e308421ad42b3809d029e0ff201dc3bb13da13541a6856c805b27b440f84088023278c21089e513de27b43a3803513d201fc025803b13de)))) (q (q (ReplayFast.packedGroup 6 0xb4059875d13c901ee19482ad086a203a029cc6d006a2fcc029822103f612a203cc21513d501a603489ef13ce02bc01a89e90b7e0a5a034c9e50f92279a029c3d513d500ee6a38d5b05d5008e2f1898503c2067c6eb8098801f27ac621879e800b00144f7800f0046279c4aa87d713c600ec04a80b713d6164c04e89ed0d620c8c4f2869d0806075c4f682e70a8a0a040a78772807731b4007800513de008c4f38cf5080a37a415c89ed009a361c0028d0900a609ac15885d313d627a401a8303185a066c01d8dd700462f7c6a383010ea625c445081e90dae223c621866280a7008c4f38005052e27ba007c45b042627aa002c02313ce001400789ed009b1f8401486b0801f00143f0802313ce1ac423a821313d500160078005055e27aa007c9e3007600142168cf5009a09ac63682b1033627a401a8c2d00462f7c180875312e215c44f38955064602dc03d84210a7a003c2c9809d1b0e375c6a389eb18860c0c0b7837d0cc6069c27a8d5b111e0a341d18259014e08ea026c02313ce01343e489e4809b008c4f18005085a279c4aa815f0c120b2467a809d0b2601344f2815109c227aa026cc6d00462f7c3b389e70aaa12bc616875312e20ba41c48b5d13c6361c0aa86990046279c1748d0b114230b4224803b17be351c5b681cd009a1f3436b87a900a5003e4f180b700f6108400286090592279401189e70f92048c4f18955013a164c1dc89ed0646100c15d828d007e03a4039811f06e627ac0aa807904c601f4279400593da008c4f38d5b13e60e0405b803b0b26278c04e8d871bae2f7c3b38d4712aa0c8c0028127001e053c63689e516da1f2441b8161185a12bc4f58c4306060df43b981470136198c2a2806901a2223c20184fd0d3a342c04f400598da27cc1c0802313ce255419180b70706046c09184031ab601ec01d859313c602742108d871bae2f7c3b38d4713ca2db43e482bb02c230b4146877f0f0e27e42578005007e009c01280d3106e075c3ec89eb18862514303811901c60c0c52086631a16177c1cd888f013d034e22883f913d6056410d409f813e1d4c0888112816f278c041c37f07b101ee636802317be278c5b681610ece27944f380b70de2020c03d89eb0606310c6168663111e161c4f680c90b2602742108d871a8e19641be81270aee053c46d8147102a072404d80d300c21e3c5ae8bf504e2232419c83c901aa0b2c17f842d044a25541f7833106462274377840303be01d206ac03b19ea0f7c02940b787020abc4f540af870215fc22d81e513d500ee01d89e9006a008c4f380d513da03944f589e30842039c04e810d0046279c06a89ed01ca043c06a89ed0092008c4f380e5016e00ec4f489eb02de00d405789ef12a2060407389e3013a11fc270410f85762792086c3b513ca0aec24d84e081cf27b401180d50b2e01244f380e5063e27ca072c32d0056018444e40af81aa008c18789e68077008c06a803b13ce01244a889ed064608b420183f913c900ee01189e701aa01244a8893f11ba0354024802313ce25446a381db1b0e032c4f183a513e6356c0d6809d13d6310c1818bdf0ece30b40bc86df089207e44e6827903fe18a401d89ed062e24bc18f403b93ce11245ef89e303f206b41818c2d009225441d28d0b1bd206344f68317063e00ec636888f048a0bac05784e7074e1392057c9e708922f7c4f181f9111e259c3938709073e06dc464868f125603f405740d5842a27aa054c7ff023e0a341118452813f184c1c484050ba5008e4f5802308b615fc1c0820f01aa27aa042c9ed105600d437e817b0f922dba029cdd71a8e03f4029408393da20ac01a89e90105008e01189e3013a0a1c31c89ed02ae0c4421083d90c120b244f585f306fa00d411e89e906a601c4041c0cb07f22792014c0b3005a00a2011c02313c6193c04181ab13d9020e04e82870be627aa014c67b0025008e4f689e306220dfc1c18421005218e431d802313d6055c4f18287013a0df411e835300e306ec038402993c6032c1bf865913ca27ac0a6846d006a16b44f4401393d600a400989ef13c6020c3f0808505ce0184146845302b202a41a982d3050e279c04f826912aa02cc1a48593028102a614389e7051a279414d82a10fd225544f486010a7e0e1c02b816f068d021604289e702ae279c4f589e313ca039423640858fc202140ee89e511fa27ca042c0e7021a27ac52080850fc2020c358802d015200a44f1801313de108404e85930d6a08c4152837d13e605540748123059e0acc38189e481cf27ac04287e101061ac40168955064602a44f189e501ce108404e82a5007d043604287e101061ac40168955064602a401489eb13c627940738421013a164c152810481cf045c4f94085815200a44f5801313de08442c989e30842027435a88db0cb20412014c9f3005200d404289e8805300a423a89eb0106278c37689e702ae11b2014c9f313d6004c4f783eb13d211cc29f83250106278c3f087e9037a0cfc4cb89e712a600a2042c325010620ac08681b1062a097c3f081bd067e1e0c44f408384de279c054801313de27cc042808313e60e644f2408393d609bc4f380a913c60274210808313ca1e3c14d803f080208d4340408593d61ad44f189e905ae19643c5816f013a10842c9832508b214bc042815902ba0e0c4f28377041a) (ReplayFast.packedGroup 6 0x7c13187cf01de0af4035859d0b4e163c0f882db0b120d7421982890826070c0e38173140a090201ec027000627ac29e847508e6018427781230092018c4f98099000a1b540b7821105fe00d44f18611084a0894052811f05c210dc21989550c0200f40f5805701e6011416f84dd02c601642c4818d02b6055c0a7805509c5063625084c90cce1474145809a830f024c001418381260262046c0930119035604980d48177024c05d418181260802009c0930025039604980e482ff024c10f402d812600b2059c093016505f604981e082f7024c128417581260ffa0b8c0930bfd05b6049826c82d7024c13b408981260222004c093001105a6049832082cb024c3e4415f81260c420aec09305c9054e04982c482a3024c0a8405b8126016a0a6c093056d051e0498174827f024c11c40bd812602f209bc09303ad04d6049864e8267024c0c34131812605f2097c09309a104a6049816c824f024c1ca411d8126057a08cc0930265045e049840281c7024c0714113812613ba058c093016101fe049807e8223024c030410f81261b52086c093009103e6049881681db024c269402b812600aa073c0931055037e486806881b7356c05740b781b6279c4ae80df067605fc0ad8356816b050410140af8306074c347406985fa01a2029cd0913de33d420286d700a5029e05389f2812b1afc04a836c814302d41aa4093842a27aa03ac9ed0f0e1352026c4410eea06a440e4047804e01344f180c9018e18ec3088425000a01d4023809913e501d64f7853d05fe015c1af81ed01e601144f982e107ea0fbc32c822f024e000c36a806104ce018c39788c1077901361b980750a7a27bc026407580ea024c10a89ea812702644f940758b26278c06480c70c7627bc03a816501260b6c25f409393de278c32c8093042a27aa049c9e30322000a03ac02913de0bfc4f180c9018e18ec2128027014a047c1fa83ef05b20a3c30b816b097d011e10a89ea800727ac17f853d006a009c00289e302de27cc36a80af01420e5437586a703960b6416d800308be297c32c80470a7a05bc00280a1072a1a9c0e582db13c6000c22f8659015e10944f2878f00da00fc04e4047823e0d4c0aa89d900ea13ca001c53d02de001405083950d4e072c16f89f30daa1bac05785ff01320bfc4f18611004e012c0778093099e0294023800313ca0b84358869b06da1fe43fb8121049e152a050c00513e61b542ff809902de0bfc29e89e3084a009c23a802d08e6028400d81eb03da011c21b84330b1200f404e87a0815f00144f986d50bfe02640b782ff0a7a009c4f180b708ea00b423980a1003607ac0f689e5008e10dc21981d70b2e28c42c7858905ce1b2c0768299015d02de002816f0a7a0e5435381cb05b2009c055800513e61b543758c430606066c2d08bf5006a30b414985ff1bae02646858d5b06c20ae46f480291b0e278c0668663139a31b40ff8629025e262c3a2801117be196c49540af83de0922050c373023e0554076407586fa071401b880c808f009c04c89ef0a7a27ac239811f00ae278c17f861112aa0c8c0f5803d13ca0294219843705c205bc00286d5084a20dc31080a10caa01d41f086911066011a050c1d5099211443c7883303b21c640fa87e707ea147409f89fe8133278c30880a10c0e11d40138373009a012c03e809913c902864f18611015e02844f240af800a1b544f180cb0192031c4f2863b120609dc26d8239048e181c04c869d0a7e25842778135034a19541d640a193c618444f580a1005a181a050c005043e240c41b80a113c6184401e834e814309644f18611007a109438c813704320aa412340998c0e001410f86d503ae1a742778403054e19541b184d080cf1d9c0bc86de809b01f429f824680971a9c3ed84c08053026400989e300960c5c014809c8097279c04c804c808f18b438c402793ca27cc01389e3015e279c0258421000a1b5413b890312aa091c11c87d70d3a181c10f89610542075c201839105460b9c1008047034a221444382ab0a2602dc41240478daa0aec100886e804f02bc4f3804b13c61f244f582650b2607dc04b8021003227bc35a8027042200ac03083171196019c2b681590482028408d812309de011a013c005015e279c4f589f30daa278c32c8421012e0aec146806713f21dcc0df837d02b6009c012895501a60e3c27340e1863a0c22046c9e713d211245f987c9185a2f7c20b87a8809708544f54029800a00a40258819000a278c014804b0dd602344f540d590561c5c4f540af93ca02bc4f980bb13c60a1c04b89eb0be502ee00286d5006a20ac40c825713d20bbc2774079931601e205bc043026102be10a89ea814f10d428a407b80f6234c13a407b93e6356c03d408d82ae0a1c41e808c813f025c05d409b813a0b2c0a988ca813308544f540958d4e06ba042c0d1002101f64f3803513c60a1c04e85f313d501e636b801080d3359411f4053900a060a011cb5d13de279417d8d0918da00d45f9807913da02140b4897113d227bc03e80fb039e262c41589e507f219c4177878f0c362db43eb89691292254c5f0874d0de60e1414e8c4303c2375c2058d8700d2101411b80f9108a079c4048de90252038436b82b900a6201412982430bba0be410e8813004627cc1138d470daa05c44fa407d806a01e44f689e91056)) (q (ReplayFast.packedGroup 6 0x19d4338806d01ce002409b802b022e006c4f989e5000627a400489e70f1e043c29784590d0e1a0c3428029099e00c40a180950032279c4f486e50ad224d41c384e501ea0404090403193e6043c00189e913ca108c39087290e46093c26f811901c61eec09f80fe805327ac4f289f3021e14bc00189e90e3a075416f81430a720db43f98720803704fc4aa817b113a04c43a682df0f7601ac266801b00520b8447b88a7014203b43628265016202d2014c9eb0626000c4f489e50f1e27cc297845905aa019430d860d005228dc09882df0f0a07cc1a5402993d6279c4f9810f0a5e1164189800313d2075404a84cf005227cc087801880531b9409081310d820b7c3ce8101030a169c21986668037279c4f486530d121b9439086c1070e040446b40199176041c3dd8050801b278c4f58b850d321a1c34184cd076d001e4f5800713e627b44f2810f0f16000c4f480e70a0600340b9801913d6278c22c878b003613343e7859111961c74353859701220b6c09786c50236044409181128033034405289eb13c627cc636800317e627b45b68375021e27a418989e50dbe25c41a886e70de2039c616800f0b0e1e2c00680ab000e140c0b984ed086a14bc22c8d5b057237a434c811f07961ea419c807b003227ac4f18173000627a44f689e50f1e032c316865902ba0444000813c803300cc00c89e3000204c40bf811b05be024401c83dd007d006600880cf01b200ac01680bd0dd6375c04385dd02f6342c06e892b014e204c3f680890d7a037c04d8cf48023278c4f6875d022204f2003c9eb13c6000c4f989ed062627a44f2878f0a5e11643c5800713e627b44f2800313d2039c00989e3000627b4189889513ca27a43c7809d0d6a0122003c007086e169c008800d0342006406380cb0c5a0574088802907c60f840bd813105be00e2014c9e70a22055c283889300c5006600982ec800f278c07b80070032000c4f989ed13ca039c4f4401981ae0272008c9e50006039c4f4400d93c627ac00c80971195001e4f189eb0626000c4f489f313da27943c7810f0a5e11643c5851f05be0b6c073800713d6278c22c851f05be14bc4f68509098e031400189e913ca1e3c07b813b02621edc01489e708a21d7409b809f0dd609fc17840078062232c2cb80970122047c0d0850702561a9c12589e705ee24e41ce824e8007004c4f589e300060b5c08489e713da001c006822900ba048c03781350842196434f80f7013a279429b80350422116415d828d01d20044096804b02e900d64f589e3006a000c08489e713da001c037800d0706276c18982d70cb208a4406804307b6164c04e89550f160d4c03f400d93c6004c4f5800308b204244f389ed000e0b5c0378659062619bc210809d05a2020c2c989e5001a13b443c808b0422083415d83db051a224403985ea8117004c4f589e3000604244f389ed000e00d416b806f0cb20c4c33784ed12aa11642108a1308661824041869f0b2603dc04e808b02b6123c38e8291034e0ccc2ce828d141e07f4272408b93c6027404585748107004c4f589e3006a000c16b810913ce27b4003806f0b2603dc04e842113ca0c4c05f808313d6278c00183130212279c4f68007006a01bc00682d70cb208a4406804307060f6c09a810d12ba164c04e89e50a6e1e2c0b783530186084403f40c393c627ac4f68153057611fc3b94083802627ac4f1803500060b5c08489e713da001c037865906261084207800d0b2603dc04e816f08b2085c1048497090e126439680830f5502fe30482d114260b2423e849109361c7414880f30ee60ccc14182bb017e084415a83930185020e0798283017d01fe0a0809880df020c4f1400d93c6004c281800d13b5015e03789e28023000c4f689e5024a044433889db01a5000e052810913ce000c4aa8cf513e600140878d5b17be1d9c01a8c2d02f20a144f689e5027e011c6f48b6d023a375c15c81610ea617346368971001e15c403f80a513d600d4616810917be1d9c0bc89ed16da05843a98c6d12e2000c67a82850b9a15c46ad89f3000a279c08780471bae2794007856318860ae46f4802712aa11d409b83eb00ae02ac06880790022342c1ef829517ea196a03fc3a5045a342c08b8079024e060415d807f0efe177a001c10913ce000c4f64047800a03940b84003830e011c088802b0006099a084c03501dd0356088825c80f7356c03d40638626042c1c683968053278c4f5802b0222227410880f713ca1e3c08b810907c220dc08a812309e2279c031804302ae03540d98029040e081417a413d913a0422073c10f01ce095c1778093133503ce41f89ea805327ac3c58029023d03be4f183f313d5035e20889ea815b278c61683d6814b361c009c01313d9027e01681268133278c18583530682138a031c28d08a50186636897080b3278c0ab82870e2e027c10886ea805314bc22c802902ce133409e40578eb6278a02acd470d1e08741e782bf028a020467a404993c619644ba821111b501164f182c909961cb405684be803b278c00e801b13ca035c30a813309561a5c3c440138026101a010c021003a0b1c0f1403d829e11943ba402993c60df41bc80910292046a00fc1a302d9000e049800300c213bc09189eb0a7a11d4239804913e602640b7821100520bfc4f18425004e00f400d8155099a) (q (ReplayFast.packedGroup 6 0x43c00482910d4e04340a64009800e00040be89e88007000407c8004800327cc001800d00320294005800701de2f7c3b38179050a31b46eb80011bd20ae400489ed000e00040c1800d000e03bc4f3800105d227a2004ccf5080a0ac403385d312e2356c03c4003801a00640778c6d0022003a000c9e5000e002400180650c36000400980cb002900060048003001a001c4f189ed000a185448180ef13ce164c04e842108b2005c06380c9019619642fb82290002188c161811705be0efc22888c10d22046200bc9ed13c6001c002813f0c2a0274210810f02d625543eb817f002e045c346878d05ce06040df86d08027004c4f189eb13d217ec03b850f05961d5c26384c9060e03dc11584290172140c318401793da035400b4009801a27ac4f68005000e03bc4f3820b05ae15dc4f4817f02a1000e5b68009002a00345b6800901de279c00d800d13c627b40028003000e116407789e70d3a04fc481810f018e032432c85f704520004311816b0fae045c16f818109b60aac27d401b93da278c0038005027e043c0b589550fae05fc26d812905ce060412a86d0802b00144f189eb001a001c4f682cb0a1e240c07789e70b260274210802108b21d5c09c8015018e032432c8077009a000446082df014612c408c8163031e056429989750152007408b40158026278c18380f7013a108400a89e313da0274210801b04520fb401b830d13f227a43c7856c8037004c4f180f7013a10841608197017216f4333812d050603a200ac429081a16f409680ea801300344f680ef13ce032c53d86710cea005c00689ed13c6002c05289eb00360064002800700062d7453d8c6d01de2f7c3b38179050a007c0bb85871316240c4f38435021e375c0048c431bd2008415c84591ab601ec34c85dd07a223244958359015e204c3f680890d7a005419b8023001a001c4f680ef13ce19d4338817a804727a45fa816f0a62062c04a87d70aae1b4c13e401793da00144f18007027e043c0b5811312aa05fc08b813300b601b40c0877f110609541794005801a001c00189ed000a03bc4f489e713ca27cc481869d12d21f5c0bd86710311001600c800d18da001400780ef0023279c5ef8554800b002c0018019003627ac05289e3000a37a4621829318da005c4b8829d1a8e017c01d898b004602742108027004a375c07b82d7057211642ee8029000e001403e802701f600b4059801113c900a601483070332143c16586e10b7a128c09680ea8053002c001801b003202940068bf501de2f7c6ad8c4319ea014c36b88130fda022435e841700810096003817d13c600344f58027000a14c40b78023013a10842c980ef08b2279c02289510052013c4f2802b04220aec4fc84e1004a11fc1268272805700344f589e306a6164c011809d084227640a0833d023e026424d80430e5a01cc38c402993c600344f5800505ae164c037802304b60df4114808f13b22794014811e804f00140ca80268053001c4f589e3000a14c40b789f3009e009c014817d000d00a63c9802f02b205a44f18023013a10844fc8132804f278c0098023000a064c28285030ed5008e4f689e500461e3c4f489e313d60324063800500de096a011c9e3001a107c04e806f0091007e00c86e702f21d4c636897080370c0c4f54019985a003600180228017000c684400793de000e4f98007000627944f680bb01dd000e4f6800317e6279c5ef87670c4e0e14275800713e6279405d875316da06e40ff89e9000a043c15c8de9008e0ba46eb8d0b0c5202944f980bb185a27a43c7802713ce2f7c6ad8c6d01c2262c046800912560212003c9e513d6278c0038593013a108403789ed00160a1c0a5815f0c720fec32c8071023608a41e6400b93d61e2c4f68b6d000627a43c78c6d17e62d7406689e717be105c0a380ad13d6278c052800317e62d741bd8bdf082e03344f489e708920c6c4b8800b03fe161c0038593013a10846a3878b06260c0c6ad89f31bd20594616800d021a254462187a913da1e3c06a8b6d00120ce434c83c9020600ec06d80fd10260ea400c89e313d6108404e859313da1e3c1088641057601b4270803f01d2126c37b811e80330064015827b1a160b8c00d85af089e33d44c2816d016e143c04d85b3051a067200dc9e3014a30b46ad89f30d32070403480f1003d00664f5862d00da0412006c9eb13ce05946168b5d00062fcc5ef841713d21124003859306062db400689e30b260274210806f085a00f41658081045219641d9807301d5003667a87a9014a000c5f98de90572356c6a38bdf13d2279c22481651bae0dec20b80cd063625c400581ff0b0e1f3401d85dd185a27cc02a82bf102635943f680890d7a1ff411f8d711ae6015c62181d08013278c4f58593013a055427a84e104220a7a003c9eb0a5e11643c5830313e6000c5f989e9021e10d44f68c6d13ca2db4373835106ea001c10880e707f230b462186df0de22d74006800f00c203042c388c9067201ec07789e70012024c19a4009814a31b40018bf313da27944f48b5d08922db45ef836b1a161e3c4f9810f057237a40738009053e02340b88075185a0604621877f01ba24ac6eb82e3014e177440985df0fda0be404480150d79001e4f589e3000627cc4f6831313d227943c7810f01ee14bc22c8007051a0a1c141856d13ce) (ReplayFast.packedGroup 2 0x30002001c049832a800727ac006800113c600144f9810f00060024005828702ae144424f8661023e043402c400b93ca001c4f68005000227cc0b489e7021e1a7408b81708013001c000817d13d1000e4f58003000a00044f984cb08b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000020000040040010000000000000a0086000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000020000040040010000000000000a0086000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000020000040040010000000000000a0086000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 85, 86, 91, 101, 103, 156, 170, 182, 205, 230, 235, 250] 0x4000840000020000040040010000000000000a0086000000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
