import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x111197) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x104147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10f1d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc53837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1ab) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a232462889)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c69857)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e478881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f85d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e22c456831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e1a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x11318f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822e45a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103133) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1161ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c6585b)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x20230440841)) (.fork (leaf 0x1722dc4c839) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x10e1b1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6a054)) (.fork (leaf 0x1e62dc59833) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da394718c5)) (.fork (leaf 0x114197) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce19c31847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109147) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1111d3)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1ab) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c698cb)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be35c678c7)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x10ea1b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x1021842f859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1d439833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1141a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11518f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043e861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10b133) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d89b)) (.fork (leaf 0x10f18d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x10aa13) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1622b448831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x103163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021f43683d) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39833) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1f62f45d83b) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10d1d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61d439833) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc53897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c71863)) (.fork (leaf 0x110197) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112e27684c2888723f448082c086970d2c1a482be85272cf449b829312750cfe1a0833f057d10e67ec8fe887070e0c7194421870638c220fc3831c5d10761c18e2c88370e0c715430b8616352220cc30b1a8d101e1858d4488070c2c6a143fd86163502190c3211a750fe61908d3887e70c8469b43eb864234d21f2c3211a650c961928d1c87c70c9468d43d9864a34621e8c3251a2d0f361928d148797002c68643c586b232da1dfc35919690ef61ac8cb287770d6465843b986463252196c32d19090ede1968c8286730ce463b435b867231d2187cc6706b60c3c62c43b586b631521d8cb2d0bb90ebe5988590857b2cbc15e42a196560a820bdcb2f02f5058e5958162811b2cac046404f9656013a1d5c9a317fa269a1c8caed108e292a1c7c0a1071b103c0924347868e0afa1c4c82f14ba216a1c3c2cb0b9e241c2e143859c8a212472343839c4e000471443818f021e0c3c28787058e23d447b8b4c86ff071459b437d965e1b0c0bd4369824a00b40954363810a01fa19ecc8d191e0c9e2ec8b38864b34441668d12864334bc3618d30861b347c5c28d20861734f41778d3e861333f467d8cd11701045e0898ce68017002c67b8ce7060a002c1a9835919ee045c6538cb71992002c1ac832319ee045c67c8cdf19c233446628cb506c63292182ccbb16fe32f208bcce7193a2dcc64f400b86d2045c1ac8cb906a632ac19e8c9b065a322c1858309061a0c84192830500163f9c7f28c1a8017002c6144305860a30da192c32518810c861908c4e861b0c3462f4309861231ba185c32718f9045e1ac835306460cb419c8ccd199e32ec65e8cb7194e32a464e8c97190a31dc08b830f0616315c62c8c53188e05a4622411798ce045c630436986b20d4c1918ce319ca33441b08cc9196e32a41b1cc95191a2db4647436199a232ec5bd8cbc86b70d6c62182c918890d6e1858c4686b332b41768cae86a70c8c19e8c9886470d4c1ac8323061e0c2c6348c6b18c6315c62c8c53188e059c6224359867231e21a9c32d190d0cf619e8339064e31ea19ec32d19110ce6638800318e50cb663f82cb19010c9e184832318d90c26186830918b90c36190830d18990c861928321187d0c9619283271fca3f8c60c43278016309a192c30518690c8e184830f18b50c26186830918950c36190830d18790c8619083231fc63f8460b432380163092190c30518650c3e184830b18910c26186830918750c36186830f1fc23f7c60a430f8016308a186c30518610c2e1848c3906160c347ee8fdb18210c360058c1e86170c14616430986120c2c7ef8fdd18250c2e0058c20861330bc182cb2f1855002e5958c1c801300245de800a85ff00245dd800a85eb00245dc800a85e700245db800a85e300245d7800a800f00245ca800a800b00145ae800685df00145ad800685db00145ac8006800700145ab8006800300045aa8002859b00045a98002859700045a88002859300045a78002858f2cc45968b48858b2cbc5958b4685832cb45988b44857f2cac5978b42856f002c5938008855f2c8c00542ab963a002a154ca9700150a964f2800a85472164003429b90ae001a14ac855000d0a4e429800685232144003428f909e001a146c84d000d0a2640f8002850f207400142859036000a141c81900050a0640b800284ff205400142799022002a13bc80b001509ae36a800684c71b4c00342598da2001a12ac6cf000d090e366800684731b2c00342338d92001a118c6c7000d08a63628006844f1a9400142258d46000a111c6a10005085e34f8002842b1a74001420d8c2e001a105c615000d08263098006840f184400342058c1e001a101c60d000d0806305800683df182400341ed8c0e001a0f5c605000d07a62e08002837f16ec00141bd8b72000a0ddc5b7000506be2da8002835b16cc00141ab8b5e001a0d4c5ad000d06962d58006834316a400341958b4e001a0c8c5a5000d063e2d18006831b1684003418b8b3e001a0c4c59d000d061e2b28002830b158400141838abe000a0b5c55d000505a62ad800282cf15640014161800e155c002415b800e15540024159800e154c0024157800e15440024155800e153c0024153800e1534002415180061524000414f80061514000414d8006150c000414b800615040004145800614fc000411b801214f40054115801214ec005410f801214e4005410d8a6a0022085c531001104262968008820f14a4004410589fa002207bc495001103d6249800881e7108400440f1883e0022075c2cb000903a6163800481bf0b1400240cd852a000205ac293000102ce148800081630a3c00040af850e0022056c285001102ae14080088153063400240a783160012052c185000902560c180048123056c000408b82b20002040c157000101f60aa800080f702cc00240798162001203bc0af000901d6055800480e7029c0024071814a0012037c07b000101b603c800080d701dc000406980ea0002033c0710009011e0378004808701b4002402f80d60012016c069000900ae0178000805300ac000402780520002012c0270001008e0028025000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cd20ffc047006a010c01380250072047c1648037021a13bc0ff812d166a12c428681ad1796154c2ac83b10fd62ce2258c039004e00cc08689b9006a010c012811f025a2cd427e87eb16710ec61938159166e26e411c83b10a5a26e459a825f0abe158417f8b0316350ec629d87370e721c9428984b10762178c2a586e10db9158e4eb89ac8aa71afc57785630aa5143659b8b350b3208a429685670a1a09c42ac45998fc61fd4136823e8acf2bbc35f852d0a521ddc39d85528ac32b8c575850310be225a0ffc1ff166d13be0138025006600e401b8035166a0434021811f09de04b22a1c5eb0ef11506360855289df13bc4dc856483ff09d4098410d804e00cc01a8561006e047c0218039004a0b240868567166e150c59a8b41150626e428382390a5a08a42c4854104e208ec59c81ff0d6616622a0cb3516822a0c28382290a5226e428e8827047215042f882c10d52089c50e45418a82048c11d459d967e109424185308b3724fc59e45858b0a2cfa2cccb350a0e14b459c87508b2317dc57b85868b132cd4541851d0ffa1b642c485f1104e0b022c4c77d0e3e2ce22c3c7750eee09c40ff823a8b0b10942b6c4850a61159e59a85071506159c59b85428acf26e42b2c85f0c42225c327867308d1158e59a852904d61f8c3fa877b0e7a08f22a4c9b90a9115860218027004a047c59b854313c2101418d455f8cee1c2c4094559966e073c5c4849a8aa72bbc236854f949e2fd4529452d8a5a2cd22a1c26d025d14ee59a82290a5a1dea29cc6af0d4d14c622f8b3e8a2f3e441798f92863726e429c410d823e00d401b80330086011c01c8029004a009c164855f166e14ec59a80030ab22cdc2b08b37000609d459a8b370a7613bc2a989e1039e126c24e86c3021a0c6c4dc85430406145c28e854f0a62135c163884104721b6416085cb1671158613381cf042608ea2acca83137215640bc81cb090a2cfa2accb3704ce2d0459a84ef039e143c24e86c30a86080c2ac455f804e00cc01a8b35166e13bc0128043023e14ec01c89b909f91576133850e8ab714742ac8229105e0b1a2acc51d166a20bc16382390a521b6414282c10b962ce22abc85f1351155677383a91dd1145e53e8a8915162cfc230847f13fe145a2a9cb3702f2072c2428b3e8a7709d409745359d763b3a27fcf2705e23ca225acfb30a75047e08f8b3e842309b4094411f804a2dc459b8035166a00dc0198043008e00e401382c9150613fc25a8211166a2a0c4dc85430406217c44b8469166a2a0c3f182390db208a4294851d023e2cdc0e7849b1712123414282c10b962ce2108c11f042112d6094826c8423009c0128047042200cc01a8b35096a2d0428385f9000600e4021803716e22cdc27f89b9039e08ec36181ff16721744310885f0c9e14d4330877c8aa31094261454d974e132a29ac89711b21414263428590820a1452844ff966a13fc13645018a5208a452844b58592000c0138025005200cc01c8047008600d45b88b370a9a2cd425a827109fe2cdc13885f90a6a140459f4535966e073c24d8b89093a1b0c108823b0e7a2ce457785cb0ba21ddc2368783149620ec1634501966e09c424d847f091214840e78b89093a1b0c4dc8b350fc6150c101865f0cb6135c420883b058e14044dc85430cbe187c36c87b3058206f429a45018a0208e2108cb3704ce073c108823a8a73188442f89a90a173024285450194fa2a2454585010a2f150c33c86770a72145a2a7c51d0a3e14c42978529058d12d60138025008e010c5b8854d0bf2047c0e786c3014212d4577823b0e7a1dca2a6cb37025209b22a4c62b161a217c4d245198a323ef229dc5191f75145e28b853a8a8f296c52c8b4c842f0a2410b4545852a0a8c44945438fc6187c327454183fe2ce429fc7830ef914f645b88af112d14ee3f1861f0a72193c10186770cf20b1c5a6883b15c2299c52a453996122ba44018b248a2f14e45a6851714d2294a29cc52f149629a45748b4c84732cd438082390dfd14d642f89ac8a5314a459a453190760a54297ca4d181e2942296c25904861bf2114c229166914ae30d85c28a53098c12a86fc8a4f26e428384fc8a432cdc245849a8a3f229445a88968a3b22545fc88928a3725ac5a645199f6e0bd47dc4229845208c437e451795c228a42818b4d14fa1c3454f451591ba29f444b45138e761ce416045118c4a1932287c1f5047513fe4dc84ff0fc612a20e7c1cf166d14363be8be90ee9142e310850993ae2692283c7eb167114161048243058d140e46d88dd169914064fc846089ff08fc09487f509fb19345e7864a89df1fac59c44d984160b1a10bc2170581135e4668bf9119513563f184a8898f2cd437e889704b211a225cc91b0e7618942e144b79222274c4d544b58e6e2bbc3b944b392320b02258c85d104a2252254c9b90c561932167c2d5059e0afa252c2c708d220e446944a1966e05e4242837e889f0b7c227449f874e0e8c162449d9522126e0e48b36892f2c0c5448b1a892b00245838a8f15d22c92249c79708d1121e3f387ed169911f64678bf511a511e65a08ac518122b02236c9fb13fa0b02234c8df11b20b1a22ec1fb0475116614489f10581114e21284eb09850d464ae8452869f0d3c1a882be88a7257c163444f85b20afa043c0870e9504d609981350589) (ReplayFast.packedGroup 6 0xb0c15e43358596021419a807e8a570b340bb815c808f188c02344b9859614aa229c2cb09710d365a0834d08950e2600283888673114c5a04295852a0a8c19c854488bf117c59f46c987322e6c1cd46c78c761cac1c346c5873a2dc41cb46a78c9e2f1c32a44cd9682133205bc2ed016d132e2658b408987130c5a046a5899a2d02351c74f16711a863a68b388d3f1d4c59c4007800e204a34ec70716690dce1b98b3c8d370004410469585e62a7a349c2f516011a3e002885a8a670bfc299468d92722cf224ac9d509290a5e00082968d0b24ec59e42f185e227aa341c2cd02b90dc61b88b3c86eb0dd459e437786ee2cf21bdc37b1679108e178842286f30de459e468185de1b5a33fc2cb00fd00c616480308397072c59b41c7838e2cda0dcc1b9166906ce0d98b34836b06d459a41b7836e2cd2233c467167d11862308b3e88cb119459f446388c62cfa33ec2cd0d4d0a2e003828a8ce31c0c59a466f8dfa2cd2336c7051669198e37f8b348cc30bfc58d465f95822d0232ccac51681191e0048b248c8b2af45a046098e962ce22c1cac3168114de55f8b40898b13145a043d98596170a1dec0090a6d0ce65fd8898860b2a0c50b404b8096160c59a40c187b20304682830919f633f4683867b19ce33ac66b83391976036465e40c18c120ef467383050c12030419c8cd9197e0eec2d6833d076e0d6c2df83b518a22d84629430599a2335c1828338818332ec0608cbc8c8309a412240339dce00cc77441b183622cd231fc9b50c560eaa31ac2e105ce0afa316c0d501a20afa30ec7dd0bae194230dcb3702ea0dfa30cc9a117f6269a30bcb3f08cd185613a805d0249184e00485368c2325c44bb8b4c8c1f2cfc23345bf8b7e31921dec3bd19dd18367d48fac8c173ea47d54609877a33c219ec33d192116b62d68ca08c0f076c59b4605967a20cc4e289368c072ce42ea860196721e143a7431f9d2e0c7c74c45ff9b9e1e246e845fd96721e0c35987528bf73b9c4b08ee88bf309f4209866f024d178e44d85808bc30da416245df9c1a09f470545dd9bba373c5c88dd08bb73a5c4708e988bb30004198859e8b9b121422f459988d2166416341cd839a2cda2e0c27d166e123c031837e8ad305dc59b445f88ce2e7422f43cb891611aa1dfc575112909f613e8b368773092c11e836183fa07ec15f4359859215a21a9cb390e9d0c9659c83238d621d2a190c091019a0afa186c6bf0f061dda185c90712060b02097c12916e204ba08bc3a507422d2a088c9a518022682005c30d0b820c2c190832d1a5a0c941df83b900160c8c1a983591a1a33ec6878cbb06c2044465e8cfd191e1902088cc951952045c65d8cfb0222327208bccb7194a32d46658cdf022e33ca1dcc3b9198a0f2c1848cda877f0f2c18483bf19be33d40058d0e8b83352c6aa430d9ad2359c2e08d57061a35622e0c32d1a520fe420c83e39a96354a196c3e30b820ef467a832d077e33822e0cd0b077a33bc6738d0919fa2e0c67d43bd865a337466d836106730c3c660432d861e0ee4663430f877a17042e6832d067216fc18745cd867a324a2e0c5ad194516fe630806518c516f670c80071c3516ee72980051ca916e6730886b1cc516de78e84131e3516d67bf8a851ef916ce7e482ff1f950f167e880091fa50efe1dc8ccb078a16b41a98ca687730efc2d9833d077116ce2d68ca48b631ae43a545af966e075c02c849a8b5b32740518c9e8b5733ec67e86910d160b1a2d4ce911d4a3a9c74b8e991d162e8c74141c990ca26e42b98894838b2cdc0e280a50391169e2be85a5937214722d1c9b90afa218c44a45a196821c94562459f856a0b8414b4599905a22722c8c7850f0611a22c4c8eb1699161e46588d50b1a156c16388e51699156e471855a8acf2ce435c8b390fde1d422b2c5d10ea915863a88b388abf1ae43a8455b91d20b1a2a9c61b0c3a0b022a5c5130f32140a29dc9351679149e3a48b388a271e6c3cf8468868f0264162434386860d1a264c4c9168103a61c980e90731143659a84750365141e3808b348a0319d4163406580ca2cda061c0c3018e0afa277c431085e0afa259c46f08e62d2a246c8f311f20b1a219cb3d106626cc4828319926e2cf2161c68d0d1e2d3215eca5f14b6296452e82c70d0e1a245a642719ebe29847b0422793522f544d541ff967e119c5cf8460837709b411f41ad939a27545a6417b961a246c31d89a0823f27e4298410d8d261a545a640478b9a1932021c91b096500e643182c0806f246443189a2806b189448d89a2806725b44b482c680532cdc24e848d004f2e1c0e540258f262d3200cc02903fe2d0459b8585166e009c0148033007200dc01a8b35004a010c08f810d025a07fc5a08507150626e40238003003e00741648011001e275c27782290a5206b4548849d17ea072c2988b3f170e05ec2198181149e143400c8af915ee0b0c1c9885f057a22c444b41ad966a2d0454185070a4e13bc11489b90a3a209c11c852d13ae2cdc0d68b3516822a0c283852709de26e40ac855b0ab906b62c485910a1a188432781ad04e22f2c32d849b0b0e2be41c983191092135a0d6c52d045206b411c8225044e14ec2808af910920e4a0d6c2c1037606b43be450d869a0d14310855689df26e42b244b188d2225a1d8cd851b3507fe01a81ff1506))) (q (ReplayFast.packedGroup 6 0x2352336c82f1131065633181950cd922362fa877291171c4c79d885b11133d1c43ecf571ecd216e39c85b70a321b5c1f184b50831216635c866e90af092c0dd48558f0a0b1a429cdaf1b85214638b866e909f225c5f68898909b2cfc24285309097134435248438baa250241fc7850bde1de2418c579112e20240d48bc50ca520ae2e583d89043285c12a8a1e903f20cc40ec8950342227240dc5790cea194a40ccb3d10660c62407c80f167d205e2be8a83112920562f983d89027270c2be85d70fd61932408c24904be08fa407c48b0a61203659e85d50e75202e43c8883143d20260d481a10c9d201630482050ac1200e33985d10ca120063c887ac8ff7083c109837e819302841c940c5818a032415f47f98fb61f343ea47f59522118a3f7c9b1137a151a3f6ca910916232a3f3ca1d0f2206443ecc1a50cdd1f5e0fc81f70e991f4e35f877a89f307d427c478f93e611823a1c4690f1e1d0a3e8c57306b11f3e20280bf07a91f3636d86d905811f2e2ba83588f9305dc34147c7967a173c39d47c38c721f7433985d1137219423dfc833143114e636c85388e772cf4419873a8f67174c33986508a7f1afc29f47b1858e11a441d88d48f5b287c50e882f0f531adc16347a3935e26dc2a347a18d6e1a823cec9ef13e20b023cdc8270d351e5e2f587850f2b1df45ee87788f1727bc3c544f981961d420f1c4ed09f219120eec1dd03c6127a3c9c1f102b91e4652e8a5f058d172641385c8804f2cdc013849a8f1720a42e44771853a0a5a3b7c03b019200c203ec08100fa130a3b6cb4109da130c3b5c1f903ee0afa3b4c1d303ae127a3b3c1750d0510ae216842b057d1d760dc875983a6075c162475381ae10141ea475184ce092c122474f807a00c2318c63107b11d3617482eb057d1d264fa89f705811d1e3928b388e87140c3c584688e8327d439fc83f0d351cf677a8ef70aaa3b6c75e8ec68e772cf44d98318892f26dc17f87ed092d1b967a08f50883b3cdc789841c8dab3bb477f46d39d863b72368cec31dad1b3e74e8eb28d9b0e1474346cb9ce63a1a2dece731d1916e62de85b88d7737546f546999baa37c2306cdab1b7d177e6d58dc48a8315046cd45bb9aba35da1e6c3cd1ae1106e6ae8d7087d70edc2ef8e9e876f0e142dd8e88870b0e141db83eb083638f21c2c3851ce90ede2da83b70daa380a2dac5b50da637b22dac5b30da2375a2d9c5950d9e37022cac5950d9a36b22cac5410d9636722a0c3fd0d76361a1fec3cd07fa35ca1b1c2cb00260cfc1b143cd87ca0f346af4525829e052c2a0452395f6248a27dcb170b29105e58a8698854f105c1534051882e0142047c4fb011d05fe292817e84bb148c12e41658a460592187c30f0dc90d6e1878ceb06b616d468143e5861e0f942d98cec8a2f145c30645bf8b7e183236ec5170db91ce62df86dc8e3b3d6c7b6471b9eba3daa389cf5b1ed51c4679e8f4c8e1b3cf47a5470b9e161082383cee51df51c167718efa8e073b9477c47019dc63be237fcebb1da11bf67498ea88df73a5475446f99d2a3aaa37bc4071cfd0e0e6fb83828deb37e41c146f39b9a3782377cdcb1bc11bae6e68de28dd3368c6db400b8016364a373c00b1b211b9667583e4861f1b941878cc28dcb32fc66c43c59f820f1220ccfbf07890fe67e08fc487c73efc7e240c1818235ea1dac0c11af1002e060800b1af90cb61da8d6081831b941f1841907f203041968d2a8dcb0ed46b246e1876a358a1e2cfc3078914667da85188c1b3e9430646dd9f461832305cfa10c151b5e7cf860a8a2f3dec28b45bf9ef2145a2dbcf750b7d16b67b985ac88433c64210441f9e2e107a27fcf1509fe16dc79044ff89fe3cb22efce850b770e1473844079c86101a201ce4108050fce71f83f28b7338ec1f54385883616e42dd8e39070a39222ddc5bb1cad16e62dc8e64870738241c143d19c0e0f421ddce05077516f670083b688371b5420d85bd1bfe177c70745bd8b7a387236acde90da7374c368cdbd0d9f36a4366cd990d97360c35dcd6f07fb0f346ad43e59a020d6a1e6c5b50d760ff41f28d2319fe0f3235dcd4b1a9916d667485b3997e335219ecc53067910e6628833c878b10e41e285b31f9d0f161e28fd6887310e42da85b31f9916d61e28fd48a2f145c7c785b51f09145e28b8f988b7f16fc7c685b51f0516fe28b8f968b5b16b47c585b51f0116b628b8f94884310842db8f24884313fc798441f883e16dc791441f89fe3cba20ec41d0b6e3c7a20ec4ff1e55101e203841d070a394220ec5bb1cbd101e2dc8e6c8807100c20383851c9d101e2dd8e5c880716e473543f387e6100c1c28e4c880716ec72d43f38b7239a21f5c3eb07e60e1472543f38b7639621f5c5b91ccd0e0e1c183eb0bbe385a1f5c5bd1c490f4621083d10bbe38521e8c5bd1c450eee20f83bb0bbe384a1ddc5bd1c410ede20e83b70bbe38421dbc5bd1c3d0ed61da84070182349c1f943b59a9635421adc35b08060fac1e88d2486b7352c6a7433d877616b419e83b706b60ed42df46238d762ce22c4cf8715223e222c3c7810f0a1e1c3c1858710760b1c2c688cf0ab616220aec2cd02ea05722e4c00110ce210441045c3859617242e1459f8eb61d5c52545458002167a03fc2cb0172026c03f4539859a14e2161c2cb013e01fa15eca5914b6) (q (ReplayFast.packedGroup 6 0x18ba593cf07083d2c96030803081bb037415f4b238f221adc50c4b218d6219f258fca5d107a293a58ec6b91671149e59c85270c1117062e785c0963710241ea4b19819e034c15f412d82562d9409646e18dc21c3258bc0bb134d0a8641a82a094cb3bc427fca651e0613fa39ac7350e660b0258accfd027e33ea587cb11134626d45874b1396220eac4d98b0e91c33a5c4708e988dab3a5c5d18e98883b1b5420e4b1192120ccc59e4b0f86662cf201cc86500712c260318b3689972d042628ba909952c065618b3695ff2cd40dc8b63036d2bf63178cbd0612339c4ff80bd19a20f9257dc6250b961c8c2e0452797c2149a579cdbb0bfe370c6ec49e7966a15f44f348898b6e298c4444aeb9ece16da53ec62f14f90c6618c8b3c8bfb2ce43f585fc95d32ce43c1835a95c7243c48982c08b83244c2fa83d88ad315a42e04ae1801a0b7c01e8ad88bbb377c2ee8dbb1b852b7e1208b7904752b763f58ad695b7034c0184ad9857e030c01845718ae20d6256bc9b90afa193a56ac90515a726d44d14ad1819e2b32567cb35049606ca566c09d0cfd2b2e05c80bb057d2b1e5318f46958b0aec3624ac389160dfa3efc7df14fe1982560cb9706ed2af63ff87ee955f18f431d82c0955704945bb812695531f6c3044aa78e6e2bc45644aa590921b12551c39917320e5a550cb3d06f62dac1ba4a9f8ffa1dca54ec0a107312a6e3ee8a998bae193254acb3508ea2a5254bca1917b2287a4bdc73715de2b221d9c97b0f22000c1d982c4952b01240d84a93826a04ba545c8450d3527d64fa8a7695132cdc0e58b6503992a1e3158a7d9372268a53bc8630f3529d613a837e89ab15f426a4a7393da2bb45644a718c4606d23f0c7db0fc206ca537c0a1024d29b60948073024920762ed8ea08537227440e829b058d2056319881494d7032c4b44a69968207d422545018ce614024e8c85f137226924e7c13702722d2a445c33105721dc242dcb350d722a1c3314589813e0cd21b8c827060902b659e8371174a0dca055c0ad0156126a21cc589139e27447538eb91d42222a196c4391ada2cdc59a8d5912660cb46ba8d888e17162442d45bf8b1216fa370c9cf0e1510764e889cf083916b62c485ac89ff273c27f45b988721b821c2c8f50b710cf621c88f5067a0e1474643f391ea0fca201c8f508051bde47a86f6876b10e41da4a6788720cb2060c43901810ede21c88f5067a0eda366c33d087223d436645b388720cf42d943eb867a10e447a83eb1d650f3619e8439079916d621c833d0b69150621c833d0a810ff621c833d07f90f9621c833d07c90c2621c833d0611165621c833d0b2a3712374c00b0dd11ce62c487388a2f162428b46dd8b121b722dbc5890b6d1c464e887108e1b2744386441f939e107a210c9cf1e1a1082532c9d11e71298e4e88f3a94c30ae41c94a5796721c7c524c78506a5291e163879110762942518cb35049606c2511ca910a6120964208824921b1a345f686849217242c48682c0942712140bb837e941f2bbc4ab4a0b817e04aa503cb350d3a2f642834a01967e122c2984319936a0c6216bc2d705ba0afa4ffccfd0cf633ea49ccb3d1d7e155449c49fd8f2227b42a749f993da1e4450e49eb84ce09024f4cb350ae2279e3f5866293cb0cf421c8d6d0a81278e2308bb108c527864e989ac88cb2cfc23a84649393146436b84b51391277e3ba8be10ee51c9e3938b38938b1e142f587768dcf1f6c59c400b88721b9c4ef8d6b13ba271400549df876a002a4eec9331aad274679989f31e6910e668f86231a410cf619e85810871273e7888f0f139527267e383c4938b0cb406049c18c6617c41ec49bf817a09b447c485795722ac4525405780ae006401841eb96721e1430081eb0ef10fa61f483f116950e8e05e885685670acc1d186c4851f0a3c52942a3905e22741518a1493570f7c1ea41af835e05a416046378c6618dc160405f80be269e01d8030933726ec1ef89a8932b0b1c3d6882f054622724c6c3270bae0de240dc6750af2206c33ccbc50c9d19de33b867916990c662eb8318930f25e45e287a080ab006402a8030897317c425c47a196721e0c3d0497996721e0c35b85608523225c148889492ef160401849718fe608fa4b7c60904861a8a4b6c03f00610a3e1478a4a80a301440c04969849608fa4b1c26d166d25861bf808b0e9919b6234866d058d222e75b8ecd1dbe222a4acc469058e20bc44e495793da197a4a9caef0fa523ce479889c929f099c11d493f9ea63d8a0f3cd7f03ce360249ec6c30ef524ee6b6841a92733b1c2a1cedb1de10d6e59c86a117ae1a8a187c4690b22150a184c30f06120d6a49bc0890eb123a612588e9167124d66bf870f1b0124ce6bf81db1b0124c67a18f5292570284092492987c61062493cda71b5d2496136823e84671de411987729247166c1038318904b209434d492183e207cc15f491f84c208fa48aca090c1124062c688ce91f3092c11f48f7846609ac29748f59c6a20d471b46a98d5219f2445c7070e7a1c2c783870d083e222a462c781118923ce5e0889a91db1adc52f8a148fa71e0c3e948e98d722cd2128c24b166a09442af8b3884ab09542b048e784da0492462c787169922f676f8ef491632cfc171880e914f09b411d489380c21dba447c2690a1d20e623482c71072) (ReplayFast.packedGroup 6 0x30e6315888e96ab2f7461c41919672175c5fb864d03222d52621c9d7135131060c88650987f175c1914c3d86c2130a61dc9b50c991cfe414873e9033175c40c49298a2e182c4944c3982ae056c61a4c3782aa056461ac79114aa153c41d86bf058d308e35f854e8b33213c2bc859880a7308c16340198032014a619c6cd0d9d30c631485730c9930be4688bc311a9300e2bc82c697e316045384bd7848e097c12044b98e4612e218cc82906312dae47d89d31351247e123891e96cf155475e47638f0a1e0c46288e5058d1d7e3b1875f149524a628c84b512511b5e36b84b48c0f181c34a443996ce300c21c49e597e22f5c4f2470b98061c2a367cb670d9d0cf65f88bd716d60cf237fcb670dfd14d65b385348d9b2f5c5f886cc8b672f5c5f885b2879b2f5c1e645b597ae2fc42da454197ae2fc42a043fd97ae0ff2184cbd706110ec65f883b08b2b2fc45eb85948dd32fc4374400b97e2002c6d18db88a33300c28c44b5980612d2616cb671d6d30ae5f88da098532fc46cf4c2796ce3ae2612c9c30b02193240cc9c31031308e41d87b117862342610c6c11495307e4ed854b8b1e232a249c54b0926140a029c05300612e365a086a5171a131260ec61f0a02195a60dc29317e521563c188548a0b00fc5d343eb8fba26d43158504876f2fc45b38bd7076e1b3c36a83ea9393300c36e89c89833183434cc6990775305e4eb8b7e96672d045994c15843a24141bc4c139066287a608c02d00ce1562206c40d0779303604a81b882df20cc437415f82de057c3414c07968224142c146d58daa3a0a601cfaf15f23ec22eecdc90bb92fee59c88d911be11a45fcc5d103bf2fcc5fb41dd83ba077c08b4bf78ca22efc32a425584d60952282c7450c3a19340c8850497e7182428286a297e336543938d9697db2cfc23a846097d72b1c7ab4be590ce21a416046bb94ba287a2bfc6bb070901362bf804d16691b461348b1904751076368841c97c720ec4684be184d2035c11d4bdb84d2092c05e824497b32a14231469b85822b8c34d43e587ca2f5e65d80d919792e166d88dc317092f4e20f8e8e97a32cf44e185d70a750d761ae839c97931ca439582c093ff2cfc3d343e587ca0c244ff8ce6978f15cc43289b9113521be59e89b30b351e9e23a84628a571fcc3d386f2885710ac295486d90da21bc326432994a22fdc529414382860ca42114bc18096012444d44538146114a5dec84911a12eee1dd8dd91bdd2e961998bb6872b0e4c5d28394977324e427f4bb7893e0acc1cc80970589281e3008a06976b0dcc03b837a87772dac1dd438596d60e121e8cb6b07a11bd65b586f487072dac1c143b796d60eda366cb6b0d990fae5b583ea97672cf4162849f053e0de25d8c621137226b25d7c2ad052d2eae1cc83970826212446a40a5814a02540db4ba781aa0174018493786f60ddc14f8936974713442698b5a9743229c59b453389a614ca10ec33712122cf210cc21d04320dfa27bc4e909ee19625cfc3db065e0f525cdc57d16690c6e4eb831a97332d0447f865e972b0cbc19b83aa957f2d044828abe9727018c473464596822c34488864497232cd40248a30971f187c3ee87d4924f37742ee85ff124d24be031812e925b081c497892d05352e2659f847508c12de64f58b79129d2e1e6bf87171b012e166ed8da50c192e0e4978a149703292c6058a4c96ff26cc42f822696fb1fcc3794b7b9366155a5bbc3270d412dd6586897a8aaf274c2ab472f8e5e1cc4160448d9d2e123474c4b738d8219f25b8c26904752dbe59b826709412db657387870eed2dae6fe87f31bf503060608d6d1ae92d9e7578ead066e242459e4b658d7220cc5b1ca151816285a5b0c1a5058d07a60f4822505810d8e565836296bb28645f78a1c96b707640ea8b4a86d310141b44b599ab216ec59a8d891b1624cc6b5841a95a70c2c5694b5786662c445698b3c8c8f2bd43234b558c06281e4b782c68bf73bc477985fb1da61b424b2cb350aee281a28dc9650a352d4e19b89051679281e0c68a0683cb209c40b41df83be079424f46f3847a2df412046eb8de61bac6e78dd11b8e2e446dd4a6389de130a51cc23b14f9186619b832f0c3128ce4d98905135923d632782030c991c463cb847d08d21d0c35f877b147228cc26b470d8a8e28622f0c343080a03a42f040c989da0322210c4210e210fce210870c87770eec1f943b5876a3632060c0c11b1d1c465318710880f298c7a44403880623d42038e80965f100c73e441f880639ea06ecf09083d036e06d80dc8fe72ce43f94b2382aa2c8a507c431141d2c5e4e18b2e90b711d442d405f8176017a412c85d1049255e4ab8b40930f283c5a04971930e2ce248bc7dd12e115b62b68b3e8e83245c3a046318e56173c31845c993de17224fac72d16711d3e16f874e86c700341b1488b80ba2c5a213c2d9084e222a40ac91310291f2648c89f4885310a43e4490d921a2cf25a8c7230b8e179c1ec4b4f8e521ab436c867c8f17240c3c547bd8e4e1ef411d408d864e02322ddc5b90b752d2613e87fd047d2d1e198839e8b831c8c2e047e98a8e0af43f48650968b09f413489de96872bc42c14b3b884e10a415f4b338e5a14da598cb4109de1312597c5d712812cb62bc889a965713bc14b494190662502594caed08f118be4d48227047e)))) (q (q (ReplayFast.packedGroup 6 0x190e59c85d705562cfc59b84850b92217c4d98a91166a149432187e90fba1c7c54d8a5712de149c2bc82c716aa16623f4c5c910be14943218833189a07ec0fe874d08c21fa45a88cdc8abb036c2ae4b55940a1bd23f4c461150a3334663472194f2296450f452585b62fb2229c08d01b90aae42f89b305562f6c2ab89a908262ce42fd8bad19a90aae59f8b3710be121459a89b310662a4459c85d7162e0aac3158b7f0c7e1f7430e8a9b184a27344ea8b0504160af42bc8cdd16a90aae59f8b3709163a0c2ed8b351266356466883e50b7631ac53380c11b6a36ec6e3892700161bac6f38c6d08061bf42428b391366217c6d28daf15e627245978e8f1d4a1bfc1368bad1dce17fc2eb85fb1dfa17245488c2d0c1a15fc73c8e8b18d230ac38187210aae268c4d48ed30556104c4e683331dbe3bd4593842119b627b45778b030fd2149452a8849154a0e6c257845304820b043f98c3099bb2a1423a88ed0b31336e7b88f9d1931333e2308bed199d2c6e05f8b1a95cb2b943494c27965e3a3a03fc1f900fd2b362eb87dd12dd095e12b8532954f10c427789d986962b32421c95f1085191e58589d90c8d27de586885f10661d0455389f7184d2f365e6877c99b31e7453b82c099af18b458d4cc187e6330266ac3331991334e67e810d19f5333e542889c999b2a1423a81c899371b8464d4ccb8a6a30a464e4cc989da2a72390cb390bae1362321c5d7136620cc314862505821ac439083230d42190c2c8889a998f0b043ce86b1142d310e3108c42998b275c23e4cc386c2092c12248298bbe32423aac82915151aae38f88550ea919f6355867c96ab2cd438f8a070a4e0d4c37a8a710ec62314502860689b30364314862505821ac429387f303762cda20cc6b709b10f8e1f18418959f29c430446f596aa31e21dcc431085e2cd423a804901860ee456781c10de92bf63608be491f30f9457e88f919a1330606e8c9899172c646454cbf95e6272265ec9c30ae62a6a61fcb390e521f7461f4cbb8496322a65cc309083532de7478cb59d4a30a2372c3450dc9315e04d867e971f1c7c5c746e589d2130a1fccb391b4a17fc62b43c59e8a3d4c7b485b70a2e0fe41e284b50b5a3d9479f86e4996727b45ba4cb193a62dfa657caf7108e2e0261ccee11de92b862028ae0984f2abc6564ae1814204b22dec5bd0bb631a249bcb3d07de24da215c1fb002610aa1b1c013002a0d8a37ac011001e2b82201c6f508050e0e1c184028def1bd437b451987061bda1fcc51907f10f8e28c83e28dff309c37f4c2b984e3b32614cc271d950ed61da8c2a8183030461543d19bea0f42609cd8b18512eae5518baa94c7298c5a0473f91fa1cfa5edc0d918712c8e0fa8bda94272a1460949c78f4e2cfa4e0c1591645096e3f9825a886b27cc21a47f18fe2271a40cc907138118c64f886308973172c25c45fb90322cf2295c7270a5514e65098b3683d31ccc4f886c10a71058e3118162811b17ec49c406980e201a40464187830e07a2302c3df0c0932b64d989e0941723c447788c4939f273c5054cab8d822a7e2fb8a9e995317bc65245d394be1af41944505857a1e442e98bf685bb0b74282432386462ce24e3c9c70cc1329e6ec8698994b1b0439087769947189431482c0994306141604c9f8bde256a64ec7011dbe1b8477a8c9b964e32667a78f3f04e21c2a64bc351162d0ec61d885de992b09a40fa823a925316dc2d6892897c307d45f045438a8603725afc1b716be06d2196c32d18512d665ac8c2899271d640da4c918bfe3762647c6950359154e28085530ca532361f289bf19a12eb640c8bad162d322e1368244991333ec0a4c14702910a3e42a875b0eae0a3a643c7970fa60b1a642cbcb06190eee2ed83ba99072b7c11f80c706c132060dd86f303f62c6263fca5d1076295263ec275024931ee0508275155531e60b0815702b6291a366c1d50d9931de2038f56875f01941d74c75848e0912318c7210c611c8e59c87230c4a281c620cc410c9931ce424839498cf0f941d18cd0985b356459a8b371ada24cc633481d903a30b2638ce8b18d1318e2028c6298ab3a0c2ed8c5498df0cbc08b839c98db37cc1e84a6189d20afc1a58a6098d7362461449c18b9e2702634cea11859179e0248ace871f09d41c745c38bce170a633c41b0761012e02580491129270639189c0870f1c8c1c34c6585621b12631c09d072516664e1859898c31afc52f8c5f8d6e1a063c1868098bb0ec46d84c5b87621832305c32f068f127c1a344b58c1612d262cce791d15315e306857e87773b4c6e389271be60f4420f8dc31bb21bec7478def1d4a0eec6138e770dfe3156745843890fb2b1c7ce887c96cf3b6c5324347873a0e641588346939337bc1dd487d9eae3d9c2db89c8829305245a54615814218522dac0930cfd0e162da83848e9f034404e81248e171c4c563887d0e15166623485988d9f15e444b45fb9d923b6c2fd8b671de11b3612981b28c631b04590451380ba02ec3a744938a26124a2f9c0a115550ede16085f30c610c7e36683b70d9e0c7c73746cb8d961b3a629c7210e460b02486c95f121916c659c85b098a3373c3c48dd0875b04f41d680b6989f0d141f087ce989b035c453444b868a112a625c8330a75312613e8ade96af0d145ab4c47939e04ba622c6b90a4d) (q (ReplayFast.packedGroup 6 0x32de1d38097026602da648c0970d9201ec093459587ca16e46ba8c6b1b6216546488b388d9b1b3459a46dd9ece16dc36e47098afa2a0c3844b1b87be2c6a5c9c40901ae2e4a491cb3904aa248a63ecb3f090a109430741879d062cbc0c34ba791be2cb24edc1ed0f291ef63de83d08fd316cc3f445ed93b617b44ad409b813631f25afcb5f16691f1e15f874d174d011e4e180468f1b1e343a146cb9cde1b2a36ec6dd0dae0f8a2f4c5e907b11e6e588890509d21a92333cb3d120e1f1a0f3c8410f3507866bf8d81166e079c0f041258146199c0924cb1812a029c544464596822bb43224205893e2a82101c3990826232a02dc1d700b6009a003c203040a001a478c8c511e20e02656ca8319bd32ae4e1857d0c95327e42f8cac96e723ec65849bf88da2dca05dc27d137d00c605d803098cf24146594c558a6a1c02600c90506990f861f0834f16352ffe13d83bc91cb10c44724be78eb207425e8c05f057d173e59c8af28b63173c2d84bbd926a2e1c1634b858f9a06525b2c2750c351d564f78754969f1b045a74b438bae16c24f4c9e905812afe5a0872d161a2afa579ca8316c921965a0872d0fe114764e1857d0a391cde5a08737168507860f082c48b832d043968582877f21941df44a184ea1282221c63b0b810ede22183b6937f1b0c1bf45f380c609d42f949879ee216da3bac77517ce1dda35ac6b514be286a4abc039102d10362728b4a86db1394206435786da0d5c262493b936600e44d443cb88ea0f2a47cc5bb1276304a354c6bd0d5117ce20785f291cb122c29848299b4a36bc4148b388fe3160c60785368f7b30b45c2475d9bb20f4233aca5517ba2942025c04b167d180e57b8caa89b3107c65b41879d1e061a22ac1550d6e1aaa1f5c26d0e9d0eee2bc86750c9d061e7698186855b189c65e408d8fee1dea025cb39166a1ef459b847510662a1422a84511522023438f83bb017e242448189071802217c1f58cc7113a012c64f82c90b220bb42ea860309b21a843f98297055a188c3ae43eb9802241c59c871f0916121454887dd0bae30fc31589bf14ae149c351830b17ca2a6c1f581670dea20ec50288d10fda156c472898b13aa1fc446247bd9522023459b83bb017e1ef2471c9c311c51ef659c8c010f7a23e442f8c01167212145488cbb166a0b7c16c8bc091f311842178b3511162f023dec7dd0bae30fc47145a990be1c7c5de44d9966a2f021fcc5790c9d0eee5a08a91011a1cdc577822596822c34603408d966e02342428b3e811b2ce4046863104e23cfc26c8f9d166e2cfc24583f9017e3dc459a89331ab2319c2dd8c6b1b4a36bc2ff8dbb14ce03046da8dc7124e002c3758de718da100c7a788fb18020c2c1128b39011a18c41fc80bf06162cdc6008b3505922cfc66e826d19b61bcc27781fb199d08961dd8cdd044a3bf2295cbff17a113661fc8905017d10e675286fe87f32d044828aef16721c944ab43b98afe17fc59c422581ae06ea0c8c0d704da1ef20c3ce6f0bb639dc75286ff18a902364c38b35120630040468225030e0c2c0b5852a811b261c48288fb1802240c79f8f9d16823b4c59b8b3f090a09c459a89331ab2299c6b68d7518d636ec0608db51b8e249c00586eb1bce31b4201848b1d063d3c7b88b391b4a36bc57989c9165e3a3c37c8ce311f230b41fc8e790b523a2c37f808d167e122c7418de71b76371c4938c6d167236946d78af313922cbc7478f9d16823b4c24282711e9e3dc422d81910a4a3bf42ed8438832336946d78b390bfe09c47b88b3f1bce0eec77e82e919c902360468b8913e610bc21883b90dea175c26c8191122e315406d8efc811b3cfc73785bd0d9630ac0468edf0e0e1cf46604ce585d60d846264ce3966e09b22f3c5e71669261e05f898716821c9459c43bb9d0636ec73783ba99c32a1423a8cdf9066225254cc833113d14ae59c87270de614ac1258a9899bb1fcc12585d7186125a605e896899b707f4067823a91c730c418546cb9d06176c365476391c61d8a627c2db189d333e59f844f171132266d78af287f336ec1fc4bc186c21722566c2e907a60d8412249bf959a2ce2491c6b71429243642e8861198d20366448cfc8fd317fc34c46438fba0d4a302c5d512190aae491829b0b3502fe59f8b37055602fc22d89f3091612144d9883315222cd432186f50fd22ce44e086048fd32a4459c87e9137d02fe59c82ab167e2cdc5e08b35136620cc1a280bf080a333c40682e905d60d82406c85f1356203464f4ccf966a17225dec9d70ffa1e5c6014605868a10bc21880c510be101444587cf189e26ac2778605101a027419382c708d219fc44d84ab03122ef463145638c72158a601c46918061ec265dc71f1066175c3ee89710a4e295c2cc8469140a226c37a8579140d327e2308ccf150a23b42344c038b1a11f25e0cb3f15222cdc59c82ab0fd226fa5aac8c50ac126fe5bf89d5139a1c7c42f8b35136620cc31f85d70fba25c458286a314ae149c23488c519ba188c5e08a7914b21a540ed81b48fd326fc59a40dd9de20372321c85f13a6211c57b8caf11aa1afc46f846906a2327a2e4c0bd19750aae59c8b1705562cfc59b8485136620cc548864313e610bc21889c10dea1724315861d1536082c60145c98dea17244d980db0fd2175c26c47e9989a1c9c0c887f30375) (ReplayFast.packedGroup 6 0x2a1442d853c8e8f1d1c53949f593121d1c539496190d20b8c1e488d311aa01942c78b371522239c453826d00de25824dfcb0d12222bb44f68cf316711f2e36d87ca873f0aec207839e9307270c2be8a83153120b657c84e90d82153a353c4ed014209d4074812700e60b1205bc13f016d011e59a857d008d141e57c84e9170108e63158b0b13aa2742023c85f0c562cd43f180470f9a270c47a82390a0e11a4353882d113d252659a87cd0cc51a9e35388f516c11f9659f82e7140119864e18a7f0fca198248ecb3f090a109423348e587a6173c59a489386762c6a3f4cb3d0c5626d43ee85d7183618723d3c9d719c51e3616d83d28ecb09d403181d08dcf172c16045e5977e2272206c4dd0819171e2e385e507b11b960fb81f90c691a3643087d08c0b2cf40a9815906a223fc34645e18afa1f8c32b459588d211f211ec7f30fba08f22c4c405173d0ed61da8d7f0182299c6ac8d571716360219bcb3d066e24721fac9cb07e9013e2c0804e87c31fa459c42d185a20f822a6c2eb159915062a085948a8b052c4df45259366337222ac16108a912864888b53120a32f459e42b7856e1e3223cc4a1166d079e4f781e688cb27bc545443391ca2cfa215cb65166d0fc647d8c9e87a71e9c59f43cb85a60f2a12bc3f104ad0f3e3728b408767181459e436f8a4a2cfa1b4c7fd171d05be0b78b3c86932d042a684c286830d0468542e5811232da0f1c465167d04965e6877a81030d242a2407984fa049202fc2e511250106173805e805f003c215402d967e2cdc1e982e905d6078c17582e9166e0f241e783d310d600b45a0876d09da1f5c4f9845708b613bc264809f0cfe34ac1938079003600740178b390102162459e873b13662bcc41988fb166a14ec1cc81d700820ecc0644079968213b42648b39013e19fc19382cb09da01e41938b3713662bcc419836f166a14ec39d894900ee03a4162875902e22a2203ccb3d0b1226e43ee8c3105822f2403c41e39242253a064ca7116b9020600184d50f8626e43ee8b350f2213f40eb8bf116b901e6358874a805f09d41b4402d85d60ba44908b0d005a2ce43968a72805b00b416682db10d62ce439680c91a1a1f6c35c8a830ac210cc59b802d05c62ce43968b0d0192099c35c886b07a60f3c1e48079167a1b9c5418175078627b4040845b086200bc6758b33142e127c0f144338866260c0218575098d10ce4f687db0d722c343b28cf283c720d460a40c996721cb443583cf07920b8c0168b0d166a078c4f6808108622bbc32c4081966e0574064898f010103264f68b7481032cdc0ba8623010227b45ae8a5d086627b439688491452032423c443388662a440e6819708cd10ce311872d11aa237c47887dc83c709d459b4079961a24144d98563014209d40968369167224140ba8b0d0e5a2ec41108079141e057405482c513ee03a2016c2eb05c60f241e783d310d61d3404f867f064e00b42c48432805b027c33f832714662cdc04f867f064e135459a862b137204b404d802d00ca01d413a82cb161a27d459c87dd1862301c4e9898f1a5a0c94160884111a22a4467585e113f6078a603c9b9186226b4192804297632be42768c0694670b2c58689d70c7228cc59e858913ea2ce44dc8bb10fba24646188325058134b646f88d901422ce439681df0ba2175c2348b3d05de127c1cc8cc915f2160a695c1e70f16243c59e836507312ebe0d6847c86d302841b445e99dbe31a45d745c58b8a17a260dcc41183533064f688008fe31fc45a04baf9e7e2eba650cb39179218225d7ced30e7a24e466047498e92285a14cc299175d088e1118ca09a530f741eb8b5a91032204234887b11e9349e41a83729a4b1cb432c4d199a322ce2691cb3704da16ba690cb350d5a279a68fc6270fa215cc29e4d1d80ca126a68dc81b058d2efe5df88989a331744300402f839a00bc1bf46518fba193c32885790ba21e4268bc3a706ed3456361837e810b021456845e7966a11d42f3473796822c3448887369a270d84688cb19114d343e59f843108bd343659c872d16721ae43ed880496572cac15f4d0b810a01fa684c9f308bd186e586861a8c8f1ff4547864697d31ae450e476597d21d942b04d07918a1c7c3ca4d058aaa3bd22d8c5b116710cc659e8331053a0de2681c01700220d2c27683929a032a142304cff882610144d24cf98c6a1672545c827151533de4dc881a872f2124423839682732d043928aef08f104ae09c83ff025533d620989d307311b9e19386e70c1133ce3968ac8812b025405381ce99e32cdc24282b30b5e33be59b8759058a05cc5444cb18d72285a052c0a5093d18fe04187588c37241431f41b5996206d2189c05b091633ac1a3849f06262a8c30d809f0c6933b63b4893697a318d45e84ceb83a633aa232c48b05a61192080c101020606ca675c171039933a640f82c686c702741b141b78c461ae40db4a73922229ca24ac7ff092933963fe89de80b72cdc245805a99c7217c51948f1900a095416348ef966e122c0318b64870323c4477838094172ce43518a0b140d1516217854480f71fcc125864c80ef01dc038839880e701ec0398398859f0afc1678b2495832cf45608374924f36bc6e48926997b008400d8097093e0e62622cb390fd631121aec5d7136a19421aac35506b932ee19882b90d89))) (q (q (ReplayFast.packedGroup 6 0x2ce210ecb41068a0ccc59e821d16fd154659b8111046e28bc51f8b3f168212142a8842506662cf450984668c17347c59b45e9960a19822d0cb390e5a190a188c311167d111675f8ed31cde176c73b8ea51d1630a42f4443d8a02322218acf3f1d06176c74786fd0c150c4e57785a0823f10f408f431189160b4c1e94111967e044406b80d3019e13bc2a48b40854727cc548843d14a9085e4f986c3088a293a0f5c7910ce901de59e849f058a01dc56041e38aa22d02088c111166d06461a48b3c82f72d042748348822334bc06c817b167a217c0888b0d046e34bc0bd8b3d136608d406c822f022218bc3e0821d1802130c2e781e3166905ee6978ceb046e03640f58b3f101e217c59c8191166a1ae43ed8a83161a1f240bd89a51292221c2ba874883232d0426583491a622a6457c84d3046a122c1b6833316720c5418b83110322141c24e81dd0c320e6c3db8a3283d708dc18981eb1a5e0364586885f134a26e20f5c34916721c7c0f1cb3915f234bc675823501b208bc42f81e3159a18643db87af160a2c2c3e981eb137218bc05e883110020b1c41782a30392179410b81bd1415186606c89a513710c4e6758b39046e34c458689ed0e5a196454c80d9046e34c45868619046a2cfc189880e9a632d045348ba9069134be4588cea8cb32be427686589a5b05c40e98b6899d702f467547e38fc62ce45e486b91a57172c3044d219996165268fc177039a065c341476782ea1d9c0cb81cc9a17112c5a04673998219cc6444ceb81b22ce438f87dd12e2346465b8a9110be2fec46a4cb788be14c4233886b150a26e4234895911a6062444b49618b1a2582022c04503ae06ca644c7dd19112a6654c8b3d01ae2dca54cc0d7153208dc65b8ceb168213a41a44d059372155a331c66316692a6654c8b3f196e342c11a80d9017a035c68f8a35161228f44e98d0501b2217c4e888d50f5e2fea68fcb3f13e2274c6578c7d14462c1c4358b9d137227442ab87c51a3e2b8a584cb0903212a6605e80d7196e036454c8a9108be14c4583886b137230143d78b39135620c44004a99846e32dc54c8d21108e2952690c0d9017a035c4dc885f180a26e45828b0b057a194459c4d17831e235263fc9ed18fd34560ad815710022a140ff4d0d8fba26aa3bfc2c710aa17bc3bf4d0b8e3e2ce2682c9710e3e2ce2119c7fd0bee08ca679cb3700c62cdc0bb848f06fd33b659a857d0cdd33ae4e985488d7b2ce439685608cfb1af433e4ce383b61c3c59a4a8b858200e45454cdf905e0b1a66ec491077932de59c8cb7167d332e0328a9106fd30164d28c05134532de65b872d168210c42178b18996f2cfc65b8431085e2c6265bc9f30c8932b6542880099573454590460b9d4a332a200c4010c150336066802b057d327e59c8b3d120a1fa264dcb3d093e2b02644c5d117ed31f6548846698a3174416349e7966a1f3454186b913cd23e659a86d91a4120562e588148a13217c28446638afa198a34cc9e51b4a18341f288f910522ce4628869898932ce43ed85b0983705140a58c1997ca274c46544f789ee2eda044cb3d0112345a49ecbef112d1e4e2b086230f2624f43414c1583520b1a603cced03652fc635c89488dbb3d5c38d86dc97bf2f7c33742a991960aa44694bcf966e017423c4bcd92e60b1a2a8c4e90aa125b616f896c977f1dec0f787729763204c3f585d7179e32aa5cfc57519592cce5a089ed16651f2e0a280390f952e4e6728c4913bd1ace59f8635101d1a063598680971f017459b430f8f2e1f4c1878052971716a43fe87d296eb2cfc31a8530949b2bdc4238a4c807b031c01e8b2496d32cdc0e68b69039d2d960fa8b391b4a3222583ca851522119a581c83f08d12b3654281fe95332be4578834895172b8c2324a6b9b7617fc60c42b389d20ccc1594537866614da519c0a313bd28a65e08a1785d6222a507c86b0b0928065428c7c93f72a0c658495f92be2d02309c4110c2527de193835293eb2fbc44d49bf88fe12245a549ab9672174452b496191be11f24afc42505d20bac1b083ce92033dc448e8c988e8f09b419984050a9a26aa346c8df1201197e42484d68bdb26cc66f45538b160d62297c5cf07962cd228dcd19058d0e4679f8ee10e0e341464d411f888a0dfa037c91100de047a0c8c6c3160105ae2f7851b12b5047e4dc86290aad022e27f85551de101be59b89d3137e27d43a3899f032205ac04580d716062c1c59f8869108e3134136868d047e2ce4393806502ce162c2c787f300de122c46a87b1092623d453585671669022e0b581910e8e267c4df8b3f108e1a34032858f166e313413680d70e4e08fc3f9806f090a1afc297825480df035c59b826d06fe022c08f83c90e9a01bc473411f8d8614c408f8445072105ae0c889d3167e21a4423818511ae232c46f82e302d627dc0ac8463150a330459c416b8322061448889d310d227d459f8747133e101406b884711960b8c46b88d911be05ac57682c712c205340a585ed12be081c59e865f0aa525864b0895b01462e4c59b49f7908e232c2458b3692c3082c4af8207167a194c32fc32f135506464df89f512222cfc3a3899f12c22cdc576819101ae229c4fb89ed05920ba41b089110cbd27de5488a23023e12fc32f4961966e211c4e9868d02ce22bc06b826d12c22ce411f87f50fe6) (ReplayFast.packedGroup 6 0xc9c0368325167208f21f5cb07143d03ce541866c811b21ac1718469011a21640798b5c86872f7c338426588d211f42c581670f622c1c336411f905e1a3c4ba83a9167903ce43582e3166e12142348859011a11f403282e905d6047c42488bf108e1ec4601858b080a23743a6862d06860b2c631809d0e9e04b436486af088213c4270826501e6258c59a411f8c4621ac1718b37090a11a442c808d08fa019446a8a451486047c2c583eb08560b2c59b886b12920b043588b3888571d341668429085614e44a4872704fa223416043eb8b1a290c5228b3700ca10141f584050312188c59b848500ca0b6c175886b0e9a2cec0bb8429085614e458381cb0e4e09f44278773167a028c19786c90ed22c7459a411f858e11a459b848510d60b8c42c882f0d762a14233847d00ca047c13649638966119a46ec86b05c611a423e80650a72258a357c6af11b9252623282830e82287c5008b4091bb2a5c445c8270581216651f8a3711a902365178a2711a90096012808d0a0515ae06083b514ce16e46b58c8d1aad008e2e884d48043018c290401d8046008400e848519dd154e2b585528cf318ac54d422596822afc60782248b4b16042d246538cf2194a3dfc6b10f7d20a659a814d028a2a0c2ba89488ecb2be457683488e872a1423a8b350fd6216237dcb3700c62c022afcb390fd6157a25dc4bb09462b0237cc92118ad17065a088ff0b811b7656386dc8d9b02fc59e403b857e18d401d8b248a17142c6214197832e1d92328c92718d918be6d28926890318ac61d426184c231d223dc47b09022d2a30cc9b90069176620989d71555171e48d85c68a671b0c1bf423596722cfc2998b370916117c2998acd166e217c32882370c5e26e43ee823501b21b3441a882f0bb218642998acd10be26e406c80bd106233043ee89aa8c332d0426589ab06da0ccc2698619058e000c41880e101ce030c1bc849f03ba05b45b446cd90be011c45685e48ca326e43ee883303922d8c47686b106162c5c4d5829a8c5f2cf42fd88331206072431745338a662d0459f842f08622c62248cd2d09da19421b6c49106d919461998346808b011459a4533819e2cfc58689f301a613bc5778d25167111de12684770a65021619982bf06c20212286c6f90df61b54747443589d22e9200fc01f19ce0c245ac8c2d1051083e6d28926803f0cb44148c2d07ca334421a8121166e007c59a87270a1a21ac328832d0242007c393897116721f744eb87fd0e4e1b3410782131a323484601450d91160d8400a8b390fba1434680885f137226ac09989788d9b275c3cb85a915222fd465b4651966e007c21a87e508ae00541b0460386662c442fd450d967e113c5c44457967e122c5ba4455881e028415a8d0288370f9420d44378fba175c22a40f981f204ba15bc2d905be0d82012c8dd11b60adc0128742886b003c00b836081671e0c2c880b282c718ac4e989d0826711a4059c6cf12b1024659b817914e9007e04884bb094602cc099832d024220a4616830919ce0f946688b35166e222c435803b00220b2400689b9167e1f1c22b8c43003e30fc18541018c062b8a00fcaa1167a2cd400f87690202058a153cb3d061617ea150c6cd137d007e011801f040a2cf20c0c82f14ba287a0bfcba711be15e449e4163966a2ed41b9875901fa06ca09acae31a0904ce59f842f06c1048e15e86508243379c5b289c8816702cc2128b3e816702cc1b08b35065a20a461683e519a22cdc445805d191a0c246738121095612ec09180eb166e1c9c0fa826d15ee2a7c361837f08b62cfa091cb35065a20a461683e519a200ec59b805d016602445658c8d024207d4136822d02462cdc1368b35111600ec02e8133012e1d646068b350eb202cc1be818102fe0a9c21b84350a1a0a82099c37f08b62cfa091c131026604d43ac8c0d039d03ae06f80eb073904860598091134e284c1f2830919ce0474090812319a2058c59f49a7857e07f20b2cd7518d5058e59a803b012210944d3845b08ae07141bf81f514620df40b1816502f9284e5ac8c2d1051280e1858b7e87a30f445b24829967236944148a6b03e90a5e16c829693272a44298464593da1912443c02d0f9d20de3ff88c48cb327b432c426383ea27aa118c23104c6153a416c9f313da29a2225cb410ed6112a2cdcb3d11f6166a3e4c83710461a6a3c9c9b516d51dc66e38ddc8e672d04274833309991c8e74185db18e110fe5868ad4887710ec21f837e8c5f199c663458386ae012a2a8c6b7148d011e06b80470a910c565a983330b050876277880e837b035c02380d9161a2742088ce6f083e0c52023c21d167e15445a08111109208dc11a80d9045e02f406b80d3019e13bc5318a6915f220ec5fa8841008e26e411780d9046a04442a88b3f043a02f406b8b4101a6033c2778237166e298c57c883b17ea210416687230c5e1ccc166884110761f043db87af1326117c0de848b05821dc441d858b02ce23d44bc82c68ee311f44048b3910aa1e4a399c85f134918be42f862e808f2c644dc8733168213bc2278771167a333c68080468e671c8c11c89d113e220b436087330f6e1ebc5828c37057a2efc1fc8a468e47217c4e889b90c5e1f143d781bd058215cc3e888f5114a162c28f8bc7140630d20dec1bd0e451d264da86438bae195a30cc9710e3e)) (q (ReplayFast.packedGroup 6 0x1ae455441798f6e1f043b9416f8d2625ac4b382c680a71644029402b93da2d044f984e902de1e740d7816f0f3a00ac56a89ed1682290451d872703ea07ec3bb8b3913be09dc3c287870f062d140bc859110be27cc1658243167e28fc51b8c0b13e61ae45418b63105e0b1c2bd8897136e14c431a88d10d7606346474243966a25a4233862513722a144188958835f0d243338b3882f327cc22f416f93da2d042748ad5147e290451d89f1146e27bc60589f3059221a40b789d302f21c9c0fe81f503f60d843bb8b3906960ae436287830f0a164408f82c70b1623443598b3682f32d042748349167a119c22f8a850bda15ca0b7c869028a2d04274816f16821c9c0fe81f503f61ddc59c87850f0611a446a86b3166d05be2618349079e10ac59e846708be2a142f6893b035e1cea040c41b18b500ae42f8b37148228ec015827d04ea277c59c402b81022cf44f7802b166a05bc4f98ad508bd05be41989b315060efc3ce8735189100ae4f689f3181628ec5208ad5005602040b7417388d2226c2b78167058e234408f8ac482df2cf459b8b3f1682078c48e845f08562a14305816f0e760d2c5c1892d179e090c3ba4081805627b44f9817a805727bc4f88ad5167e27b45a08a3f148228ec51b8c0b0e4e2cdc04087730eee00ac3ce8be502e62ce4186817905922cfc213836082f32474542835f0b221e1413e801d0b5e081c46b81790b1625621afcb350aea28ca0bcc9af02f1081e20989d308690776031838c838f1d8c42a417984fa16444db88d5106e008453c860682e72cf401589f117ca28ec3938a4101021ddc59b8ad513da2d044f98b39123a117c5428591106626cc44e402b80562ce2048c09103ba073424d817300b2127a048cb3719761b1415f844d12c500ae51d8727148202043b9827d0eee27bc4f88aaf15aa2cfc1c3802b0a7201942b48a3f146e135c5fe859111a100ae4f68b41167a0ccc27482cb04fa1ff459b8b3f147e28dc01589ed16820ccc27482cb04fa2cfc51f8a3718160ae442f859102f218d446888d50826274c65e839d19e2047c59a809110a905e64f9853080570afc02e81c506fe11342c28b3700ba21ac31a802b025e164460888d5093e274c362409195061ae42bd818d068502064f68b41166e09d40bc8b3f179e07dc0fc8ad5147e28dc42f809113da2d0459f8bcf0ed62ce40fb81f90e4e27bc4f88aaf15aa28fc51d8a3713e6199c5a08bcf067e13ac35284d3179e0cfc59b827502f213ac05081c701020d7c1cf40918f3a0dfc04880651196306c20980a114c1071e15c833f166e081c1d48b0114c2104c20884d703ba071a103c85f19ea1b145a388d50d76244c20283d912b6155c103887b10ea23b441c41c780ca071a580c9d31226256a4d0c9d31226268256acb3f090a2cda561cb390bae311255fc86b05a6274c35d479f8afa26e444b4799890a2f9a374cdc30eb90c261848c131ada32e2295cb3d106614ac2fd456b8dd215aa248c491166d0bc64f88caa841b1e64104820d0f3e2d340d682f081671e140594a9f9d4e30a254bcea718551bfe75386fe94eb3a94615450d965e1432535cb2f1d21107e20f850c876b0ed46d94a55876a36d2005c3b5001503060608db293cb03046da48638182002a2efc9e50bbd18364f2860c8b7727946d843e587ca16ea2dcc3e50b710c2618485ba8ecf1d9c59b43259506218a035c06b06491f263e482c08df3003437c46af8d5e2d723f1c1450fc5293e3f48b388a8333e459f43e18a820f82526cb4316710c4e2778312910f312c59e463395862cda010c021166d171e31985c68c8b19145a0478d865e221a309cd25168109ce139861285ab1e3459f403d85aa00f23e5c14b0f9523f606982df0031007600e8b3688ef0fb423b467d93e219f20f3c85d03cd1d5647e87548ac7217c4d9830b0ac5218e35c879110662882232c863121e11924f0c85f13c128ce59a87db17e11dc64f68138837b275c0de45dd865a35b41da85dd0ee230b23decd6d076a0cb46da8a331b7615143b887bd080519466d288528ad71bac32843838ad6379c5198db5070631b46d289268ca319441c14a43861216e23b8c30919ce0da22eecdb51b621772356c819136a0c2c5f28c428a8b36ec2ff8770829f1c7c0a786d90d5a1512519c00b1b6a1baa189cb4113e60c4a1a1c343166901ce04b8073024d16ce642830e877316cc1dc4a319d063a2c40e4a13937218ac602409b8812026a4e4c19f004d10562818b4d151a235213dc27b082a337204dc0630135269e3fb8d0692eb11a44fa813292c701741bf48dd893e2a921dec48908220ef2446c4890779221e1ef8886871f018c1c747a78a0606b446a434d920a0d3231cc639161a1e9a102cb3d06660812412cc3d16811cfe4f68cc1058e2fbc4e0428793de1cfc143882490b321645b98623111a21ac17188fb1672274c5428c7d108e183c41988d50d76236443d8843058e1e4459b848511b92526201811091bb1afc526488d90662d8a42cc62310662d8c680484f88521a0c3618cae8d77345c465468f93e6117a338c57d11e919b638f87fd0f2d13c65168c2e89c32d041a286a4891f025c039812c88832cdc5ad8a8888572c445a98b40859f0364315823a8027005c0078013168213bc2254091966e018c2478090807f0afc01f82ce864b) (ReplayFast.packedGroup 6 0x1f7404a81570b961d143ce824715221b0c0c2879d167a134c23f848908ea045c2cf88410f9a16d412981b6848f263441a8247143102560a4818504fa019424d8a910ab2073c361847501da09dc31587dd06e620d414585d10b961d143ce8b6318f2270450c86f1058e000c0c58c9b012a2d7c55e864e851709f4032849b152215640e786c30c561f7430484750dda29c42ee82f70f1e31e2070c7dd01c1091e13b862b0ffe167c0db87ef116a22ec62789a4836f09dc31587dd0ffe1d6c1478a5303161fbc3274157830a1d2c31186ed0d6217745af8bf702ae196c1d784fb0dc61b7a0a4c0ed0c561f740db8327167a11dc13e8065093611fc2448a910ab2073c3618645064e2cf423b83a5022e091c0a441b784fa01940e786c30ab20a2c24d847f09122a44076862b0fba06dc2e58be5089a0a2c63c859f10820b042a98854836f2cf423b84750e9625bc31186b9036e29c45af824717ee045c0c5820906f2291c17b83668c8b09f403287fd0eb62e0441d88bb154a215402384dd0316311c32a45dd8c461ae45af8bf703162fca2dac045014911363ce855308931d6c42a883b17010a2e4f88b20829309f43c4828b026e052432a40ed81da26e43ee83530ba2172c2b086b70d6200e44ba436b839e156424d86c3152217b4423816192a22e02076cb3f02c219143ee8b3d01da1da43a4829f0b6a1584311836b0eb20a7423a816100ca2a64224896d06c2111c63e884e81db058413e80650ab2126c54881cf0d8632ba070c9b90c5609f403283270952195c07080ed0cb604ba208cc9108220ffc5ad416182c21ed216ac2d5089916d64fb837689eb10441ff8ba282c3058427a8b4113e62bbc30944f589ea05842248b3e89eb1f741a985d11372217c4ba86b70ac111263ee8065086210bc1a98327163225b41b08aa6888f25b42da82be82c32cfc3648065088e11242ee832d1ab23b4c6e88b3d0aaa3afc4998d6d04fa217c27a885f0c5605840a687dd10b631f44f686bd0d6e1f7435e85a10d6217442e582c10aa61bd41634161937205843ee89750ba21a8a27acf9d14d236946dd87bd1b5e1ff46e18ce70eba32e462d8ca70a1a14d438084f51da62cf42aa8ebf14d21ef46e885dd065a36946d78dbb1b861d744998d6d1ab21ff46738cb918b6329c28685350e023e743ee83cb10b63a0c61389ab12f23cfc7698b3d0aaa3afc2468cb51dbe3bd41f9836f089913d673789b91cee29ac27a8521159a1da444a88350e911b265a089ed027113d67418f710889113637f890082c305540ac81610e7d11263ee86b90ac1111e59e862b04fa1d8c224844701461b24209840513a1111e3628af909ea111c1df4449889211341bf4763966e1da42ac47498fba263435144eb90ba13aa3a0c9110bd91cd66ac835e8e672414564470f82761d2237fcefd164d1b763708b270db9136e27184db16951bee42086ba8dab0dec5508375064e272c3ee864c80d32a84034837483c32c540f044cd89ba134426646818a8a369c4934667967e122c298464b967e0b8c21946438fba190a312cd0d1671182e1608ae3108a29da303c26d125d13f634585d10c95003e007876b02b901b6193806d047a13f2258c671096117b64dc89e08bab2ce468c87f30fba32022e7c27d0ffa08ea2d7cd19186915d6402856111ee0b1a0a6c151029a010c0f3456992122414261405f8b9e017c59a454b817a2492279c4f304e513ae4138740890710e420086fe888332e462d4427996a2a7c200c6d51d150f96482842b03c50f6635c8a8116c50f3e3c882c70e1e1a021dfc77901761dd21cfcb351506198a1cacb3f0e9a16121b3c9f317110d7e1f28c131ada106a1a5c0d704da08ea132c26516710aee62d8d6d197109962ff8bba84871f845674201893e0dda0dfcb3700c609b40e2418398d62774184417398b62774306416984ea29ba0a2c1d703a61002053c5e7014e2a52015c02b13e62cdc426402b93e6302c520814510d62cdc59f848502d2274c01585ef0bea1e7451f8a371196019459c826d0936117c1328ce318bd05a659b8169167a2cfc4f68b4113e613a4199817b0d4a134c048c33309d21214136827303f607f40484169967e27b45a08169173a247459b416990d60514121802b014627b45a08a3f146e27cc4d9817302d213a41998183173e2cd40df820119ea0d9c3cd4201967e232c0b38b3719c224720dfcb3516820ccc274873309a613441b380bf07321b1420883ff089a11020b4c86b02d1060e05189ed13e227cc3ce830b037e26a467a83670d4905ce47d89d316f6232c0df81830f3905a64f68b4109d205a42158b3913e20c2c0158833136628fc51b8c0b166e080448e8173150a23b20b4cb390bf505161a5839506962cf459f835f05a620cc12189b310d6120c01580a313da2d044f889f3028a2e7c59a82bb06962cf41af886b167e0b4c1218145106600ac4f888fb02d227cc56641698bda05a449d894b10dd0aee274840f05760e4c2338acd0856338444e8169115a24ea1cac79d0cce2ce21afc9f3167e120c298434b967e120c4f98531005627b45a080a3069617d43ce82c9167e0b841b0835e871b2cdc13686fa86bf27b44f9817a869713a420782bb07290ae60a28be50a95090e59f89ed0486257a100c5d5040226cc443424393e6213459b41af9672))))) (q (q (q (ReplayFast.packedGroup 6 0x9f40578cd1167a10d47698f9d1dfa155475f8f7100e60bfc08481070216023c2e584d51ab2106c62e88c71b861d74088408f814a075c032862b0012272c4d2841300d22d0460281d30cd61fdc3ee827d015e0dcc59e8435055e2a1c01a876901ce20d44d28c05053e230c45d89cd178e0ebc2cb8523066e0a242a3867480e72cf45a081d303ae10d47698efd0ed207540ec85551d7e1034039839d0eb20ac47ce8b41111a04445d183d1099101a659f800913962cf405287690c562c343ee806504fa269433580af06e602ec2098a8700d203c405b81270eb2028c002885515de0c3465282c701f2010a034c00913962cf405287690c562c3430c806504fa26942098c05150e00d40e981d700d20424083810b01ce20d40758485176e10ec233406980ca09f4004866b015e104c58680a507ea0fdc577808f00d201c207cc57311e903ae14f88c311762f1c07c40e78fba0dd436a83270b0215f40d886230c1101a659e876903aa076420684a1073222343ac8ba301d601a205dc62b161a19640734035967a0294004862b0fba0bec18083e707da02ec5868035167d02ee59f81d503b22d04206858516822cf43b481d303ae09f405d83bd174502ee64d86d50d4a0c9c0c489f306a6295c3c8875b0eae153a01ac009139600d431589a3134a2cf41f68b9707ce02943b481d503a6075c46188bb017612144df8aef01f2059c36a84d100e102ee31589cb134a22ec4618cff180a019405d89ed09ee2bbc52540f995de010c2368c2081cf30144d28413153902960528b3e815f039c07c40a58662019413e852110be156424d847f09122a440e786c30012272c59e862b0fba05041e083df078e0dcc0578b0b160a2c344c8837b0ffa1fdc097807916da140c2248caf11aa1dd457c80a4815f1f7431589cb07be0dcc1e383c100ca09f4290885f0ab2126c23f84891522073c36180af0fba18ac4e583df06e60f1c1e0806504fa156424d8a91039e1b0c4f681470fba18ac4e583df06e60f1c1e0827d00ca126c54881cf0d861564495865b0b1e2fdc09e414795de0a3c1b340af86f61ff43fb87ff025e01e45b6836b0fbe1124281877515f2029446a87a7131e29e452c882b112e02bc33a4141866200243db862b00ca09f42ac8521039e1b0c24d8a910472217c4e587dd13a20a7c3ef88bb139a2e043fb8ae70a8e1e9c33a8a790bca225c48a8167031204f2057c1670f3902961ee83df07822124552835518de13840a38141015e114456b80a486f70dcc13e80651256196c2c78bf702790dce0c583f886d32a0c3cf436780f21dd2198c009167a0fbc1ed82fb00ca09f42ac849b1522073c36189cb0c560b9417b87b682c3211c0b08d0485ef08e44e887df1176048c52842e593e62fb214fc8a111562692145cb0d07560a2c45a885685172c344d289a31176215a13bc7e50ed9091e5a084e9084a1a92121c6b716b9002600487b6836f062432a4157967e07dc0fc84a300eb113c5f6400980122d045778071968227b430940098012062459e827d0fba019403a80710ffa34644b882c7000a1d640708b3e80e31f743158075167a1da44dc8009031201c41bb8759064e001442a835280eb01d454880090312059c13e87dd00ca15640e786c3027a11241a9413d8ba2172c3c8879d0aa22d72076c4b51ee216b2038cb3d074e01c41bb4075967e1f7413e8065093600240c480750eb200144b8851a80eb2cf403a827d00ca126c3fe80e189a607540ec80b7174610341de408999ea274203ac7dd0c5609f4032849b167a1da44dc800903120ddc19380710eb2001442a835280e30c9c13e8065011201c403a8bf70cb6049c42f8cfe816f025c09e83ff024d025623a82430d721822004c009168227b409c4009967e03b414f809501da09dc59e862b0fba06dc0eb81d30ed203840ab8185048e0c9c2e58745131a2ecc41a8789016e0022123c185167a1da40e981d704ee18ac3ee874b0c461bb4145824682af2cf40768095036e03843b481d303ae18ac13e87dd00ca2a644b682e5064e172c3a2898d17660cc441a8361088e14e40ab42e588ea09f403281490316196c5f9812f000a04fc3ac4247967a2ecc3c48246836f09f403281cf0ab2126c3618a91195d0256076829f01da09dc31587dd012a06dc0c282e5064e1d2c31186ed05150b960db8185167a0254070876903a6075c07682770c561f745d983790f1220d405b82470b961d14004413b937218ac13e80650952195c32d813b017a04ba14fc7dd137218ac42f829f0ba21e0c4ba429f92de195c104897485170a2c32686551362062c32d820917e60ebc00285930eb2105c03a8696851703f454a425383a6075c27a86a680131e740048a18848f02dc3ee82e50ca906de04a84750c5609f43ee8065048e0c9c0db8148848f2cf404a80e109a2134c3b481d303ae11d4076862b04fa1f740328bb306f21e2441a80b70292172c3a2815706d210420dbc18b0cb62fcc002875900e201d42fc8047025d055e5b187690f1202dc13b8009143227cc583885f0eae1132004c09705ca0eb43278ba300121fba0a4c74b0caa188c35c8b90816f025c05b40e1967a1da4315827d0fba01941bb837b126e0c9c14f86550eb2196c09f80710bf204bc023409581c205240c2827d00ca126c5488559039e1b0c23a80ed0c56) (q (ReplayFast.packedGroup 6 0x279c42f82af167e1c7c57b89b9167a01941c38189056e05020c4c17f03120b744f9845b06d631841d688d9163e074c36087c8875b1c7c3bf827507590b764dc885f02fe274c38f87dd12f218941cf8132831326e442f817f031227cc42382dd152204ea16ec62b1a0a243c4f380650ff6009c231819b05b9062642f871f1372340416680b303110eb6361837e873f2c1c41c439d831e2cb2166c18f0d9d0ade3158d05121e279c15b8b4110be058c59f82a315c61e7416686b10c6a2d741a08196865307d454c875083131f74680856106a61adc2e88958828318ac682890f13ce058c582885f04721f7459f89b900ca2324459848b05462f64571879d112e1ac42e9818912b209d4299832914b205021c3c62b1a0a243c4f38163160a274c42f884704721f7459f89b906220e1c1ce8a91157e235446c888310f2124c4918c5106a50e7615b8b41167e1f7431589b90472211c42f89d302c62c14682890f13ce0c441c38b3d1a1e117c22789f3056e2d0442389b90c561f74032827506820dfc1b981970d86085c1948945115e0e240ef8b5d0ba21ea21c3c4750fea0b9435d88d51106221443c8a1f0f220af42e88656832f2c1458589b90c56048a0bac175032e1a0a034c7cd00d10dae03281db004d0d561a08bd0842305540ac880082cf09d4495415d90b20572093c127167d02ee15787dd0e3e275c46188bb082618ac4da80a50bae01943ea898b0f1610dc318836b08be02ec31589b5014a175c032838716a2028c16388e7052608dc1aa858281770b040b38c3b017602f4108437b8be21e521b3c04319650d9602383330e3e27cc217836709de0d840ac853f0fa607ac0518af9072e19fc1b284c886eb0ccc38f806517da189416c8361104a132c57c8971186a0b1c3ce80051076163c28386c304da073c070c0e10eb10d56157871f0fba18ac3ea8b0d160a2c2c1aa88ab11762734136836b06ea172c0d7437586661c7c3ee80650c4a03e43c882c902ce216c23082d9104a141c2af86c3118a073c53d87190d290d5638f835506ce0dd42e581ae86eb0abc38f87dd0c561f543188b0516162f9438f845f0c4a122c163883b11aa071c2af436b93e604ea1b3c7dd13e61bd44d582c686ab1c7c3ee8978866313b419986d90086130c4f98330866f1f7437a813b10aa2104373869e86631ae43ee874b100a172c3c887cd0506286217fc4ed167a0ccc31582af0fba01943ea830104ce07d40148b0d1302262c54884c90986011c68781c513e6091417f86b90d6e23a459a825303ae0f4c401844f058e0b0c0028083058905263ee818910b6062c27683330c5601943ea81f5161a130c0a4842f086225941938b1912da2a9a180c4ed167a0ccc31582af0fba1f540fa8b0d0992130c2178431163227cc2768b3d06661f740328301166a25b4277809f05860d941cb813a860327cc35c88050f222a0c50e42ff86661d2c17883270fea0b0c22742f1900a32b216ec2671532091215bc72d161a29ca158c5ff0eb90abe38f8008854722cc18881d2853f18b404d82be853708241a9428f85c6199a144cc69152d083643d897f11a907663158b0d0e8107565e982b71cdd074e4dc8167127a2f1a0dbc833198d06c64d58800831b138c2058bfe822b39dc08a41478b1e0eda0a0c20d0ac904fe59a87cd13d104f60c581b6827718940f5412f831a062433741278916239208dc005140d04565358426821f1e744138a1a82172d0448588648213172c3ce410784160a6a07cc79d135607aa078cda518b503ae423895115c60a8c178404d809a2cd2073cb3f119223042458d090ce900260048b350fba1ae41cf87b481cb0b6c1ed875281c72cfc21285cc81bf2b8c2f6404d8d720e7a004c85f00121eda01ac833167e175c3ee8573055a333405d812f01ca038c57981b10c461822004c7fd0012089459f80350c5600244da80a50bae0134419866101be30fc18540df935a250415787f7086e22ac2f28a79035a18445e6404d8fba15cc09d403588ea1f7400485d7006a26d43158cff014a09f403280af134a0a7c0268983159e1d640028a06817726d431587dd0e1e19e2052c18b014902be20282dd0e9e13bc1b740a58312190a04bc93319ce290c6ba8c6b0eba370c5e08c5d011f33441e6404d84fa025c55585f9027e0d7201ac049009a1202004cb3d00120ccc5a08b0d0c5626e45ca40098fba18ac00489cb167a00d41ef8373078e0f040528065015e1ff404740af967a002401a83df0fba18ac4e58373078e0f04052806501761f74315837300ca1ff405740bb8ffa2cf43b483c103aa07641ee83d7168210341ce83c704fa29b43ac800501be215405d8b3e811f09f4536892b025e01e43ac800515ee023a05dcb41167a0f5c4468ba313ee0dd2057c27d14da24ac09780790eb20014577808f861a01cc163403590be2cfc01a87b680e71a2c64440698d721c2201ac0691f3a2d0401a8e6f1dfa02940ec81d303ae00244e58b3d0aaa24cc3158d6d001609f40328c05134a104c3358ce7015e1a9c21a8a4319a236ec6ba85ff0dde31ac52a85450dee01cc0878115023620341e68c5d1b861d744638f711da63afc0884073806a39bc05281d700ca18ac00489cb134a104c0348b41180a074c33586a70bfe35b40058dbb0dde24cc6738a431aea31ac52a85450dee) (ReplayFast.packedGroup 6 0x20ec0168b3f05b6026a06ac181150a1fd2068c9990972336204dcbc30e3e0abc4dc885f03ce271c1bd408f855e00a4044871f0cca14fa044c7dd055e2cf4014871f005a2cfc0478065080a0ccc06b826d01ca217c4738a6d01461e543c280f301120256157871f0f2a16443c2806510aa0014417883b07121d642f282b7093a29e453f87730dea2bd44f98d0711620a943d8408f8d6e318412c8560811326e442f839c806f1c7c01b408396a20b02026c1cf045606ca01bc78513b63222016c85f137200a438f82af167e00dc2c78bc30b1a00b44f9879d0be21e542c888551076079c22f8467150a02ca016c0370052217c4dc8c430e3e163c0808ed30b1a0abc3ee802d1dfa020c01b858d005219b43c889b90e3e0abc59f80e7009a16a4332853e8107020c7378dbb0bfe35b400586ef1ee219b47ce8b3d0aaa3afc15788c901121c7c332853e811304cc5418d59065a299c4f285450111020e37a88550cca1e52026cb3d0666163402684310cda1e442c7871f055e2a4445788bf06f60f4c23a82f905f60bf422782cb12e22d7435782c714e2001408f875901060de201bc71f0fba26e404789f3013618944b882c708d220bc068808f13e61f7415780291372026c01b8b3f08ea31f404a40d1875e025a04dc18b0af2162c0848656812f217c4dc871f0fba18941638469026620ec0e98a051a5603e204ac08f13e60abc01487dd0e3e00b401b8b3f05ca0b7c16c82fd0e3e2cf419987dd00ca09b41ba83610b96131408d80e10129023e1578b3d00521f7401b8b3f10be26e4047818b031e15e41b9817f0cae0fbc024851308ea0c9c12b809709de0d8c25184bb015a0e841d2883505f2227c2318a830541025e2898bed05b22f02047c2af00521c7c59f804d085e10c404d8b3d00521f74157871f005a2cfc0268037126636ec2ff8ce71486218c3778f9d04723bf42ed85551d7e2a4454688c3119235b47b889d11d0635d45828c6b13ca15140688af715ce3b4c66980d51266339c5218d7518d610c421788630dde3cfc7ce855508ea0f4c16f844f012e36942018daf0dfa370c29a87010dc20b5477a8edf196a309c0ea8ca706c6023c62d40d59cde0222068c7dd009a26ac45f8791042e332c136409b8dea21543ca80a301362f740688065055e00a459f871f10aa1e540518b3d0fba00b401b8431085e2c64473896d08260d92068c6f510aa217c4dc871f0fba019458c88e70c4a04ec1a98cff148e229442085cb0f8a19f40e982c081371f744d58c3481131bdc08886510eb9013638f862512e220041638b070de900de38f87dd166a013454186b9030a04bc01b879d0b9606ba01bca8313721c7c0c081ed042100b62a488c310be26e45868619006e0a2c11187d480531c7c59e8333105a026c0688b3f01122f0c2c6802d137200a442f87dd09f21f0c1b58a8517de1fd44e08c0281a30224032816701ad022638f8b3d0666217c4dc80890a161424582858f047213b43ee80d113e627bc3ce84c3171a172c3f18ca1122a0d4c59a8a050926055c2f240d1811226e428487c5167a0ccc42f89b90112142c6d28065167e14242c6802901a20cb46d78d6d076a249c6ac893300161bac7ce8f711886163c77e809b0aaa3afc13381f5037a29a43a88cd1032e106c07583b105623b4c17f894881a326e42be8a8303020edc10840298b1a1f740328b35077a15f4541802903020edc11485290d6a14b414283530b96279a044c71f167a0ccc4168ce71486218c6b68d750306279437580d112662cfc7b882750142026c0448da5124e36bc06a8a830afa217c4dc81411506028413a80d101122cf459f82af0fba07d43e285c902920daa0a0c39d0a3e14f409d40d59ab232e41d882b10806035468289130281035675f85db1d061bf429a8b3d06662c347ce8efd1e7e13b42aa82af00ca3b4c08887010dc232645938ef51dbe32d4613801f0992094c3e2802902920c02044c9b909da2cf4199806513a2022446185d90ed20adc17b40d18fba26e4026818501a21cac06a845906e103563dd87b9075503463ee804d167a1f143ee8b3515061ae4097804d030a217c54381f50661026e59f84ed167a019445988b90916058417189b901a2163c01383bd028a14c45ec831113e617944138bc9102a026a068c2e309160e3c06880d509de14c20b0c9b90fba2cfc2768b3d0666019446488c1091605842c7858d004e0ef43b4821901f22bec5514161918e27442a48b3f1182232459e83330be609d40cb83c102c2294422a89f304ed0f0603286c30c65059e202816686f719b43ee8b35009a15f454186b9030a04bc3c883c114360604413885506f6279a0f6c855058e1e542e881ed0bc10f0635c87dd13e61e7434785310b9621ac14886aa873b0b345f7839c877b1f7459a857d15061ae4676812f19c60edc4178a5d14290ede3ee8c5118390ebe45b8b070bc903ce3ee8b350afa2a0c35c812f10be03ca1d6ca0d142217921b8cb3513ce1ae41b8438795ee1f4a034c7dd00d10dae0c081df0ba2200216ec15b08790ade03286c3039d0a8e3ce818995ee062430541e79522122c46a409b967e079c4f3885f067626e403288c90546192c245828f0622182c5ec8463004e10bc0bf85d3033e25643168b1b0f8e1f0c04d41e7921e079a0c4c6c10a9d05063158d05121e))) (q (q (ReplayFast.packedGroup 6 0x11d4158844f014e179c23581c1057d0a6642f89b9058a18d4166408f8c56217c5a08b57098607f40fd8ccf167e18ac42f8b4116ae189438f8971091a130c0fe81fb045a09b47378149137239dc535843904060b1431a854d047205fc7b88791011d07060e0829915250b360bf828d02650b164dc885f1a0204ca158c05d12d90abe38f89d70ffa258464388d908f90aae2b78898854b1224279405980b21e62021c91b161a2f94004c62b0e5a246c48c80430ff20024150c6db0ae10a56584866919c900fe0ee809d007d0a3658381e68517293c31587c116ad06d659a82c50eb206d2142c83b11b20e22085c5b1170a042a007c431001d0a0e4dd83df0a1109de7378e830bb6136212cc9d712c1095e548848b1715094e1a28909182d06b623e8a8d035908ae73b8722844721d443d8a1e82932c140a4421988e6095a08dc48b168214c4372834902350426323885f13ae1ff438f88330b521a344e081090e21065e4198bd9030a23b467441878ffa1c7c2d489d7171614fc57c80a30cca197c1c940899da629d404441518ffe140a087cf71030d01a626a85cb0ba218ac56e8a830f96043c3ce81510e521b640c086a916c201a2087c6b90c562a0c3e58197021e0b020c1c6b90756269414189cd07b21c32086cb3d0bae26e410c888704161e42066c5550bb63a0c7698e6f17a610e4380808f90be26e40bf8f9d1d0618ac3ee8b3f0e3e088c38f885f137205fc315802f0fba0d7415685d7086e1e2c04781830582238c16586c70b862c5c0518469058e25644b9828d08fa2a1453c88d1082604343fa8c7d025a10c40664223888a00ac04f836a843b01cc39f416991c62c5a033c48b00c6103c13a81c50a4205a40338346843718ac26a89b90f96172c445895684332cf42fd85d7011e238a10ac42b0bf5056630f815905b9083e769873d03da3b7a101ced30e0a1c0476f85551d7a04520f7c3fd02e507b653a8401152d02a667e869119f5011659a8769008a16d457f849f015208820afc42d02bd079e2348be3058d075602c8558835f3a0c61381ae813302641d38aa283a70e5c101413197ee19ec09841cf8d22194a0dec42b0a6d06ce73c8e8b103906c62ed8c3280932cf459a8049180d06be2ed8cb4831f067415b418b96822bbc03841899e7e3b4c2aa8c9c80eb01d459f410b8fb61ae46248805021506162988bd913e606020c1c8190f160b02088cf711f3a04420bacb3f03fa08720b3cc7f0ae905860f4836680f30e1c03c830c82af2cf475f8555083905264db87de828b028c0a2414793ca083c1e841458666127c5514127964e3e7438540b9967e0b4c093408789de10c405c808713b105064238abe823f08d43a8411b90662b3447689b310660d34297885f159a0aaa085c79d064904263c5866d0b1e20643c882c10f3a1efa080c9b30b3503e6023875081e7119c0ba8b7481d71c7c2f78785077d039e5b18979100a337a070c7a30fbe151a041cae30105034610d821f06fd0316336880081770b1c14a87ac815f2d3c30540a58c76268204fca851239026e0158800812f20cc41089b311f6207c4218994812b0b8c58d40938026038c2c2891d10d62a144dc871f0fba26ac4b8813280fb23ec64b4035966a355c49a8440805f004c3ee80e30b0a24744dc886b150a0b3401581b0805b01f401740138c56004a014cb4115da2e62009c0130e3e089401440138052004c016858f006a270c052866d0f22023c21b82c7107603442b14035802600b4336858f0052270c05286ad0f22023a016c85f00522bcc59a8013086e00d42028b3f13860294032826d01ae239c057802c806b18940098029086e270c05282c70f22023c5798b3510be186c38f8b3f00ca09b401a8a0315a6230c3e286f50176025a009c0290bae0abc3ee80eb005202542c780130f162f22009c029167e02540498af3166a163c03286390026026c070842f018a039c0fc809f066a30fc15340e18fba175c68587d7187e0d4c3b7844b0002038416081ef0d8d026e0148b3f012a270c05280930c72026c5798b350fba20cc1a284ed0bae309430e8a9b0f661e4407089f313821c843d68cad1102140453f8871159e001441d838912e6047c33b8759151e02645d540eb96821cb4075858f161a1f5408582150c1103ae0148b410c3601940b380d681cf13bc3a6876e81c30dbc68587d712de340442f859881370a1c61f8146812b024c032816701ad024e01480930b1e2f0c61f8a0281271c7c04980291386217c0328c7b082626a4483890304ea279c01a8c3f1405024e01489c3014a0ab45b982390bae1f742f48505011e238c50182a7175a104c66a408f93e21efa044cedf0e0e1cf436e402980522d044f68138809b20bc510402d94da028c04a40298c56026c02680890b1a00a43368791011e11a4163883b023e20bc0028b3d005a163c5e18b3f066626e442f85e311e6079c2f28b35150a2f6430782eb079227cc27782cb03122d741cc8a7101261d6204dc029011219b42c6808f058e20ec234802d167e0b6c04d404d81c202242c680290cda1e440478469058e20ec08f882f000a2cf40168bc30666019402640d581aa1bd2026caf908d22cfc59e89b910be04cc47985e303ce2a1459a8bd90c1e0bac1e18499042e13bc1bb863f0099038601480890cda16340478469058e) (ReplayFast.packedGroup 6 0x2431580450f960582038c07114562fa45428466805b0024009804502c218ac3e5400980122bcc0224009967a011438f8b41005e002401584e90d721f6c199817b0ac200b40fe884d0a8221ac5ae8591144e28bc4684009808a00245798b3c809323345fe88d0801301140f48013001227bc04487e280132d04199871f14d2012402281e900ea18ac00980090d721f6c59f85610c1219242e5845f1522122c5f286f50542215416088410df619d42cf88d10ebe27344ea8a590356341c5408342811f1c545d740898c561e745f282a080eb1ae43ed885f1052008a024c62b008a2d040f4871f0026002459f885f0542008c5f682d905be2f02011c6250c562a0c2be89b90f3e079414882c10b9617f460a85e08013008c4f68b0d008a07a44bd885f0011008e0118b4101c601d40228b4103d21c7c04986b90fb6158430485cb01122d0438f80450fb61ae430485cb0ac21e040f48023012618ac59f886b05a62e741508c7d05821e7442083370092117a044cd0116c604fc411827f050221542bb880f0686264c0d588d080eb01145a081e90e3e008c049862b0d721f6c59f83cb08ea217c63e82a108be1d2c2b085cb0f020b043ce8841066e01263f6867511a220244ea87ee80472d04049862b008a086c541857d0046217c4dc87290db20a44418867d058d011e5428466808b011c5868045166a062c024885f005e07d403a89d708fa258407c88d902b21cfa03ac0490c56047c5668cf70ce501263968b3f10be19b4577825708ce0124315885f00ea2c340c5802f15de0abc586818b03fa07ec22b40758cda2b3466085c919ed012654282591981011e0228b3510be2d044eb804714d207d4199842b01f20a2a023cb35167e012423a8b41008e0ccc2158b3d017e185a023c045166a2cfc02483cb0c8e1ff438f885f13ae2d04017847518fa232c41d8047119e18ac044808f166a01245a081fb03fa01d2047c4c315f2321c0d481a104da172412287f3137a19542c383270ef6158456886c30c461a0c03a40898ffa1c7c59f83cb10be275c5a0802f08ea31f4465883b119e18ac04481fb03fa01d2044c4c315f2321c0d481a10b92194a024cb41008a0124534833304a62cf2024c0450e3e19b45a0802f166a217c02485c903f607f44eb80890f5e115c23e846912f102262e481fb03fa092c42f862b1372275c05e826d02922cfc4d287470a9a2cf451184570211012638f80450cda052459f8b41005e217c3158cf70fba26e408680890f8a2c2c3e880a7069225c457c82c704ae20bc2338a85195a2274024879c811318ac3ee804519ee04345a0833313721ff438f8149005e217c67f8089008a2cfc31587dd19ee04345a089b904da1c7c336802f10be0a3c05389a506922be414a4089830e275c3238b070e220312024c5cb1415011659a80890092023c02280bd0ea207cc0f88074808b0224586818b167e2cd40448049011e0f2c23a8c7d01421cb4586865910be18ac01781f516ae074c26781050122028413680d7045e10fc0228b3c812319041308c9f049a0e844df845e811f1cb45868659167e217c315808f16462ccc1128b53167a1e34048841313a1024613680a1017a04ac3a882a5025a18541cc8393026e24841d284b3016a1182047c0a10e5a2c3432c89ed0fba26e467f817f021a06f41cc83a9050a1cfc2e881de80930224586872d166a2cfc0c58c6715de2cf418a808f08ea0124044808f0fba2cd459f83cb092a11d4586872d18ce2cf45778315031600bc4f6885f0c5605244dc8bed05fa0be417d80a90af23104329898d057a1da40644049849617242538048811f02246338b3d0aaa3afc59f8b0d031635645338ce7061227942a288630dd62cd41388f3f1da639bc37b808f017a092c2e482190e8e07ec0fe801f028e3bf422b850d035e39dc29a8edf0e463dc43808ef512721b8459384ff158e3d0c38d8f591ece16dc28b83e3096a16b47b18f5301223d3a047c089161a062c017885f0c5626e4047817f01531f744f6872d0c4a25c4146836a811f27b411a8acd0c0e3454418821c81132cd442f8b41011229a4591833308560a2a044c71f0bfe35645338ce7061227942a28dbb1682218c3758b3f166a217c79f808f0f6e06241e580e308be2fb4741847f09120b6416f8361178233440548af909ba1f4c6d286251b5e12346e1875d08061bf40e0804713161fa423b880d03de329c61384390111070659a83cb1d06123437e8d5919ce0c246d78dc3091211fc1368245049a20340f78ca7184e10e404441899682217c4dc81c081532d04261834908560a2a053c1fb03fa029a047c9b9166a2cfc11683cb1d062d04047823711c235645338ce7061227942a288630dd617fc6dd8da51b5e370c3ae84030dfa1c7c4b886250b92334423a8c7d09d218ac42f8b57005e3e740f38579015219e40f78b3d1d7e329c0728535035e3dc477e818881132cd41e58e831e9e3e746738271126635647b8836f08be3bf423f8d6d011220341f08385036508de59a81fb03fa333a116cb4110be26e40e0410d967a04341ae41c18e3e00bc312897102fe04cc566828c814f05fc4b8813308ae0a32047cb3f166a18ac42f8b4116ae1c7c6ac8a6719ce0c244f28545005e218c375826d09861894116823703f607f400f8147080625c4286808f0532)) (q (ReplayFast.packedGroup 6 0x2c144ce802505c6122c4498b3d076602e40cb402580121cdc0178af70e3e001c423802508fa135c15488db010a002c01389f30a9e1afc03885ef134e05aa013c00700121cdc01788470fda14c41748a28804b211c57b84650e6e1c7c59a87db0d722a0c0f4882900d6336404185f5189e0c344ac400b801211f442382a900861fb4212818d0ada24741e4846f08e6211c57b871f08fa135c1c08a45004a04943bb82f504fa028c4e740078012058c0058009008a2c345a08b3f000e122c03188ef008203443fd8087085e13bc5658355167a23ec39d832713b1001e0048af70e3e002c13a807b008a2cfc5868b41161605244e98b7310be211c23e8b3d0fda237c46c834100ea001c277805d004e0dfc0ed86c318c21dfa003c00913a601ec59f885f108e1fb45b98b3d161a001c6308ce31512084c10f8348800f2cfc00489d300f6217c42387ed11962c1c0a48b0b08fa01d424988d911b6237c57b871f08ca2f54038877f0d861b0451a8a251512020c50f81db10ee0d643d5860102de001c20a4087967e2c3408d819080eb124c46d88df00122bdc38f87a50fee140c2a3816f0d6e01d2036c9b90265002e6b6806d065a2c345a0804517aa2c2c7ce807b00162cfc0208087085e2f02043c045167e35b45ea8b0b161a2d047ce806d065a01ec00580410cce0b845e0400b80122bdc38f8d5914ce27942a2800b0dd6011459f8f711266052477e8e830bb6274c5b9885f108e11f446582a9167a3afc3f6804319ce32e462e802d08061bf429a80870292124c0048af70e3e00ac5138a4504461ddc0128557128e1a4a043c085010e39bc13b80911cee1c8c76383908123007c2e44087910621e422f89f3143d021652d8a25004901ee5868b41012501b60228b0d16820024036832880eb124c2b0406d801211945ea8045167e2c345a0802f0f962f2457b81e901060b0416585f5061a01c4020848b00c613bc23381a300d901c64e9885f0b2901b60e5849b0d8609f44ef403180c60b9c0184045808a002442f80a5166a1f6c35c88290f3a02ba035c8df025e234a034cb350af61f62022c00917aa2cd43ed86b9105207a409a404395ee1c7c3fe85f70cda08cc2ad8d06807f07dc0ae403b835619ba016cdbb0bfe1ba2011c4e704f500362bc81ce801300240068b3f084a27cc09c400d804600244f9800d161a053c021897a8047008c0068b0d0315008e59a8023001a002425f85c8804700b4011802d0c5601ec006872d0ffa254c3368009167e27cc0488cf7137233043c88bd916ba21ac35883670ae625d2016c00d00122cfc659891b0fba2c3401784bf085e10c425e84ad166a18ac39689f304da2c6464585d512e200b423a803f05620afc5538495013a0c9c03585a10c122f943118045136226f44be88c500ea23ac23e402d812201c2011cb3f0c561f7427681f5001200bc21889f31372180c67b87c3021a1e446568b5d0d6e0b1c0028023166a2cfc24582350132118c3ac863514e20b0c2c0806c8047275c42f808908f900360118009167e2d0400686b90fb61c7c2178069001227cc59f8b41001a00bc011802d007501a62898361010d00ee31586b90fb62a0c5798ad709aa01a43318ced1372217c3018b3d04f2172c3e680e50472060a016c00d00122cfc5a08023085e10c458c82b100760d84553832709a9008e5a0800d00122cfc5798b3d005e07a410d871f085e10c404282c910be008a006cb3f166a00245a0842f0862003401680c300770ac45e0402d80122d04016800d13e600bc59a862b007501ee00489f3005e2cd4315803b8f8633dc3c888010622202c4398cc4801b01ec0168b3500122d0401789f3014e2cd403d8009167e2d042178431018600ec0068bc0814f275c42f896108fa0224591866c81131e44121846880f700b45a08009167e1f0c31587dd0e3e00bc21784311632180c67b89f312f20dac0488bd910d601ec4eb8bfb08f901ee136840f00c618d40fe8ad1013a0c9c098402d967e2cd4315871f00122d04217843113e609b458c802d0562330c1b08aa7064e1f741a987dd137212a462088910302215203ac3530f0e1e0450381c7035a1bd2022cb3500f633fc2c0848f01d2324a016cd5914ce218c673830913ca1bac5a08b3500122cfc2178da5124e09c479f8f9d1e9e39bc37b802d1782172450b8041003e0f4477e850d021d00b64dc8009167e18943ee871f13e625e404880a700122cfc5a0862b085e10c4312871f0fba25e43018b1904da011457c84ed1b7601d40ee8b09011200b203acd5914ce218c673830913ca1bac5a08b351b4a249c73786f70bfe36bc6e1875d083e18ac7b8871f0fba25e44dc8149126600bc5fd885f02fe11f41d6810d13aa033415d8ca6808b1c7c3ee8009167e2cd4217843112f226e43128b190c5600bc03887b7008a1f740048b3f085e10c458c826d0e3e0e3c0ee8b0900c6028c04e877d09de18d43a28074808b2fec42f813302fe11f44ba8a85058e104c02240a796ba2974478885f02fd02464dc89f308b6035442f817f058d0226051817880eb25dc2544071937210bc2188b19166a217c099817f12ea33fc54282c7008b160424780051a4606d2016c9b9085e10c458c826d13e6181c0ee8063013a0c4c31a897717b2073c05d4009967e00b42428009161a01140158071005e) (ReplayFast.packedGroup 6 0x2584393808f1506014c0a684a713da026c41a8cb081372bbc35c8b3d06662a841d4828510aa321c2b386a11796029419380e90159014e0088a83000e379c59f808f019a3694060854518da07ec0fe874d1dfa21ac00589d712c22cf42aa8ebf1b7617fc0498e6f0a32014c4f98321084a060408882c910aa3b4c2fb8af7017a119465280df058d014e13680110bb6001c0668b3f011e36ec2ff80931bce39bc28c8e830dfa3afc29a8da501821514636827703f607f43a68efd10d63cfc138800b13ae1c9c7b8809b167a0ccc2aa824f09a6320c35282470162014a04dc09b167e13942448272813703ac79f801115061ae41388ebf000e379c59f808f019a3694060854518da09dc00589610bb636ec2ff80931cde146474186fd0a6a2cf42aa8f7105e611fc23380f7013617ac3cb88070936073403286c308fa2db446d80d08137026c4b080bd1a3a129204dced3013602a2075c0eb000e09242a540eb967a01ec54186b910d625843938333007a2d8a074c99b18120a0a06fc6370105026e7a7809a81a3121c40240539e9e2a84054838b1da500f641a882f10aa2ddc0684011800e00441368ade80232cfc0fd81fd089e004401e81748023002c0038b3f13ae07f40fd844f0e4e023c579885f167a2584199801115061ae439389ed15de12fc4fd8be913f22714511887909e10046008827d04de097c3cb80ef01d227cc352845f08c2288c03d84d308fe0c0c06f805281d32a0c4004011800e2cfc0fe81fb15e62cf4199800b13ae217c4b0844f15061ae439380eb13e6001c59f8af3167a0ccc00589d710be258454186b90e4e03a40088c830fe6039a075cb3f08c2288c073830316c61fcc43c8c8301d630ba077c72715f212ac511830e81d7212414b40e983fa07ec227836109de0a7414b8a2310920c1443c8c2e817b17dc57b80bc80a70d6c574805281c32cf4199827d1692071407d80ff0401037e19380d1967a045c1f48378819b299c1d18d56817702ec1af40bd8d7e0c343938b92814b036431b8b490d82277a051cc5b03c205ca047c1f516f1013626d884a80632fac13880a48017002c00383a315e62cd2012cc271cee080c74586e118d21c4c10780a28017001c13680bd08ba229c0fe800b097e1acc0058007017a229c1368727047e1fcc1d18b350d72159c40287810f0e27b459a86b9092e2a0c42f8591004a15ec097808f0cdd00963c8804d10a9002e59f8007017a2cf4136845d114e07f411f800b0c6a018c245824f04da02f4497836d081e03bc0188ad909de0ad4235807b063a03d4623400b99ce001c1d18d57061202f445381211d7e290c4f2862f07a206bc1c1850d0a6a2cf42aa8703066609c459a86b904da143c2ff845d03fa36ec393823f0fe636946f38a83004a3dc40058f4f01ce3cfc5c38c5b019900ee0d0803a80172cd454186b90056039c4028a1d001604bc5138a2f009100966ab8ce70049033659e85551d7e15fc73c8a311d8e30e41f9871301120f8c04385b71ece2fac59380dd1dfa1b4c1ef87cf05ae1b2a064c10301fa349c2d340a58e260292062c835040902ee4ee816481731c0465a86e1117a1c4c593887c815f18ac06f40a98e0222f43708126814b02247b380a507c5028e0448b2701460f8a053caeb010d02962db808681472224043409d9d06176c37e4099880e1c6a04bc4071eb10256563871a8127218c377409190c61baa044cf9d0e71021e7ce86d6810b0bc459c406780ce2cda03fc28f167d01ee19984cc80f3052c15c4075819e1be2035c6270541015e173805680bf278c59f40438086177a022c7310b8d010e1af85ba807f2bdc03c4007800e2cfa017c5350e05009e737822a804b35b465c400b91be0222003c04500be0024003800b008a01ac4198025142e109400984ef068227cc4e080270596274c017848b0086217c5ec8096805f211c26b8a9117b20f4c4868096804f21ac17189d308fa237c1a88100804b00240178025108e288c42f89d30cce232a012c07500d6002c00380451066285c004886b05c61f5c0178287108e00fc013874d069e0b2c03f8327004a2bcc0224025804a011c583820d0fda1b344a1853a804b274c47681b7004a1814685407580d60dbc003406b808a00241438b350d721f6c4148bc91506042a02fc009168223fc3968b0d0fe1011600580070f1a2cf2013ca1704ea0d0419d84ef012a217c4e9884711961fb401340418ba20d4a013ca2318fa1f5c3b3874c804b218425284690555002e0058007004e122c1718009004a01040318af701d6010c4d9885f032d010e02f852f08620b42013c009004a002c013804196822bc42e0402780160094004802f1066009c47d89b310862bdc22183f100e218f4630879d0461009e419884700561094507804113a6232a005c00700122cf400582e311261cda005c009004a062c4e9802f108e1c7c02184d710be2a3c23e88df11b6164401387f7008a0384005863d0c760a8a005c025031600bc23e88db0012211c26b8a8f0e3e009c3fb859111be001c57b814901c2002c0a8816f0d261adc630830d0462251c4f989ad160e21d450a404595ee00ac5228a010eee17bc4004043801200940c5802f166a217c4e986b90fb61c7c23e85910ac1010651383ea804f2bdc1c38b02804b001c004899f13221cdc58589891332)))) (q (q (ReplayFast.packedGroup 6 0x2360038b39011a2cdc0ec8008811b2cdc62640258e4a25c2003c025000e058c59c8009166d016e009805b11be274c23e405b8026026c3ee85d1137218ac2328c3119122f2414d400796722cdc012800700b62cfc0468013015102be79f80b881531c7c3ee89790c4a01c204dc2c7094a2534142408d8fba2cdc507802b0e3e28042c282111a3202344bf813281272cdc66885b91ada02ec6d28dae80b72ce40128009166d009659c805b1372217c0128b350fd615f4541879f166e09b459f88a7059e034c0678b1313a212c453188a9114608a4283402580b6009464a80d901a6033c58984ed14c62cfa012c00700b6217c4dc8efd1e7e379c7418b391ee236940128b39167e1bcc03f842502f500967a78271004a301406c8ba0804b176c73785ff19a216e46dd80930a321bf4060854518da2f4c21c8ed3004a026c65f807b0e6a36ba03fc7f3167a17ec2eb852512060c2c629832280cf2c64136823a80b70d2c59b402d9da615542a14007800e2ce401682ad0fba270c2eb805b0c56310447d846512822f244ae81de80b7002459b402d805a001c59c805b166a2ec440980d9071e2cda02dc02d000e2ce402d806704d223ec64a8cdb01b2034c53e8813167e13bc43580bf0a61019e5f0802c80b72cfc59c8007005a175c59b805b04ce27ac3f985250a4e1ac4153840f092100b659c802d0016001a016c007138600b447d8067005a2ce403f8b3e80cf0eac06c862b114e2cda016c007167202a44098d59166a019c77e8b3f138602bc7b88e6f1b7633442dc85ff01260d7c4f286810dee2cdc6b689330012106c62e8de7005a32fc79f841f1cee29ac24182030dc200c4593820f0b7a03c42bf40af87ca0eaa054c0d90c56229c59b406796722cdc0048c4c800f02bc0038b3700ce217c0544067800e02bc4dc8b3f167a0ccc2768bdb0a12019a054c9b91426301406c894e800f2ce40038725167e034459b848b1372018c453826d0de6126c06c80d3019e1fcc277885f008e119c418819b166a1ae407340079d7e36ec66885b9167217fc0498e6f01a2379c28c8b371ada02ec4f2868118da107c29a8b3f091602bc4dc8efd167a035443582e105ce3dc40038b39167e02bc06880d51ee221ac75f8dbb19a216e42ff80931cde379c28c8b371ada02ec4f2868118da107c29a89b91dfa2cf43108b0f180a3b4c79f855503c63d3c13880a9022a32fc6d28dae800f339c453826d0de6344c06c8a7d019e00840038431180a10ac5988a631e9e119c7698f3f09a613442728271033603dc2aa880d0152355c34c811481ab2cfc59b848b01a214c4219842f1a21034659c80af166e058c00440cd83360082065c6e11d8e00c40618b26818f134426f84c8815f2cfc59b848b018e0b8c59c80af167e031c59b848b05c62ce4065864b101e2f644f9842f0aba05644dc881b100102be13a88ef189a00245ec802108c614c4217862d053e0b2459280af033e23e2065c0d90c3e253a064c579106220244fa40c7967e2ce459b8c4d00fe0022062c49f18c901fe1718b37091601fc3258185085e031457b85f701b6173c4ef86c3071903162048c4d00c618b44dc862b007e09b2039c5cb0a2100fe38f8129007e0036039800d058d022e369808a8187155461c40b18aaa1c0a04cc2711e9e2fac7b3870314ca1b8404c80b0817322f406e80b8817b297c61140b192523d0c05840b987e600c2058cf4f04e224fa02ccb19111d006e00d8058814f017456d404590d6213201acd5719a200d4022408f87f6023a052c21706fd026e59e8ebf0aaa02e204bc0c10121023e1eb83d480a73d0c04b805301120f8c13880a680633d3c018408383663b1a03dc8331506147203cc32f01c9015e0d4865480ab3a0c0d8405384e20252022c5ab0c1900f638e83c4801727b4005401183ae09b40ea400b8e4a2bbc399400784da33ca000c00700020e8c59a400195e6001c000826d15bd000642f800b000e2cfc0478001167a1c9c008848b03fa07ec31a81850d6612ac0ba80c700ae01842518b2501c200f40aa8797150601b201ec797190e0b1c57b82ef028a14fa000caf30136001c029885f0016275c4b08a83011e1c9c0008aef029a12fc51185b3180627140228079145a28f45f4400180a62cfc0008011000e2cfc04781fd03f61c9c029885f0016275c4b08585150627cc21784a309de03540618055007a09f43cb8791058e287c17780c4807b2cf41998a8319060322000c53109121ae40038727167a0ccc59f805310be002c4eb89611506023c298807b08fe000413e825f01de1a94269803d16c500060298007144609c479f80111d7e379c04780cd1b4a03042a28c6d04ee1c9c59e885f0016275c2c28f4f0bb636ec2ff80931cde146474186fd0a6a15547b880a5000e2cf403d8053144609c479f80111d7e379c04780cd1b4a03042a28c6d04ee02c4003808f0f0a002c2f58011167a014c42f85851e9e176c0668dbb0bfe024c6f38e6f0a323a0c37e8ebf0a6a15547b882491022320c06580d900023bf40548ed3108e2bdc60f8ca5010502c6058824f0a9502c60058b3f0e4e014c298847f0d722cf4199885f13ae2584541803d16c502966018783017a3b4c05482511dfa032c11f405380a6026e003826d15bd011657785eb008a1e1465282c080a721ac005800713ae) (q (ReplayFast.packedGroup 6 0x35b402d400b967e002c0038b390e4e01f2005c007167201cc0058ab515662ab425f84c1095e07ec39385fb006a01ec58b83a9003a17ec012401d8d8a00743f98b37037600f458c40359da600642ed8e831bce39bc66885b9000e01cc6d280970a321bf459c81f5018215146368bd30872002c55a85fb0aaa1c9c7b88ab3155a12fc75f827700d200d400e87eb003e009c7638edb005a012c556807f166d012e77e8f3f013100f605a80bf0a6100d659c807300162ad42fd8007098212bc012400b967e2ce4005800716721c9c01e807c800b00d400280a2807b006442f89b9167a379c59c800700e607d466885b91b4a03042a28c6d1d7e09dc0348ed30bb63a0c73780970a321bf45e984390aaa1c0457784bf098212bc2ff8dbb0e4e2cdc6b68933017604840138ec7005a10847b880251e9e01fc77e831b1772339c63b803d00961b2c2bf8c5b08360f346ac8cfb0afa1fac27e897112e901fe13680d713da245c00e4025966e09b442f8cf1123a0bb4542802500d901f659a87eb0afa217c4dc8a830d72157c40284c680e7004459c406190be01b2028c5d70f4201f200cc019167d013e59e806901623afc763802d08423b4c5dc8f3f00a500fe59a857d16721f744dc803f00e6279a00cc07f011a001c0fd81fd0c6a07d459b859d02ea2cdc030848b071a06fc56d80d300320df4028804e811b01fc00381fb03fa18d459b848b011a13bc030846304da2b6c0cf8020811b001c0fe81fb0c6a199c59b4081968227b4594407f80222ce2034ced30aaa22f202dc9330101012e7698156808f2cf475f80ca800f001c59c403f9506209c2d140398b96195201bc0d916e100ae13682ce800f001c5a089ed027100465a08770800f2ce400380110fba1c7c4bc400d88ca26e43ee85d118622f2457185c51515001e59c80111372001c5ea8b0b160a00dc091802b166e004c0258b3900221f740038b3f166e00ac01b804717aa26e4245800d1672001c008802b08ca2f544dc87dd0ba232241048c3117920d4a006c05b13e62cdc0088007167e122c59c87dd13722f545858b05024600344358bd9143e21b42e580390d622d72006c011000e003459f8b37167200dc3ee802b008e26e45ea8b0b160a048c06482c7007e01a44a88955044d01a641e8b37167e122c10b831704ea0dfa02dcacd0a6221ac06482c7105e06040e488170f3a2cd4165807e809701c442f89d3108e322410582090d121a1c5728414808f2bdc4dc8bd516162c140918b37002601a43ee8afb17aa26e402589f30f3a217c5668573008d012e57b8b37167e122c02d804b166e2bec57b8b3f13720b1c417803f163e20f443586c10d3615cc4ba406980e2217c4e988471912082c3c286890d0e1a4c20a40478522011a02dc71f0f0a17bc03183be80972bec4dc8bd516162c1409187dd019200e43588b5c806f2ce4015852b000e00445868b3f084a05ea015c0111672002459b402382a6056c5fc400d800e0044586802b1a1600ac59c8011167e00dc295833b0672008c0348b37086210bc316805b1372004c42389d309ae2a440c2804b001a2b8202dcb3900222cfc01b802b0a560cec19c8023166e21ac02d4069802218aa025c1591a35008e0088b39006e14ac19d8007167e0b8c315802b018e1f7459b88ef04ea122c011803f00422f640258015085e2dd2025c9b919ae26746948b9b008d00fe2458184806f2ce40088009166d00ae0158b39007e004401b8b37002602a201fc011000e2cdc04f8a0f0c4a26240994037967200440048b368057004459c8b3f000e00dc0158b36806f2ce40088009166d00ae171862b005610244dc87dd0916192c0318531030a10bc316803f133a09f40648037058d00ae57b82e30e3e1f743fe8b37091606144dc83bb190d00460038b39002200ac5598ab70d6e2d741358255178a1a82015cb390022001c59f8aad15662adc0158b36808f23d441882c680571bcc3f988a701a6033c277809b0039004659c89b9008e2cd43f5801115061ae45ed881315ba19c459e8d3113e61f9a008cde71cde33442dc80471aae0d7c4f280910a322ce42a28c6d083e2cd42be87eb167e3cfc54186b9166e35b4337841b1ee2012c4dc8011114e09b477e80d9102619c456e8ebf00d2217c29a8291058e2ef46718c5d004232fc13b802701623b1c37080c3164e200401580308097001c59c8b3d0bf6265c4094047967e2ce40238c9501a6033c2778d31009501fe24580f280972cf41a685fa808f2cdc0258b39167e1bcc03f88a701a6033c277885f189a3bf406c826d0fe636946f38cd1008e3afc73785b9012e1464060854518da107c29a8f711e7e35b405d8daf197e045405886e100622c9c0618ec7004e03340ff404b9672023459f404793722ce42eb881306ba20cc1ab852700961adc3588047020e05a2065c0b10195023621281e302f60852008c34b166d001e59c8007011a26e442f84b70022002459b40b993da1c9457785ae8023001c0468b3f0de61fcc008885f166e09b44538a3919b6034c55d8ab1157213bc00ec85f137205fc05e8d19186a2c1c0364011811a217c00389b9167202e40468007167e217c59b801d002209b451c82cf120a27441038b3c81732cd42be8515166e125c1368241059e1c944e889cd13aa23142b3409b90be027c3928d1900d9) (ReplayFast.packedGroup 6 0x2cd44998b3f000e11d47698f3f04e200742aa847700c2002c00d8efd10be0f2c7418c7d184e00d43708713006e0b641b0846708fe00b44068ce70c1a15fc6b6804b18b20154034803100e900de0038b35166e2ce4004801b17d900b659f847f000e2f5c45389bf022e046408e811307ce0e6c2118849065630ba00ec019167e001c59a8475166e2ce40048b3d0bae09b4005801b19b631f401682d9089e0d8437987f30a4e007431186c30d0500b60038b3517da006e59f8431085e001c0058d128033001c59a8b3706222ce459b8009167e001c03b82df05b20d8400c843100cd006659c8b3f166e002400c8333000e01dc16f82d906c22cd45eb82db1dfa21ac23b82711e7e379c66885b91b4a03046ac835f124e31b42b5809d1d0617fc4998475069231f4267872513da25c426888a700361bcc7a786f50fe616ac05c807d19ce010c1328c27006a1b84389846708fe122402689bf022e3afc1ff81af199201a46dd8d6d164e00b40238031006d01f64eb8119023a31cc35d4077966e2cd459f800700ee07f403e800b09dd01de59f8b3516722cdc0048077085e10c4033407d800e2cd45f6407797da001a00ccb39166e002459f8007167a01dc16f82d906c200ac00c85690862019a03bcb39167e001c59a8b37001201dc0fe807d001613ba03ec007166a2fb203bcb3f000e2cd423a8077085e10c4033401996722cf42eb89b505261a145be801880ef2cf403b846a80f70534397401d89d22be459c8b3d0bae26d400e85070a4e20ec3588ca3003214ec5048a110a9d01de2b486cc80eb2c9c76d8beb14ca24c401f8f63008203b41f140359da6155401a401f803e001a02bc13d119a068402b407383fa033c11d40059ada33446ab841b000a2cda01ac5db0069012e7418c59009501b620780c500ed018613680d70b120d2c66d81fb05ad017e310865d15b9016e35c87eb143a1f9c3c885770ca5014e0d386f280a32d9c027ce83010500de0458c77007e00dc1f180ed1ec63cfc498404d920a02fa025c5db051100c62ed8030807b2c9c2108713007a0f8c5f5803f010d011e1f083b91cf20cf2022c5b901762cda020cf670a2d00fe7b38986807b3dc404440379ee216fa01ac4390e0100c66348ec8805b0c7c02a4025804a2ce200bc62b006d003e00b800e802b005403a402788060272011c56b0139006e37982b304da1214033815f085205dc0c981d1003601942748207086a127c2078aa51195007e442887f0c99007659e8903063100664da8b390bae149c1ae8c410831003666d8cce8017034c1584007800e002c39389708017003401f800a801b2cfc00c800b000e2cdc00e884716721f743938023002600b40068b370032002c00f8b41003a001c0118b39002607dc0fc88470fae009c4e984d6805b08e442f89d3029201c446984930081009e59b8a9114461fd421784ef0f8e01744e44023801a008c032847880470064005801d1672001c3ee87270c56008c038401f803a0764005400d801a002c59c8b3700261f7400e8019000e1c9c012807112f1003600f8b371672002c3ee8a0f013e007457b80070e4e003459b809f02aa1adc073400d937218ac03680b31952003200fc01d001607645a0401d9672002c0048b368017001c005872712e1002e005800716721c9c00e885f0061007642f8ebf003a00d400c8de71672001c03981f519a216e46d280c10a8a31b413b8f71167e002c79f85db1d0639bc04b85190dfa2f4c21c846903f607f44dc8369005a25d400f8425085e13bc013804716322e3c4bb874d1df900c64e1817f00a1007601a80190bb63a0c6f38e6f19a216e400380731b4a025c28c86fd167207d4060854518da2f4c21c800b0a5609dc79f85ff1b7607ec0fe872702a6009401987eb166a356400f80271d8e00c4365801d0afd00c605880c307e62cfc7b886d3007a037477e803106761d3406b842500be14c4047891f08de11cc026847a803b334400e403d81862c9c05883f30116014a01ac00b0032001c03984bf167207d4393803510be00b201acaf1004a20fc3f9827d047e036406b89111a0900b64dc89d300da05fc1cf40258ba22922005cb39000e00d459a87eb0e4e25e401a8b35003201ec59e8e6f1d06379c59c800700e607d466885b91b4a03042a28c6d17a6355c1af8121004e39dc1078ebf1d8e00b459b85db012e146437e843904063cfc1f981ed00163dc40128030806b001c3938971006a3dc400580190bb63a0c6f38e6f19a216e400380731b4a025c28c86fd167207d4060854518da2f4c21c87271e7e01ec00f8e77004e080c10783f3008a00f459b40459dfa2c9c0188b3710be20cc03d85d713862cfc48e809f199a01842d280b305da346435087f30c461ac40dc82a705661d6201ecde71672001c03981f519a216e46d280c10a8a31b400c85db1d0639bc04b85190dfa2f4c21c803500f6007c1018f3f004e39dc10783f31ab23dc40058ed30bfe36ec0fd81fd072a00c422986cb003a15fa01ac035000e1c9c4b84035966e3b4c00c85db1d06379c7378cd10b72001c0398da5012e146437e8b3903ea03042a28c6d17a610e459e85550e023afc13b8f71001600940578edb1d8e009c0498cbe804b3dc459f81fb03fa1c9c1ca8425013e011477e89b900c2013c05985d1004e0d6c00f401d966e))) (q (q (ReplayFast.packedGroup 5 0x135a004cb3f001e1094218842f03ea000c4e980191672001c00b802310d60b7c227833f166e0024368801500260c9c00f847c804707d459a8b3f000e11d40078431085e109400189d3108e006459c87f513fe008c59b86d10016004c277833f18361fb4165801510ce30641938bc90d621d2a014c00313a6211c35d80570b962f92011c009166d003e0fa800313a6211c00c8b39167e001c3b2800f0fd61ae4011886b173a31f40a088cb00ca2dbc0148d308047008c59b81f50056006459c800f0d72340451184611a622ce43f5800313a6211c4f6806f00f6021453988050d76261402d40298006211c59c806f00f6059a011c00f03ea000c00c876513a6211c59c8b3f000e11d40118c7d10d62cdc465846704ce12140098b81031e0902007c1f5000600643b289d3108e2ce459f8007166a11d463e802310d6232c0328b3716de099c0098b8104820adc0c9800f0019008e5c48006803b2ce400e802900462b0a014cb390bae000c59f800710d60b6c16f82d90eaa0d843c9862901b2328c629823d0645008e59f8007166a11d400188fb017e118a00ecb41000627b439280288033000c2958b3880131fcc3ee826280072ce40088b3900321fac59f8b37000e007419980030e4e07f40fd8a4d089e0024245880f02ea12ac25188fd037e01b2004c007003a2cfc59c8b37001201e477e80190fd6000c3938a4d1d7e3b4c2aa8de719a216e46d280c1005a355c1af856b124e31b4090850d18aa00940fe81fb089e0ccc35c82711e7e06bc03480e31e9e00f425384bf15de27b43048d011446118461a8b63064e04bc01d8835015a01241838849014e2caa001cb39167e2cdc004800704da01cc45380d309de000c169880e80072ce459f8b37001209b403988a701a613bc00c801d15863afc2ff800700f23bf46f38cd10b723694060802d1aae0d7c4938c6d0aaa09c479f87eb1da6008c62a86e100622ce459f8b37001209b403988a701a613bc00c801d188a1744199800709da20b40508d3115de1c942af87890ec2038c22f822113fa2a440b8800311ba292a018cdbb10a62eec0d78069164e0254071845f1e9e2a445f5803d017200fc5c380411ada0f8c20d80ed18b63d8c2bf8051126100b659c8b370012001c136801b005a07ec006402d967e2ce459b8009000e11d400d83cb18fa217c1368cdb003a11dc199801917ae014c5618c45064e333c233868308fe12240b681c3022e2b0426889bf005a0f9c1ff8143016e2eca00ec01916722bcc59e401996722cdc0048de719a216e46d280c11ab20d7c2b5892718da006427685ff1b76214c5dd850d09d23d3c5d484e509ba) (ReplayFast.packedGroup 4 0x2f9423e80290ab62a045aa400d8aee2cfc00382df00ba1fd424e87170e85002600189d3108e32bc57e86ba800b001c22f8b3900161fac001800915f617fc66885b91b4a03042a28dbb13a6211c00e8ebf0032025c0038a91000a001c0718b36800b3d3c6578b371ada1b0c36086bf04da011460c8be5056e214c00986bb0eba379c05c8033004e2eec0d7802f003e013c2bf800504da00340cc81fb0d050016002805f19cd002e59c800315ee2cfc59a800b13e6109405e8b3700361894009807080172cfc59a800708ea000c4e98847167231f459b885f04da002c4658b8901c60b64657801306c21b0c15b8d130de6064c3414009801e002400c8007167e005c217843100b2113c16f833f002a0c9c26a4017802e2ce459f80090d72003c218842f084a27cc0018bdb166e0164009802315222f640148af715f602f431281e90055007e1388f3f167e001c061801f007900ae1638be500d61f22014c7eb0006274c4238577032a00ec33786d911a6069401c8be480472ce459f800f084a004c00480030d7227cc423804902761fac2bb802903561b6434e401f80f23bf200bcb37000e2cfc23a87f5001e109400189d3108e2ce400b801309ad005e0078b3f084a002400384750fea2cdc133800304c6067400b82b7195d005e00189d3108e)) (q (ReplayFast.packedGroup 3 0x141698b3709160f4a006cb3f001610bc2188b1900062bdc21289f3000a2ce40fa826916122c7c59b88a7122e18940068b3f166e0014245800705a60f4a006cb350d722a0c0108009079d002e0038b3f000a0b4c4078b3680132cd42bb8850800b2ce40018b3f108e2bdc57d800b0fd61ae400289f3084a10bc21880bd166e2c641368009167e00140018425166e2bdc4f980bd1672006c312801300e10026004800d0c4a07a4009802a801b2cdc59f8431085e10944f9800315ee344c453805d0e4e00940f5879115220292004c003166e2bdc05e8b390fd62bec4e9815300122a3c546800d1a2618ac0f4871f0026) (ReplayFast.packedGroup 2 0x2ce40018b3700020042001c00516822ce4001806f010213ac397400596722cfc003800505a6002c4f98425085e10c458c800d001e2cd43f586b9166e122c136806315060e340df802106fa00240be825d08c611c400980ab04b5004e11f86250f222872007cb3f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1004a00800a000008040002000000004000010008000000810040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1004a00800a000008040002000000004000010008000000810040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1004a00800a000008040002000000004000010008000000810040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 59, 87, 100, 122, 157, 174, 183, 205, 207, 219, 229, 231, 234, 244] 0x1004a00800a000008040002000000004000010008000000810040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
