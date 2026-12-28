import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16fed829e)) (leaf 0x1622b45282d)) (.fork (leaf 0xba15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xf61742d853) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b235464859)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x188f0a2ac)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x105139) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224446889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x153876)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xb215c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b235462895)) (.fork (leaf 0x1021e43b839) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xced96242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfa1742d855) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1141f7)) (.fork (leaf 0x1822844e821) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63857)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10d1c7)) (.fork (leaf 0xe21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee62a2)) (leaf 0x1622bc558a7)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2dc59837)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b7)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1be35c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15587a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1101df)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a819) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1b235c6a859)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1181e9)) (.fork (leaf 0x13e2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x172ede2a0)) (leaf 0x15a2944682d)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e635469853)) (.fork (leaf 0xee1cc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d638c6586b)) (.fork (leaf 0x117197) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1722dc598a7)) (.fork (leaf 0xf616c2984b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18c7112ae)) (leaf 0x1822c457891)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1b235c63857)) (.fork (leaf 0x104a07) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1161a7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x154878)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe1642b817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2dc5789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43284d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0xf21642b819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152874)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432845) (leaf 0x121892))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3783f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842c821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x185703604)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee17c2b847) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023045c8b1)) (.fork (leaf 0xde1a433827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023846c8d1)) (.fork (leaf 0x12223c46889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x109159) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a432829) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x150870)) (leaf 0x1622b44682d)) (.fork (leaf 0xea1742a815) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d452895)) (.fork (leaf 0xbe16c2984b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646a859)) (.fork (leaf 0x15623c45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1578fe)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0xbe1642b847) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021e434859) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14e29451883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee35c4b857)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1151c7)) (.fork (leaf 0x1d21c434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be2844f81f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc568ab) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e72a2)) (leaf 0x1622bc5588f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235469855)) (.fork (leaf 0xfe1dc2b837) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2744888d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c48821) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bb)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642b855) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x10aa13) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x184f022aa)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee15c29817) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x118a2f)) (.fork (leaf 0xee1bc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11719b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x116a2b)) (.fork (leaf 0x19e27c4780f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x173ee02a0)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1151d9)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b3)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021f43a86d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4768b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c6388f)) (.fork (leaf 0x10a16f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1816fb2a8)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1ae1642b847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 59 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a6ed2a4)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba3646a895)) (.fork (leaf 0x106a0b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc21742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3746689d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1422744c821) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1568fc)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16224447889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2e45a835)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1c23646a859)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1706d929e)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1aa1742a845) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc33857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf61742d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23646a899)) (.fork (leaf 0x13623c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15787e)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b857)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744a88d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2d857) (leaf 0x11b806))) (.fork (.fork (leaf 0x10a139) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224446889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1538f6)) (leaf 0x17e2bc5582f)) (.fork (leaf 0x1ae1642b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235462855)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1c237c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1161f7)) (.fork (leaf 0x1c22844e821) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1131c7)) (.fork (leaf 0xe21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x176ee65ca)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x16e2cc53837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2344580d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b9)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be35c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239462865)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xae14c23817) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd219c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x10d19b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1141df)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xf21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1736df2a0)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1722dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101d9)) (.fork (leaf 0x19a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f899) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x18ff1862e)) (leaf 0x1822c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x10116f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1171a7) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1548f8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a232463889)) (.fork (leaf 0x1d21e434867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1528f4)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea35469855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822fc5b8af)) (.fork (leaf 0xea1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744680d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15687c)) (leaf 0x1822c4578ad)) (.fork (leaf 0xbe15c23817) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xbe1742d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1508f0)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x114197) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2d84b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1b23544c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18bf102ae)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ae31c2b847))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c63897)) (.fork (leaf 0x102a03) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca324628c3)) (.fork (leaf 0xde19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x114a27)) (.fork (leaf 0x1422744681d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1131a7) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xee17c2c857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e42c839) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1181c7)) (.fork (leaf 0xf21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1be27c4d897) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1776e75cc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba35469855)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219422825) (leaf 0x121812))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842e859) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c434831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433847) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1171b3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23646b899)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(bitC h 24 1 5 (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x151872)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1d42a815) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1181d9)) (.fork (leaf 0x19a2744688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b5)) (leaf 0x1622bc48831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43685d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4748d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1822e45a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da39471865)) (.fork (leaf 0x16625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de37c6784f)) (.fork (leaf 0x10c16f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x181efc2a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xee1642b817) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x19e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b235c6a899)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x10e195) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xea1cc2a835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17aeee2a4)) (leaf 0x15e2ac5382f)) (.fork (leaf 0xb215c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x16e29c4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10f18d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be35c4b857)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1d21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6d05a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1887092ac)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xee17c2b817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c69897)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xba16c2984b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a02dc05b020909f680c901b04fa2e2c5ee42ef906631bc41842eb8bf6104a174c1eb134d0b4670b8e2c8593398c1508e64858f31c43be42c594762f72161c5f304c504568028115200d0b0661882da857f3dbc22e8f708577041c4a78a3a85732f7c2478c5309150ade7a48f5a856b1f945a0897d05050ac67d381131f510a9e5a08b1e854b4094152427784ee40ba152c27720590a1e1438bdc854727144de89a6852f1c8436b4289891a2f7a143c417187e1062142cb41162d0a0e58c8ca7162d09fe7ec855f1fb509f680c85fd203509ee53b8bea84ef40a408b902a84a309445ec42758c7e2f7a139cb2f12fa1fb458b426f9316264c4eb426b90e621c4081424b941a092a133cbb7179509463b98c7d0ee909161228bd6849f3154246424d8fca2c7a125ca0b020509262458bde848f278c4f28bea848b1d5c63e87548487123c5ef424197262e5c5f5423f8a5230fc295423d9cc60a94732423393aa32644e9423187a6124a07ec0fd17b9087e2a78c450aa1087631f864504372cbc3f2820d9682082e4be8b1683ef045c3144095812a1bac5ee41f582d615220f9c86317122dc20f8c22105c107be22d8457020907b646681eb93ce278408341e78eb62f5a0f0ca6b03c107961f583ed020103f607e8a3703c329bc08341df8ebe2f5a0eec9ff1406040a0edcbdb052a308c14840fd97ba28cc07e8a3682bb2f7c1b5815c83af412c82d414982923b120e9c1491d8507460a48ec0839f052475f41bf82923af208ec11d1bb506ee08e8dd8837304746eb41b7823a37520d9c11d1ba504e609c8dcc836304e46e541a9827237220d3c1391b8d068609c8dc4827f04fc6d74185827e36b20c1c13f1b55060609f8da882ff04fc6d3417d8016367a0a0c1411a9905ee0a08d4a82f305046a441778282351a05dc0bb1a5904ee09d8d1c82eb04ec68d413d827a343a097c13d1a19047e67f811f025e33c20b9c11f19d905c65ea895e82df2f543e2416d97aa1c120aec49f0919056e1f3810080b3016408041499d72000475d414795922b2c08141439a4a349c04bc6e9012e2f72057c0af17b504fe6d1810d1b4904e66e08dc3026f05b45ed41339b62306c6d941219bba066c6ef411d9b9e04446e8411b9b1e36346b18c151ac9002e0058d891af1002e0a181470282353c09a8d41027e34c409d8d23027204740908133026e046c005905920ae32ca005c00b1981046e08d8cce826f04dc66c41338266339a090c12119ed047608e8d06827304e468a41479aa235820a1c141026a02ec6ba8d771ac635946a88d5d1a9a34fc6968d251812349a08fc11f19b6042466e411f823e337a0a0cd43021e351209ac0bb027e34ba05dc141028604d4097811f1a02340c67d8cef19e233ac66f80bb19b9050e09e8d10828304ec68f413f827e04f409c8d12827f04ec690413d9a12000c685413b9a2e042c68c4139823a04d4682411d8242047467a4121826604846724133826e04cc66b4137826e04e482b9055196104e60058cbe826f046c6664135823a04bc679411d8242047467141218266048466a4133826604d482a9053195d04d60058cbc8267046c665412f823a047c670411d824204746694121824204bc8299051195904be0058cba8243046c664411f823a334408f8121209e41346544121801632da08fc11b1989047608e811f20a2413c655411f801632e208eccc702372f4c661400b979e32d2004c00918ce002a08cc00918ca002a08bc00918c6002a08ac00918c2002a089c00918b6002a003c0091872002a002c00517f6001a088c00517f2001a087c00517ee001a001c00517ea001a000c00117e6000a086c00117e2000a085c00117de000a084c00117da000a083cbd517a22f9a082cbd3179e2f92081cbd117aa2f8a080cbcf17a62f8207fcba7001503f64b8800681f725bc00340f992da001a07bc96b000d03d64b4800681e7250400140f1927a000a077c7d9000d03b63eb800681d71f4400340e98f9e001a06ec7cd000d036e3d2800281b31c6c00340d78e32001a06ac713000d034e388800681a31c3c00340cf8e1a001a066c70b000d03263678002818f1b3400140c58d92001a061c6c5000d03063618006817f1afc00340bd8d76001a05dc681000502e6003867f000902de003867d000902d6003867b000902ce0038679000902c60038677000902b60038675000902ae00186730001029e001866f00010296001866b0001028600186690001027e00486670015026e004866300150266004865f0015020e32c800880f7194c00440798c46002203bc5d5001101d62e9800880e71744004407189ae0022037c35d000901b61ab800480d70d540024069869e0012033c32100010196186800880c7060c00240618302001202fc17b000901760bb800480b705d400240598282000202bc0c900090156063800480a70314002405181860012027c0c10009013605f8004809702f4002404981760012021c0b90009010605b8004807301b4002403380d60012015c069000900a60338004804f0194002402580c20012011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x39ec252ce670937394424ace3b075f38ac1d1ce15036737fc0d0c1211bd905fe6c9814282430e7c09081b3034236d46c8817e824304846f0439f9afa075e6a98d66825f33ac097417b99d204ba0a0c1d7028205ec8204141828241220ebc1d7073e05ec81f439f8282411a08ac11520060e8c7fd4115822a40320e9c1d320020e8c7fc41d3822a402a0e8c1d1074a3e920e8c2b11f61073e0e783a51f45073e1588fae837306e40e783a11dc9073e1d58ef283730e9c78041b7836e06e41d08ee283730eac77841b7874e3bfa0d4c1a9036e0e8477041b787563bba0d4c3a71df9069e0d381a907423b7a0d4c3ab1dd9069e1d38efa829305240d383f91d51069e1d68eb68303074c0c083f91d4d06061d68eb482ef07440bb83f91d4905de1d68eb282eb073c0ba83f91d4505d61d68eb082e705cc0dc813d1b7206a20b9c1211bc9050e0a181b7034e06046db41438242378a097c177073e050c0ba812f02e60eba1c4caad17b103d60f58107135603d44ec438585e60c6c08186af071105be09b834d02de0e140b8449382ae098a1f8cf6f1ee20d641f8414582161b6436b410d821a13940a68144870f042c1c3432182161c841c3431f85360544190831e86ab00ec1aa4491821602a403e431d82160c72183c55d060d0c3e5ed815f061d099e085808707b201f20b3c10d033e059c0a240098012099a17acbd70e4e0bd2247c847041e363c6c6878f0f1210140938bd6891b1134622844e89170144020844a890b010c02a844a88f72f5c3ac8c7703bd032e08780ca88f300044a24117822e2ec208cc1190ca1038e0718bd688ef12545ef447589262f7a238c49117bd11163ab8bd688871d545eb44418eb22f5a21fc10f0e3d10f651c8bdc887728d45ee432380020c8a0b6c0af02d910e651b8bdc886f000c3654435821a051220ac41517b9105e20b8bdc8837106c5ee41138226137220cc41917b910ce085807c81cb03945eb40df81be2f5a070c0e117ad00b6084802c86bf00141af41878222061a18bc10d0f4d0a3e1478bda85230a445ed428d851a2f6a003c007062d0a4e1498bda886304645e2442f80122f2a216c77917b110a608586d6884f1df45ec44258ee62f620c1c77517b105e6004865c827b060c0bc8d971b32046c6bc8d7f1ad2354409e417982f2109421381791aa204f46b58d5302ee0e7c0a18175025e0ebc0b98ce917fe33aa213c1791aca35a46a8813c884b358c6b48d510279108e30b816b0269108670888411c25107e2758100883b2c6c64d8b12875f0ebc67e427d84fa407a209c27d203905e60bc8d848287050c694439f873e34da1b7c36b06de2d04589441184c23074132440b8b7e16cc5f443c59e560f14796439782160f7c1cb44079ede29c47b84405909e085c08383ff800a04121fcce9f02fa3a721face731cae393a1f9cf2b13d23cb21f8ca7d17d50fbe2458bde87db2f740f783eb97ba0f4c24f841a872b07ac1ca810687af05a45ed43cf97062dfc5f543cb87a612421e1c4911892122a1e0cb4106362c4a1dfc32f0bf614921deca6d14d22faa1dac32b0ab614a21d8c61705150cee5ed829905250bce3f487ef020505f61798bda827f066416d41398ffa1ffc08141358b860cea099c1090d0d04763fc87f3020502ee22c845517d1002e09983b1023a04e409d8dbf027e002c6a880bb1ab205f408d8d6c801705f408d81351ae2361c0058da0876304846f441339bf637e41d881331bd50ec609d8dbb036206ec0c2c1211bcd04ee0c283b102f2361c09d81351ae50ec66ce81791b0635e20bcc13b1ade354409ec11f1aa904ee08f80bb1ab5047e0bc83b1076a04ec09e83af023d0ed60a18d2a87630e7c69c43af99f21adc67d43ad9d56001c75643ab9dce001477443a79dea260477b43a597b23e6c5568f9c87473fcc5988ff482f740ec08c903c8283410c0049044826b02ec6af8141073e04d469e40bb82f60e8c0a180ba87470e7c69d41439a4a050c5eb80931a4d0e8676d834d1db10a2e1458bda857b398c15e8e64873f34cc0578d34873736346c7879f0f3a041a1cccf251e6e3ce47958f2d1e3e313c78b4397811201f21cac94f13590e4e54b8a9117d50e360008369064e0c8a1c5cb1b193a2c521c4c7230d1a1a1a1c3ca070dba1b5a1c2c7c9156a25921c1c7210e46040a1c0c97d164e2c621bfc6e30216281c3788296818b20bc06e80c5020d03665ee8371193e28e2069cbd901a603643ba437d86c2233c123437194622f721b3c21917d1037641580dd105d0d8646888d503d50d6e5ed861706b601765ed805d06bb028c082435b97b6058c18743599ede3dc415f8a8517b90d5e415882f026e03740b740c997ba281c0648b5d14650d5610b81c086a72dbc64f8b7682b70f8c0ad4295852a2f6a1a8cb15190e2c721a7c9250ee50cee1a58548866f2f643bb80cf066b1e0c08343338eba2f5a190cc0b04c50c7e14d815104c90c76112807c8637261c4c481028633167c2748524862b138c29383138ab6157408240cf97b21ddc0678772862328cc5ee430f85360a4a02ec28b05220174186c29d02090c2e04880de86132a045438106860f054c11f43058aba054c2944303900e0702180c3410ab60bf62a98c210a990bee088855d02a6083c0c342f98682119c22442ad9cc60ab473242f58dba)) (q (ReplayFast.packedGroup 6 0x1a262a4854d0106172a2dcc1990b2f16e42cb4687884237aa342c0310b3e1a0e0ab81c2808f065c33f402f808e00bc01645c78b8e16ec58b453b83f214ea245c08d0ad60412242c48b090a0392340c34b098211421a4c323068a0d245a089d28cff00c401645cf8b9e2f7a33ec42d017a109233dcbd70f061a542d18c75088119e63c2878717d5168e2d18bd68cef2f744ab86e7062119d663b82c4866f2f6408386a9066d19ce5a086b3023a1582022c02f008a00b2338c5bb0b2d19be2608b410bbd19b619483448cd72d0435989d281f7269c07d89a48baf040c08e87bb0bad0d161a283228cd300d4016407f813a01fa333cbdf06ea199626083ee80c7018c08240d78c161792068c0d101ae060a31dc6170c75188e5cb86228cc720e4083466184fe3f7a318c0910c6118ee1a6863a819b035406681828cbf3f3c7ee465d82c2157410f465b8b562fa22fac5a9028717d408c411f9ea63d8c7ba411b823e046c0a1439186da0da4306438f871e0e440e1465982f600fc09746579e163c7a32ac18b0c99194e07180df090a00a4082408d97ba023422d82868ca338441008e128c9f3dbc2368f708c9b041428e864b806e15b22dbc9e70b6d192630b834b088e316422945d7828e175a323c1370c83153462185508c77172c2a6463981160c4a31ace11109e384a318c15704bd11e6564847886133dbc1848f708c53263c188462782520412312c1570a55188e59e80088c432cbc58a461f868e152223cc94908f1180e30185590a9918761bb83730201186e11a823702011836114822b0201181e4eb8c9713b1180635489d68bfb062c16e42b5965e0ad22f8ce11108e384a2e6cfcd04fe13b47e88fdf0b9917be76383311d91179e7c784b31f21178e76389571d91172e2ac85ca8bc32dd46538b728bbf0e244eb812d8d662f6204ac0950dce037a093cd8f1b1a049c09681048bbb0c5c08145d9868e0bf22ebc1030f560c5a2eacf671ef101fe03f8432817f02cc05680bf0189174e03a8be88ba307ac083895b13b9173e251828885e70bcc58a45cd87560e9413b83f9030a0a940dd45cb8aae2fa217bc2f717d117265ef847118960a222dbc5b7192e17163558b4113b116f64d38c91135116de3558b4113ad16d636f84288b631b9451e45af8aae16d42a842bb8d1604ca060c9a5018226b207ecbdd01fa078437282ba8b471a543c18332887b0784083894f087916665ec87810dee10b22c8c6fd085116365eb8a990d322f5c373890f0889162e3fd82da8b0b0b9416f4571920615c22c1c565088d15ee1478c1f052115e60818569026515de11c85148aeb23f42b8c7e111ed15be5eb8037025a03822b6c1c51832072a2b5cbdd065a115c20d42958d1e04ca0afcbdb0536057c14a45698fea1fc40814567832a04022b2c0af0849158e17682e28ac3274c4eb80f70189155634881328a8f13942718100863b0f9c18e45458fee2d04589442382d6185c21189db13ae0d342e38548840f2f6c14e80a3051d080e101820703dd13a611082e2828b1bc40a24097812e2f5a14acbdb0526304c14a441f89d2107a185c30b17ad0efe0ab85ad065e0efc62e85228a870d1c191453b82a60722299c329064514be0fc81fd03dd05960b284348a43070461281c28a3b07e40fe81048a331fb4597838a8a2b0bb40c582e2863b02a4042831c8a272e1455f8b708a231cac21444b389662a6c5ee450d86f20dec080450b9ef23dec15f8f631e9a3d4a284c5590c06154a282cbd701ca301c07045019ea23d9227fcf511ec113e67978f4289ef05d478d44b19e0e3c6a1d6cf071e410e9e1d683a6895f39a473e44a59cd23a0a24dc1b31ca5125671e8e52875f38f472c41a1834238b2090c1211c0d0e866f78e06837f048470041a79bde38020bac3a102ea069c0df8ece87430e847844175874605d42578e9287470e8c2528e7e87470e8c24d8e6a874706cc24a8e54836706cc1d78e3e836706841d18e2e834305fc0d98e1882ff04840d08e02824305fc0908df080fb042c043823700f91016423820f08090a5e50686db0216219437e8296873f24d443b427d926a1f2a0ebcb470f8d047e08f84b08287047c6bf8143073e36520bfc11f02fe075c6c04115822a09f21d5c3ab04f913ce7ea8fe489e33f5c7f144ed9faa3f8a275cfbd1f95139e7de8fc889bb3e2c0e844db9eda3dfa26ccf6b1efd135e7b68f7c89ab3dac7be44d39e923d72268cf271e75133e7948f3a899b3ca479e44cb83723c4a0a4ce89029113267458148898b397c73a44bf9cc239da25ece351c9112e671b8e4a8017002c71244b78016388a258cd7f02fd047e258811f1aad12c66a98d6a828340cc0a041bba06205020d8d033206d06168189036827704ec705417382763822005c13b0016383a09ec1731be504ee2588185037606c409e813b1b7912c60b98df6882705cc6fa4141a06a050213bd02704ed09f680a827c87f3404420941159fe204521d5cfef0229074e7f681d2874b3fac0e941d19f3207420e7cf97039d0ac67ca82b1074a3e82158c2b11f5906e676b81b8836f3b540db41a99da206a21d3cecd034d0e860df83a707563b2c1d08edc87570eac77543a7874e3be20a4ce9b0291060674c818082ef3a540bb43ad9d2205d20dfc4af037e0eb474783f91d410eb61d68eae895f) (ReplayFast.packedGroup 6 0x12e228804b088d125e24f83d3092d17960ab860d0112097a2dec4071ebd000e327830900060c4a1cac1eb072a1a5c2de422d8bda18241f2822d0bc91e262fd825e8f0f2cc45678acd0a491e16359892501b91dfe1648e6c8efb02cc05b843c8ef71aac41e882e8aeb21842ba47798536098a212c6fd08491dde14f829917d11dd63fd82da8bc7218c43281028277178c09d87731c0904ee09d8e1e8ee738447098c2d1bf91dc67a084bf1e7d1dbe39482948edb1e3c3ca81068ed72f5c3928bd88bb717fc2ed8b7689eb088c27a86f28ed3024412f8741985e0972305c17d05c608845ed41f58c1607d239fc72b0e5a040a065c6dd08510126082830d011e1cfc3a080490195170e58e8c85162504d609a85c3069631742a5441b97be0f4c260841a8ecf37ac1d08e1b1c3a19446fe81a6825b05f4096882e85830b0416e441b97be0d8c20d420f8c1a0b6a0a8c151041e07223b2c11d1055158e11085628ec71c9447b46e39eea3ddc2038f5f09fd09365a0824c84f729cc13d44bf87d22f7a222c31b0d19106e24f847686672f5c3718781066508261318c0b04c90816102820903dd10665ee84191816106a220c4bf1cb6393a06ac44101aa11123b0c00f002a056c1a184c1088d1c06395872d028d059e0a781668df335e46a8811a89d72f7c1f186d2805714a40e481c300560c4a0e8c1d109d506a60e8870082ef05dc0d4417382e6387a2f1c13b1c4113ae37c84ea83731be47e341b7836e178c0dc8f148ebf06dc788475d836e3c3a37fcf890dfd1bc615f8bdd0612213442483f08cdb1c9437841db8c7e06942b1405797b6185c05181db00ae112a1edc37307b619b2004cb3f00111d6e5ef84c106c611d223cc98308f1177e26085de8b171fdc2c545778c7a15da3acc85f0dbe1442299c4e3068e14ca36dc9850db51b3e3678bdc8c4708dc1f384908beb2a9431144ad895a17d21c6c4e307c60d1c1c643a1874e0e823abc3d30d011d5600e801703dd1d465c48b748e9b21845b8474b8d2a26aa3a4cf870dfd1d1e56581f28e8b1acc4154743957e2e145bc46db8d5a1b6a339c66b12ba19ca11cc17d05bd035e11c80d68827104c380426182fe1c0c16886511bf90126020804904c11bee7ba82b18df63e14158457b8af62f6a3a0c05100ae098239fc04d00a60982331c83d0cc51cf600f801d024e2f5c3628bd88e773cac4f48f2c8e733cac6278f2c8e6f1acc4eb473592fa2cc458e4733839630040e447318aba058c320472f8326065c0804727823a2c4a391c5cb024a04ac189471f84be013c13142ad9cae39b2004c933001108f6156823d17d10c3614d830c8e3b2ce459f83bc805b00b4080468d8d621f8c34681328dab398c36a8e64842b084410a8be88e371be47e247198b76154238bc94d02051c562268c410895016e0e486ed00b5025e19681048127024c04b47138006119c08240e981d220c2388c211042a02ea387cb2f163d071e01c8029038d1c361f98f3287c32f7c25183e10b911c2e06f804d01c11c267088e13041e085c08243358f020cd202fc1c300be0712037c06f020915d6492857484cf02a413346919f9a13b41d582770e123f447ef83a507f20a945de86908d3b156c33bc32b0a4519d6029804d04b919660ab85ef806a179e0cb81c284a7095412985248b9b046c6bc45558bda035a273c72d0fd61abc2aa41118222041a26ecbdd171219da0e7cb3b13ca181a0dfcbdd0cea10ea0d0c5ef1bfa2f5c32c8d65037e0b4434381a082f705ec2f3869d1e4a133415b84d509ba139c2e68fc51f76073c7c38f791ece3d5c1cc8f468e1305ec2e644138bce1372158c5e705610e9e2f7841282eb178c1d3412f8bde178c09781751e4106a62f181a8836f178c0db44cb8bc6132a0b9c5ef02e504f62f7813c824304bc2f78120827717bc09d44f7825e17bc2f184f6893717bc097849a8e0b04bc2f781be874717bc09783a28e0717bc09781a082ff17bc097817e823717bc097811a836717bc09781b31cb112f600584bc8973002c25c43ab82f60eaa08ac17b0229074e0bd81d2874b05ec1d244eb8d3a13aa380c69d09cd1bfe2f381ce83a3179c7c681d08df71a747dc46f98d3a3eea218ca9d08610cc64ab833117b91bd63938729028d1bce0b484348b03160459882828de323fc36846ef820a0c4c19685268ddb070c01581c8833f067c0d181008dd7160459882828dd32f7408186cd12920c4236dc7230ff20a520d5c1ab035a040236bc2c91ce11b5646b88d3020d1b4e26082488da324943fb88f68d9f10ec64884388d9b2814503810288d311840358104850f2f741e981ef050d0a460be829088c311842348be88d970da41b681008b8b2d0405f85c487972f7c25183ca8d93064c16d46c7977615121e1c3c317bd1b166c787891b19047e5ee8f4f057e047a361cbdb0c2e05ac14646c197be18fc0ae46bf81160a7413246318bf618c235ec3c51e3e1aee7818f0a84632f7c25182308d7309dc1fc82a50d211ad64bd897f02050bce59782f28d4b25f458c46a197be0dac34fc4a7049f093c12144b7964e2c72005c5ef096e002c3288dfc801705cc005469d9f662b347da45ef9b6205646d9417b96823ff2097c12f0cb22f5c34d817a8bc7178c2f78bdc8bcf3e447c785e70d272a7c5eb4691a072050221ec43d17b9))) (q (q (ReplayFast.packedGroup 6 0x3de40d483f50e363e043a440658ab201943f4865b0e762fa47818b31096a1d74267897d06a22b240a38fcd0706042c1dc8f171e463e0479b87eb09a60d7426a87fd08263ccc1fa8f1f0e363c2c3a481771ef23a047b382ad1eae21942da8f4d015e194a1dcc4b50c7a403c317827f0c2e3d7c6f58fe7069618741a285351e9a0adc26a8f8108260fd438d87491ef23d9c7ab87eb1e6e3c9478583b902ee011c7408d6304c21ee243fcb45157e25f425b487d82ae16ac2fb85248ab317cc2ac85268ee32eec5a28abf0fee107232dcf6f1ee2193c231846b0cb61dc23e8c46308d62fa2329c3d30176123231cc03d0fa114d61e980bb08a101fe2ad853702b6055c03d8bd70a6a150c080808500fe194c189849d006e08540e0453597ae01ec24184870c7214d443dc1290e4521e60a38877823a107229ac5370a6a1574037486f8b5a17ba435c1970326056c435872e90db3a140c043918722093a088c46d0221219e054828e8e67386c3f740c3962e328c58940798152124412a828e80cb16b40ab85290a7214dc29285f7060a19641c6860d10ce0b8437687330186020c0378065096a01e2435c6cb0a8521a60c9879e8f63056c3d840c3871a056c30680c290cf14f429a87c28297052c37943458696056c1a287b090bb1014709485b896a1274238485989a60d7442bcf330ff921565c4886516e11a7e1b1869e8ccb19945ef48539ea63d8a427cf6f1ee2205c235846304290a36617828c90930b447214847883a1e1e3c38b16907f24943a2483d8442124a41dc2d109290cf61e981ef067920e67b78f710c9e04465438110906f0f4c23a48358fae0a3a03bcf330ffa3d4a039c07300ee07221cec5ad073a070a414c18b0e651ae67088e130e12043c076435d9ebe3d6435c433d88a2113419e835c904f3a040bb406f88a2012c03746b99ece136c28584130e9213b438d8fd11fbe0e9435c482583fa00cc0e24343844217cc14f849286470d0c19143a3874605d23b8c157005518e60708bd7006e18e4071424f849e2f7a371cf551ec61b8c3b88f748e571cfc08186af0265189e091862686c31cac0a2423b847605920f6c36103d9208e08186738dfa1d62212cbd90ce61acc5538424904312a408c481f89522fa227cc4b109f11eae25a87aa8e9b2e243a647c99cc61f247324575977615d2387c97d0e1d0e160848384888b0284222480d9bfa1c14406481d8d6204ca40dc2e505c520660e986b8902f193c08288119ede119c7b8480d85a21a1c130442f955210ba389cf6f1ee2193c389830881db211c427810681d303b407444f5829613d219bcbd9124a0cda339c31b0ce5030e0a58434817b02f4061882e8d23055c348480b82b60922339c6b3154e033c33946d3897e1b4a404ca990dd1201643188650dd113de27b84f89007118c36748019ede118c7b847c78d6220aa3b8c2bf1e990fe63588294854b0fe415246918bfe2e1429242618f8e354413043f587ea1a420bdc77107ea05ea0d0cd510f8e068227cc77109f104be3e38d511d1a04ba269c77109a50ade3b882b68243354409044f79aa21f1c27b449b9aa21f1c24d47059aa21c121d1cd510f8e0e8a381cd510f8e1c0a0bfcd5102fd046e6a8811a85a31f1c16841b38f8e35440d944bd8f8e12f2005c7c7001638d4725427787ea09da152c3f505491ff63b88f448fe31f1c71947ef8f8e38c23f5c7711e8d027604e808108651fa6294802b0a72081a216c1fb03910a9e3fb8b2717762afc4be82a6858f0cd4163842c8fcf07ac303437d954e1abc4e941ed86fa07b412345d38d5a1d922cccaa70cd50cde5ec8725154e166419b40798a52174c29280790a511ae61fa81150d711f8e30d85148fbf1a9c427878a877700941dd47dd8d66033c2b042b385662fa23edc6b3168220ba3ecc4a502ed1f5e09b882a8fa700f43e947d596622c523e9c14d0fa316b40e14789829e1e223e7cb27157e2c523e6c1570f111f2e30b8bda89731ce478b43f5a042186481142058f8e38cc25c42039cba0fd20f3c203040a02ea0efc1e718d6077a3e4c2ab17b505960a681648f8f389c1178e288daf2f6c7278e5b0dad1f165ef84a705111f0e2968c1d0a511f0601c81048acf1c6c7e8419d833a159a132c31f04c90f66257817480fb02a41ec807c84cb0c34082808f04c9113e2278c1308a10ab671c82c91c820ab23dfcbdf08ea313423847bd9aa22f646bc86c502fd17366a885cc8f73390c72b877e8f6f1d7479146258b3e18923d9c983130a040a3d8c1010152111a24bc4c1092d1ebe0d285628877024c048843a8cfb07845208a4b0cf90c5e3fe83168f57127412147a986560ed460e852c8bcf00c42f3411188ce2a0408847a7807e00f44d54097812e07bc082831306bd1e960bb8e6d1d011e563ca8b6e8f47047c15847a184420b8233bc1530aba148a030c15709261bb40e4871f00c20c4c33b81048f2f2f7437387968f3f05a408641779d1a05da0bace8d02e90606746818089933a3426441499d1a052227bce8d09ed1e762fd81570a463174292479b8c3a00b23cbc79717b91e665ee80930f2f2e24188479599162de23c9c101029a1e323c8c6170146112a088c11102091e362a38313047d1e2e3fb8925105d0ce619c83228e4f11342258389069a277234bcbd7006e1412304cb410e4d) (ReplayFast.packedGroup 6 0x7da1d8cbdb02d60ec22cdc9250ae106c62cd862d03611fc60ab825e8a3f09ac5b8432387c60c8a28dc2b709a90bde18683cd0eed0b9e17382f681fb2e2407e42638a3e146c131476392061d8a095c30d02561dda38cc16b0e310496092812b02091d4643087508cbf3f3413f865e8fdf045c5f541dd83ba208a3f5c4bf0cc91fa673681808cb72b3458942af8eba196a0c3c2af030d1f4e47888f516251f1e24e84b50f7d1ee679b84d284b325f412c47878f0e2c4a3d5c63f17bd0c8e1b9832289f33c5c1f984f88f2f055c0e4477f893a172a3bec1a70b991d6e253875a8ee325742cc476d83c221341de4767963a0a0c3fc81468e772a643cb41b18bee20820a0c1b10281192e40b884f0c951c9e0be882c8e2b1ac43b7470d869a292422846ff81a6033436746f9826e1f1a233ca6f0db21b3a116c46704591b8e7ba86fe8d870bb43d04431924a10c2351c19905811a7e3af8f228bbb3ddc37f45b194de16c227ac1eb0ba21aac30341bb8ad217720cac19509e906160c281ba8527210c4228bea817b2f6405e82928d13046c0d3465b9e46194e79b853e8c5705f41284463807a129c06f422d88da118c11646299e060af22f4ca810d7117964ae84788baf3da47bc42139c22084c70942bd875a0fcc42b42b39cc6399415e82b28ab32174708414b8326052a027c04f17ad0036009800d0bc913265ef863f0d41059e272822902cd06de26481b6829305240db44cb8992132a13bc149099506c613b81b0830b09dc0c244d38fd6134a2a0c7eb1eb114fe3f58f5682e705cc3f8413b82761fc20c0ce87030114e670e87ee892f0d8c24b45379916201229ac7150e4d14ce2f185d68297088c0a545318f562f7a222c0a5088914b605c877c80eb138403a42898c8a0a22293c45b0c2e0f4c26080a30696114a096c2ed025913be26f818f0b3e19c20edc22103b5139e117887480ff13bc03f42058c5608120efc1df17ad0f6e27183da896f25fc2734479940a11e21eac3d50a6511c625b8bda823f1b8c08f417588e205d2067c0cf03d50aee35182ba8263363c6c68131024d14560c58562831306340c4810089b739b43ec44b79c9e1ee2257cbd9124a1092252c9ab1936268a217c933085d0b4616883ae88e3126c16484ae88631ab441542a9812a1b3a027cbdb0a2a30c43f182a90d8600c4029804f01c9109e4be81390e56265c2e343ff932618a21fac4c10c910ee679a87fc8733051c0bd435d959a13840bd434583261f4a19dc91f01b90c1630b834b09820d141b987b082e30d340b842d397be0f4c24f84748597106c7a642ad8d3e2f7a155cbb31656244c21842a983160c0432642938d4e109a12ccabf096d08ee2968c190a4d08b610a8104840b16ac2f484a9023105960c481648343253c4f089aa82f72eec3a641778c8a18f45c48b7080cb01940ba4131800a1db2041c72f05b501fe0c4823a80f71dfc5ed40799cc6399436a82ab05520ffa039c1b91fa1019641d84ae80af1c343fe400380ca01e41698bd900f22d140328bbb00e61074566877102ae3efc5ef8bdb059237ac09e813b040a393c26286171ebe1fc47f3807505ae062c0c982cd032e403c6fe815b12fa381442386eb0bf61f0c7a685370a72156c02b828b05261c2437c80a904b2386c0d3886b1c721fbc1688f031c8a125436b82ad094a13247438177099606043c2875f1e16000c7c0817a80f32f6c11080650ee22f6c0ab8b45177601cc20e8acd0c2e1fa4598897d162d01d631e822c80e71fdc03240719e3e215a032cbdb0c2e2d14110806517be01cc0c9819702b601e44be82830dd601c459387c30c8a21f429b853905be0b9434484b50106113a038cb4500ca01cc5ed8bdf0326065c03c897d0dd6056c1108617083a2afc43e87c30a6e14e40388193032e056c5ed8617157e1f0c29b8bd90a7201d434883050f3a055c2ac887d044201ec165807f06761b6c5f48147096a1b74401844e80e30b7c1728689096a113c0388470810701c423840798326065c0ad8bdb0442185c5a285410a6225f414186eb164e055c2a380790a4501ce0328bdf17b62d140398acd083a1914160407380e61914160407397b6088430b8b45083a2afc0ab87e9166225f458b406597b61fec5ef80650c8a0b02032cbdb059237ac09e813b040a393c2628e7902921fc43fd8bdf0df21d9c3f78e470dae3a140c081b704420b8417682e5010635e47f3887f1f7e09fc0ab879f00e60b6c31e862f201e01945eb831d0c723c0c3ae813117b62f7c0328bd7063a055c566897d0a8e0d4459885e68263156432d873b17d2133c7e6813103420ee43dc8f171d023c8c0bb8f811e6e3c2c3f58f1f10b104c66c781311b1901965ed87fb17be088473c8bd91af20b8404182e50df21d9c3f7887f05b618f4807862f02ae01cc3cf827f1f7e0b246f5813d0276081472784c502921fc472386d71d0a06040db87f30ff2185c7af8fe70d8a01945ed87fb17be2f6436282211cf235e4170808305ca1be43b387ef10fe0b6c31e900f0c5e055c039879f04fe3efc1648deb027a04ec1028e4f098a05243f88e470dae3a140c081b70c2e3d7c7f38acd0a7e14c4271897d06a22cc43ce852303863d342f9873b17d212d43d880350bce3c0c6b1875d04c2133c3dc82b71d0205dc78583990fd63d5c7b384db1002)) (q (ReplayFast.packedGroup 6 0x1d7e79b8540899b1d7c266479f8ebe3c923aec75d09991bce3ae8f24830339bc0c046639cde209a0b9c1731c8917360b98e46801705cc005413b8276391224dc13b1c8d0ebe09d800a84c309841d7449584c212521d3c2611c850e862e683a0823717341d340b582360e8204fc0b50cc5026604c809e872f0e5c24d45798e5e1e7a024c73f0af1007600e80488447088c37941f78be607da113c4e1044d06ee56381ba876f2d141db471592fe1c52331c6630f6a203a450c6cd02ed19163228bde8aff11042bf489f92fa1b1a2bac7010ae9052643681488aff15fc0a4488b96820e021dacacd157e0ed2262cbdb1c9e0b24262484582360e9a3adcbdb1c9e0b24445413582d604d2309c07517bd12ce5eb84b301c5099e3ad8bde81a7263c069406d80c601b4292423197be130411882670c3905e630981788bf3007c00b830d0116088420844b1908a2f5a06acbd70d3203521dcc22117b50c9e42b83b9097212c2175c3270a4902265ee808905d504662fc84a1023122761c4847491370de41ea489982c615742a6479f8c361e7c08046a58c7e0b6a0e4c1c91662167c3524897830a190c0a0489585422f6a449cf6f14fa3dc2448ca010ea1223e24f8bde86570cac0824461843211821e4c3c908d50e1656483848ee30c6c3b84385828e2b2c1c24691863a1cba288cbdd01b210e4198869088af21cc288406b88ae01ac0018bdc90630664160480d9bfa10843d4457f8dae21b2075c0ef01d620c20e2cbdf09561722024c017003e0122012c025004e07122a9c80d0929133e4c08b310afe0d42037c06f0aa5133626684cf09723c8a0d3c5cd034d22364be84f4906b143c28b81c880f701ec41347fd97be14341f7406980d201ac22847a99c0a1cca0ddc0a5014e02ac43881ba8af715ec41a477f85ca0bc45f4474589521dfa38cc7190a9e153409b8744813f027c3bb87fc8b57038438585aa8e8b2d143a245978f520c321b2c3650b2d222e72d8e709113247c4998bea80e33c5c1f980708fab2d043a244bb89761154227452b87a614aa01dc03b03fa07122becacd0afa1f523ecc7b300b1126e24d82c90fb121d60ab86ec8ef305543bc433d89820cf22edc6190bb51d8e3f687628c73055c31c452f8b5a14ba29dcb7f17261782297c53b0a5e07bc01d856c8b3b1b840ef45978b3a165a2c8ca0d0b211f363e685fb02ae023c3768874910b0cbc1f5488397ba0f4c2b54339864a0ce217ac2f5028d1bce0a786f29103040c35a87148f93384c7088e631cca1f2446b840490ff0cc419147bf97ae005c00d80370b561a5a1b8c3890f7d034e06980cd06e121f64928bd88b13137c2c4854e8b1b0bb41d8444397ae163448786e718fa110a43dca0107c22f72435c19705811e4e55f887a8ed70d0422b844a86eb2f74251828686170c2c5ef863f0ed50c2e5ec89810e4a2f7c5eb837506f20dec185850d00fa2f6a185c8e711e221ac3598bdf0c7e1c945eb83cb07120c2c00882a70b3e2d043c9810f0ac10c2e43e8bd7006e2f7c251830a90fb1c945ec487b970e213a43ac3070c5921ae4358bda8ed72f7c12784a30ed521ae28a863f17bd18064f38600851b1cbc16d428b851a0a2a316c105062618b23b7cbbb028e1882357cac9028e1abc3b746338c2e1ec22b9c59f060d0a7e319857283ef0a7c0fb4573898605e20fbc57303ed217e0a981f9039120b6366874c8ce3063c33846bf84421afa3ddc34b0f7515e608186ad0af10ede1c483b704651c0e47f82da82e705cc708813b027a37ac6158e128abf157c57745558c322e7a126c97d0499089e113855488e304e441643978e0611c2112c225072d19b6430866c8edf02843b74417882e2f723e7c3750f9d166e392859a8f8f1f1c5ef47158fea1c52231c46317ad119e2338bdc8e771cec5ee484f96ee32845b842ab97060aaa339ca030ce5206600d80170e110086010801d0e111eee30b844883c704dc0f188308f5b00fc06f47418c2e0c02295c1ef089d0e5e054839680c714ac03181c88e530d042a6406786e60ddc30d83730c3a1cbc3cf4059957e213a011c06700460162387cb410e1d19b65dd866c83771eec3d681ba863317ec19483188e473f7480788188a9f154c611854e8d4718fc35145f5924e17d2347c0310e15097e044822504bd10de4f384368933128424c85ca8c5b0cb411d434f82ae17ec3a087cc84bb0a7412e42a397b21ab4396834e80c71bb403141238e4621ec0918312852b1ca414a868f054508fe26f85cb047d046631681188b73137c31f83750b711f9e5a087e684bb023c12e476f930a04e43b7485d8d622d04119437d93120df242cc1570d0630940e04417811e116c20b46218fda188218fc221063d213e5938350909b26cc4d7480190020412126c147165e0932423cf77056111ae1e38776845b11ac1164845810e038a18cc1570631015602a80430899210e3738a991479114e30b8452905b0c6c39547cf93021f3a238c5cd074e381439984708853217c21448238126021c3674821863a06542864817863a14323a5c9e70e95201619882c4900702143f847c197ae2a6417a469389be0c4c31244f99e0613e2255c4ab0d2516ae2b6805f0f81050e2d581428fdf18bc31b8be8879f0f3c3f745b98b3e16e2400c313067e154a221cbd715321a6422147fd8be6) (ReplayFast.packedGroup 6 0x3c5c1f984d0834b3c0c0d2448587563d8c20983a708d313b43a482a50ace0f960a08fdf07c911062098749086313b42b38427854a3f7c211c18507cb0e9405c41b9837213c21e4c1b91fa50ede38d84f087631c6c7e943af9ed23dea1d5cf6709b10e9e7b38f7a87170ebc220400b80161102152d00f0755045680781148173403c152409f94d210c204dc0b9013d026604d8098853f185414f437b910a2f72113c22717b9082e2cf820a86cb1f9438742f787920bda17fc4df06c906ce09981b285171af45ec426185162f6a123c13304c104662d081188447139411141658a7e035a099c3a1074d004e5ed813512fa2f7c0078bd9154e2f6c1bd8bbb10c2004c0b2870115961fdc35986d10bea2d0447c890105061cdc4cb824702662e4c5bf88b482cb25f4363401382ca137c31f82ff00260e2a077c0ef079d0e2e2cf850d0ce10dee03a8bde82430484399430d865a0c321bac2b709ad0816781820486b318042e84233954e08ca0d2cf0b00e23d4a0b2c23509ca0592007c00f17be18fc5ed82ed034a13a217fc63f09de0dec3f1429f85fe0a7a157c00b09890a4e7818f1707e60aba142c09106e90816785807083f727844ac89d883eb3d7c28581f51ecd07e67af84d909aa3d9c15f8f4d115107d63af88230a8106361ac88930319068e3fb8b41018506463fb8284831b0a4c37840d79e2e1a7c1d6400f801e04d45ed40c787ca0fa4289407f8c7a035a007cbbb04362f64336897d17b2003c5ed8bdf07a601fc051845b0f2212341a683890cd501fe5dd8bdb0fee25f40638bd7031601fa063c61702d60bf43a08b45159a107203fc57d0c99013e0d1819f0a8e187a007c00f17ba013c5038bd912fa12dc3b7404f801e2f745ed861702d62f64176897d096e1dbc3ac80af0515003e5ec866d17ba2f645ed8bd7001e02bc05480a3009e2814503889f159a2b2c3a084710a3a00fc0c5856c801f2f5c5ee8bbb001e2814503813900fe0424018814707162cc442c407f97ae2f7c5ed807f063a151a03fcbd917762f5c5ee800f140a281c09c84bf17b6185c3a0889f159611c4176803f0762062c30d88b9068e1214326404f97b6185c0b58bbb06ba1d643a0851d009e2b2c5648471027200fc2b681891682187c2ec820b0006145c290404f86ba2f7c5ed8bbb0e9a01fc0c88101031200c42b6400f97ae2f745ec8bdf17122f6c30b816b08d20d743a081f5001e130c62a804f0212063401881470eb2031c32e856d089614740fd834d0e161d141db821e809f003c1c48bd903ea2b245658bdb17ba0d7430b816b08d22eec0278bdd17b22f7c0078c5507122f6c1ae8bd71712185c0b5810b0eb2031c2bc83471682187c2ec844b12fa000c36786010a1e145c08880370a41013e18d842305da0ec430d84270c3d003e5ec81f517b62f741ae874117ae2f7c5c482050212003c0c68031028e1d64063865d091a1d0430b856d03f214743858481009d08165ed8617040a2f6c5ef83e707c615e2102c447068e15e41768237076107d65ee8bdf17761d342bb8bda832308141f28617068e2d040fa8191083919762b6851d08da1b3a098ce57074e04c442445c19e1a3c7c02b44f787e613da163c005058d16be1a0852a88d31acc5ec42fd8682156c2a541f582d616bc18081f511320bf42e08003106a07f40fd851d08d21e422e3cb450e6915f642f8b310afa171c32e48959cca225473148b990be19745a2820a875b0fcc32942b19e0618a41d68540823f047c1584131804204c2113c6df14061b3a0f2c1e5044d035e27080d68feb2e245008a3c85a30b443a94327864e3d4a342ce050fe917ae727868517b50f76424880881af0f742f580d6916f215c2a048b584962dd207ecbdd140203f2458c7ed165e2eec58b453f8d3e14fa454cf0b038d1a1642488b0861f212416841358c2e04d20e3c79f115101360e3804c80bb1864187805c8b1f2b343fd858f1625082e598820a833b04040ce868491672cc42cf83508b2f37f42bf87050b2d1af62bf8dfd1af22f5c6b186c50e0a123a032cbdb1c9e0b24032453f8ca61af429f48b19cae1d4e16487a48de7101c7af8f6281fb03f45ee44619c22384c10984610e1112ce78586f285d3024c3a984b281ab035417448af9e1a0eb2173c2e705b91cf624a883b0e7a1562456c2e118520b7a247c8491c2638445ec8d79091e165a08fcf5f023d22ae3dc882309a515762ae88aa901b0e844068dea9157058c2a542d385a62f7a2bfcdfd0afd22a6329853f104712e478f477383320b8a16cc17d124a0b622dcc5b917bd0eee3248822806700cc1dd459790921a1c1d34539828e1b1a14ec29d0626165a1d0c3a10e6614e43b981a685230a442bd48a787b21c2441d48a585a21e9433188a385920b0a413c8451af1203e5ec8d790d8a1c123fac6510e651dde054861c8edb260423a42d389820d8c169476983161b0a245c5fb0ed111ae5ee83d3091510c653682930ed90f463fa843085ef0bdc1e8830c85ef11ac17b456b822e29dc53a81068587393441d428797d21ddc161404d97ba0f4c143856b009a0412404cbdb1c9e0b2472b87e88f6b20245ee40b5816a1ccc29c87730d1115fe4228e050a7220346f58688897b12f42bf4149875e126c22086d70291048642281208a7f3ce429f45419e721502269cf3909a5)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc05887f7168201fc5648acb17b20cdc492883f02de25f42e240bd871a040203fcbd700e2045435580b3015a02c45dd87f7168201fc5ec83370e4a249441f87df017a1dec09b80af02ae07240a0887310e205b438381d706ad05065ed8141059a09820a0c6190c1e0d4a08ac071054e38e46b186511c82046c09d86d710122f6c1648e4f1cae2f5c5ec86c51af2154c26d838b036e123403f807116821fdc3c28309022a21cc3578bdb0c2e08bc5a087f717b220fc09b820717761fdc438887306362d0458f8b3107821acc3c588df04a1045613f8fbf1e2e1a7c2398bd91f022d043fb883f026e1acc3c5872517b62eec5ef859b0442055c1058115159a2b2c2578fcd0c2e01d410381410fee2eec5a0859b04161c940cc8b090f2e0fe4202837f028d05067f384690bde0d54129829d10cd04562cd815717b6088413f8fbf026e0c642ff85fb0bb617b44278f4d1f9a3d7c06b820709aa1754209874909da159c7ef81150c3605047e780b91f820e9437d8fe71ec6137c0cc8f53005621d40a8832b04090c66110859b0e3e227c0cc88750d2509465eb872502ae201c0cc87970386101434d878108f5079643888730bca2202040cbbb15922c2437a868d073501c65ed808103ca19140388abf16820e043fd82c084732f6408386f704720942168c6dd0b210896114822b071a196408041e58102190c0cc82c117b50206038808116820962040cbdf17b6088431f813e80e309fc1128f4d1ac6046c71c813b0ca21b5c73c886d1c82393c72b8bdb05921e9406b808105a201fc5eb8bd917be18f47c086c50c8a3f9c7df84bd091a0adc6fe8d790e0a0f241ec8f0d00e23d4c0f284071f9a142a0fccf5f1f9a12120f2c27f1fce3d7c7e6848482973f0418c40819cf238e46b186511c8237f45eb8bd90d8a02040a58bd70d8a39e471c8d630ca239046fe8421114a1c146bc414b9bd6069c1238d78810308947a682d117b23f9c6bc82b51bd637f46b18bd70d8a1c1408d8e3902761b5c73c886d01ae09fc0ab8f8117be3efc25e848d056e01fc78b8bdb1c9e019416481f90b8216b42f78f530296094c31180811f9a0c7c27984f710221c220a5c4e1029607920fccf0d1e2e3c7c02b8f5301ae3c0c27c81f887bf09fc7c08fbf1ea60f7c20384f283f309fc28083af0e9201d40fc8407086107e67af81f909fe104c4238422863f3f347df8501075e13c47af8407063d0b465ef863f17b6088409f4253871a15e2112c22504a62d04168864504b10b461298225157e2d041c087fb05822f6a129cfcd04a62f7c31e8f8104fe089432285fb1f7e2d047f38d63023638e409d86511cf212f436b886d091a01fc78b8e411bfa2f5c5ec8d790d8a1c141df8157048e1a7c234897d0db617945ed8879069e1c8420682d10f0d094e2fd897d168201fc5ed883d05820d3c32e87fb0dd61034271825287bf3e045ef827f1f7e01d42e8422597be226c1128bda83a73efc13f81d280ff0f7c153807e873709ac2b8415d97be0f4c31f815c80cb2f6c1648e4f1c72358c5eb806507b217c424a873d016e0e6a1e4c83b0d0e1252112c2210c7e089204cc5cb01310c661e481b983720f92112c22501050b463fd87f30f4205f4212424797b60c641688687048d197e59487e5163513de78b84f6888b1f745ec43df80fe0f7c5a08b2712fa096414186450ff60b045ed43df97be2f6c31f81990581077e3c081de861b1f844388873191e23b41e08445028d01fe5eb830d00fe21cc43887150d6a14e4647822f17ae1c541268bdd09be167c0cc87cc80ff01fc5ee85fb077d01fe1ef807f17b50f7e1ef863f17bd0f7e186822f027d0c663a98bda861b0c345ee85fb077d02265ee83df01110c365ed830d04ea2f745eb83190cba137c2cf822103321dcc3e68bd902fa2eec3b1465d8bf608840068082863f135c18f443189ae1bec2098422863f06a43718430861b2f6c03fc22112fa2d047a783f31e2e3c0c08d8e3902760e2c32886d70996134415b8bdd0bf639046fe82b51bd6055c18f800d107a069c38f807f0fee2eec32d820b0f0e0ca4196865e80ff39e4436822112fa2d045ee807f0c8a0b0404187fb0dd60ca43ce407f84fe3f347a782931cf20ad40ab8b411fce2f742fd8fbf061a2b343778819114a08147a98f810cba01fc5ef465f8e5e018a186c157083a1cd43fd879d0dda0c3232ec50f17b9194608d880c812f025c082464d8b9a1b5a30fc61d098211d2009c01317b6062c361461b876e1c8a0eac1d5039913be31f84ee8a070d1436544d9852e1b6c0a344c79ebe0afc26c446b8a0611aa218cfcd1f7e09fc2184359954e0d620bcc4c70c6e05e230ac1090c46151a2facf171e061edc10285d083a73f047ef865f022a074c05c88968bbb0ddc0ad45d99fce109a1bec24b14ae0df204bc341012d00265cb80088ba33c2c0fc81f50881136626a84d888d33c0c7af82051e16147445581f5075611a22d0c0b9028115f614b83848aef0e241e543cd879a044a2a0cfe7074914fe1a6866a8a3b0fcc3af447387e61ee2237c46f08e62fa226cc41309b1143e15f850b89ae175c234c1a908d10f9615283e489e7135c2eb844089e30eac27f81a90bba10c2274c6510f5104863288120884f13cc21344239f8206e41d88661054a108a26cc5d508d1131605c8184891b) (ReplayFast.packedGroup 6 0x2a9c35987e70b6e023e05b823881132f7454c80fc81032f5c4f081eb066a1672031ce5700f5018615f85d6808b2f7419785fb07d6116422a808f071a02040b3819f0d960404022831307da05840aa85230b4a16a40c486370fde079c0c3404d97b60bb4110815e806b053c1148434801b2f64058800d009a00d40448bdf0176018c2d681570316059c2168659105201841ce838f02b607fc2f9824f08ea12d43f7406397ae1a6448187c100c502ee5ef836b09dd02c6006876917b502260978bdc81032f74197808880c72a6434c838500c500d60068bbb031601342d681570c8a2f7c1c682dd041e0db401a81d50cd101965ee837b08560612031cb2f12fa170c179847912922132026c11903962cc47818d63023638e4032813b0eb6132c0f2804d010202ec6f583a11c8220243ae8e4f1cae3f9c0068bd917ae2eec5ed815705923e04362827f07e63efc0c588750a421e5c031869b04023d340e382b701620794026808101762f6c0e58b31001a062c43a82ed04422f645eb8bbb12fa179407681f681633d7c41c8d79092a136c05881351e2d07de0b5861706b61d0417e8b450cb504660068bdf02322f6a0e5c1e501022eec4be8190823318f428a4081801a072c5ed40638f3a10341a7404d97b600340f28bdd009a02044be8063159a1b1a031c1570bf6097c03140819776086a026c1e5001a2f645eb8bdf02ae2f742fd84df0b76063c2cf81190c4a15cc040842d17b60a7c11f84b5009902065dd892501020d920f2c00d0ed22f6a089c4c10c3a0ae2014c0290ad902ee5eb8a9917761a6448187ed0a320bd44be88b1165e0a52031c5fb02ae2eec4be87f71682082c3c3832d06520974031404d8aae2f742fd842d093202ec11f804d0282209408941c78f06071a0e5c2750a29071e35484368387062c0e54189895a0b9a058c1650161061624f883682832f741e985fb082e220c08240ed8e4a1ffc09c826b05a103267b183f300ed023e5ee85fb011e116c1e9841480c70624031406582760e2a02bc09f105d003602b807117ae05045ec86db0c8a2f6c5ef862f0c6e00345ee8a99030a0d2c30b84c1168225f403287fb032e064c2c7841d0c660c140a38761066202bc064406582822f645eb807100ae2f6c3228bdf0c5e18dc0e3800d17ba3e044be8b41023638e409d86510dae0e2c0c2834b02ae13041308f0309962a647a68dfd1bd6069c31e86db1fce09fc7208e4f1012395c3ae82b701da3c0c6f582c91f7e1fdc73c8d790f4a019478588a90c523d4c0fc40ed841610743cb81c315922b2c0a3869b07061b7419981a10b46041c0768785025a1e82064c0c9064106165eb807100ae05045ec8bdb0c8a2f7c3178637001a2f7454c86db14021acc5538b4112fa179400488790e421b7437e84570b4606143fd858f0dd60a0c2888b2b16460ef419d81e0830b18ac3d0401d8a9631742a4400d82ae08842fd83db030a003400e820900ce15e414c82f7005e0994189833f065a148c1af85a708dd071e0a082b4830b17ec1ed818480c316b403f8060830b003439740b19e16175478f874910ae214c058414b88ca07da0a0c0570c7e2f7a044c49f0111015e02b85b900e102ce493891907e1015e71c8e4f17b60b243288e411cae015c26d8d6302822f5a02bc2b500ad02c626b86fb0826052a02bcbdb17be01c426080b11bfa37ac0d380571cf22f6c5ef8d7900ca3c3471c86511c82046c09d86d710121e7c0ab8071071606dc26680b30982061415886291e0601d47f381c717be13042fd800d07a60d3c204806708ed071e7a68fcd07bd02c60e38bdc80af01c45ef8bdb0982071c5ee805717ae079454c8a0117761fdc5a0820b0bca25f444f87150cb621e437a80b0838f2f7c2fd800d00ce0ae20c2cbdf071a0f0c43783e70af105b66b1880f17ad0546115860d0a8e0baa097c5fb077d02e671c864f1022225445340b38f7222ac1e286ba80ff16b4112405780e22f7c2608f8116823d7c7f38fbf1c72358c3288e41023604ec36b838b1bfa2f5c03f805717b501fe5ee8f4f057e17ec1e9841b1e060ad44be84cb1bd6055c0d38bd91af21b14006807f1cf221b4123875d1e1622a415b83ab0baa104c3a4827f00ea0edc152818501720e947ef83b11f821bec7b18f530c52019203fc5fb17be1fdc5dd87870492172419483770c3a1004306878880af0ad40598e791f9a2f5c5ec86c51af20b245ef807504fe3f9c7df8d63023638e409d86510dae21b425e8e411bfa1c1412384cd1bd63e040388e4f00ca154c786807f0f3e22ac2f8812f00ae071a03fcf810e720f64786879f115605b47af83ab00fe110442b85d502a204ba130c38d10de09462bc80110c65081e36d84790205071e28e807e81672f645eb81c90442185c5ec87f7168220fc09b82071c72358c3288e41023604ec36b88091c9e1e14359878b177601c47e68bd70d8a35e41648bdf00ea09fc7c08f5f1f7e37ac0ab820b03021c4c0e38f4d07a602cc2e441c7823604ec32886d7071606dc7208e570aa6136c2668fe71bfa0adc26a84410baa071c4548f0d1e060e8c44f83b50e1107265dd830d0b35060614d82fa82db0eb416582b082a30084389414197b235e43628552822b1fa445181808167100c3ce40b18dba0e1c527851080ff3d7c0fa83ab088101c65eb8071022a)) (q (ReplayFast.packedGroup 6 0x95c148403b97be00ea02eca0710a901162d6865904a500ee5eb8bd900c6026c3368045170a2afc5dd87cb124a1c9402b86c70d6607244c489870b5a09ac28f80c716ee1b340dd8bdb0442046416b82cf023e01e403880af00760b1c02e411997ae2f64031809b0cda2afc02b8bbb0fee01143638989130e2f6c135836f02321454038411f869613044e185828137026c08f41218242194208fcbdb023e04cc5ec86b316822f6c30b8057071a04ba099c76900e104be5ed822101060b7c16080a907ce10cc0be87fb04ae15ea08fc05717b604461b18110823313040638248822304441604113842a001a088c197032601ea06ac34b098218ca031cbdf00c618fc5ed80d50332015c31f82fe81ab1ebc038406397be2f645eb866d00c62f6a061c3c307121112039c5ad060d01160228bbb00e62f640228bdd0d6624945eb872500ae030c0ae8056818719b43fb8b41111e003403c80c30aca2f7c4c083d3113901e65ed807104421632039cbdd05a6015a022cbdf01aa3f9c5ee82bf1ebe3d3c73c8d6302360114328849b1af22f5c5ec86c50b2e080c436838b036e37f40b68079099a0adc26a8e4f17b63f3402b8f8105a63c5c06b80bb00e61e8c2e08bdd00ae127c6fe8bd717b21b146bc8d63056a37ac0ba88190042050206acbdf17ba015c24f836b0c7e093a03cce4f1cae2f6c2f587a501aa206431a807880c70884031410b8c7e125a06ace3917ae2f643628d791ac6091a022c04517ba191402b8bdf031603541b4836d041d03565ef83d300ae127c144404581aa015c0228bde81ab042c0888bdf00ae2f741e9849f03160352088cabf1682197a085cbdf00ae2f741e986c081ab0cbc297841880e709fc03940ad92fa0aac5ec8aa70d662d040e789d7015a002427a89e103da0cd437086f7087e060c48f827a81973e043a440398e5e00ba014c039005102ee7af82bf0ba902ae388852a80af015c1108bda8137191431f897d00b1015e02b809b17ae19b45ec409b801a0a9c02bcbdf00c6015c0068abf12fa222c02c86450ee901ce3a481d100e6109c32281b881032e145008a4d058901ee5ef84c11015018e31f813e80af015c5eb806309b22f62031cbdb00ae21a44be8ac915962f7c5eb80631bd6243c34c87e5165e0ad404d8bd90706110c1c280d501022f740858a9f0cde0f4c286847480c701ec73c8d6307422f6c309805710d225f45a08abf1f7e2b245658ca71f022f7c5eb8bd91af21ef424786db07061acc0a3810b0ed2018c7f3863f16160664089850d05721c0c16c838901761582031c3f31e2e3c0c6b1811b0742126c1c5827709a22f5c3de848f040621b43db8bd90d8a057c031407b80f6015c5eb84d917b101ee02b8bdb17be058443480ab17b22f745c48bd715321b9c2608ac915962b3436d8383028e178c366867b0196042c36784dd015e019c19183050f761cbc017811080af2f7c5eb80570c8a18fc03d811917b22d044be82970b32257443b40639c9e358c6bc813300c50466309805700f604bc7df8bd917be2f5c31f8645168210743f987f902320fcc78b8e791e06358c08d821d1bd60e8424d838b04ee13444be8fe71f021b14359811f10da1edc3dc815f029e0a4c7a78a991142178c727894903f61d2c36a87a51af204cc72b411f82360e8424d8203026635e208ccbdd0dce2a6429b88a080f701ec5ec40ed8752025a053c5eb0cad01ee30980570c8a2f7c31f80a7025e3efc5ed8f811cf204d45eb80b11e9e046c32881491e0637f4326886d0eba0adc5ee827f1f9a393c14b8fe71af20a2c72b807b1e1622a42878f53057a2d0420e887701da282c5c9879481db35e45eb86db1c9e0a5c36282ab1ac61fcc3f2824b0f6637ac3ca835102ea2e5c5328a5d1646384c33c8813102a060a058c6db052e1b9c54c8b891402213c3ca81f30bc6081c4a48a450fe9029e5ec8bdb17be015c5eb80a717ba02ae1e984c10c5e0d2c43486170eae0f6c25d84590f620ddc0cb802f067a15742d98118814f1b6c3738a991712185c05388630bc614dc366894901621d5a053c63f0c8a228405380ab168221da058c45d1085015e076805712fa2f5c5ec80ad016103b609f80ec82273f341f98f171e06358c08d865109360e2c10184cb09a239e443687b70f7237f45eb86c51ebe3efc5ee8f4d08860a4c7278deb0756395c209807b1e1608140fa8f530e923d8c2b38113023e1bec27c8f6f1ee220442f4817481db2f647e6805707e63c5c73c8f031ac6046c30982b51bd60e8424d838b04ee13445eb86c517b635e4099820310da1edc3dc827f1fce04bc7df8f810bea0b243d28e571c9d015e309816717b6015c43480ec80af2f645eb86db052e2f743738a991712280429b884f0dd214b45b986cf176e02ac5208a4b0a6603f419a80570d4e0b640c1416797b60586434834b17be130416081970c660dcc275415f9f9a09fc234414f9f9a09fc26341139f9a09fc27681d281db2f7c1e984c10696044c07685c8825f2f7c09786450c7e25f402c4143903200840a0412f827e1dd444541198efe0b8205dc0bb17ad02263f9824a80af062c3fd8bd705562f7404486e715321a5435386cf048a0b7c485817d0e3a015a076c62301520fdc22940bb8dc2077a05bc4a1028502b614b897d0db616644ae8532811f02b404740b197b2) (ReplayFast.packedGroup 6 0x1fac3bb8446814f2f7c011818f17ba029c06680130fee018c0618925171202d41f183e708fe056c397867f0d6e2d0406e40d197be008c0c78bdd014e03345dd806310c22e2443d8891109e293456482270a6604240ad80b4819b2f7c011886b0582064c0ad80cd0cca0dcc06a40cd97be008c43d886b0582064c0ad818f17ba2e2405a40a792fa029a060c157038102fe7b88309142603043458af3017e1292061c5c90bba093a053cbdb00462f7c06180a70da60ddc1b9806301a9029e06680c3014e2f745c4861717762f7c01184c10e9a16e4566811900c61cc405a83e307ce056c3978067021200c4121839917b212a43ac86df031202bc367856d045a1eea066cbdf0582064c435802300f60c7430e40c3814e2f74011887b01a22eec3a687510e8e2b245ee8b8917be2f6449286730e02030c024867d019903465ef82c110d6064c0ad8bdf0046029c5ee8b8910f602d2066c0fd007e1b3c255809481872b243fb87010576077205ac4c10cca019c11b80a907761242053c023031e2f7a047cbd90fee2d04047866b0e7e03cc3e940238c26008a04ccb41028e1be410f402397b60884011408f97b2249422240658d661cdc13780d30ac1008e5ec808f00460fcc78b80651e06004c6fe82af0cda3594328864d099613445a0858b0f0a04bc5ed819f1f7e2eec430897d1ebe393c6bc8f81016a008c009858b011e25f45a08785025e2f6c0cc82e310360bc4053809915560e245ed861700262d0441f81370d662f7c03184df01860fa41b882490e8a04c205ac6c7032203443808b2316563f346f580cd11ee111413f868917ba3d3447c8aab016a0fc408d8293018d030e5ee8b89177621845ed8bdf00261d343a385e106ae075c5d0855501fe1b3c04986df0c46051c3fe810902b502665ee8b89107e1acc4308561088a1bfc39688e10d9a036c04c40a786160332032c58b025e2f7c253897d00262d04350824f0d8e03441b68701068a056c0614023811e25f47af80130b162f6c5a08f171bfa39e441882df050635e40968807108a15fc6f581490c9a1a24436848d03723c0c1f9819f1f7e029c0098bdf17b6162c5a0808f12fa20c416f8bd902fa1f5409b86b301ba0bc4364886b02b6161416084a300ca15dc03e866b0e6e0a3407b800102de0a241e58023096a18ea053cf4d052602b405381a91f021d240ba416f96262b2c0b741b997be2f6c364886b02b6162c5a0897d10620a0c4cc866f0785023e0478bd8836b25f45a080dd0fcd023e2c58bdb025e06e40098b410d662f7c2c5812f01ba2a9c44686f7021e25f4300819f10620b04435808f050616040c1826f0f1e03f434b84a30a0a12c40da878c83732a9c0098b4103722eec4308b891402213c3a38701084906e65ee897d088a0c2c38087d2833f2afc5a082a710620e02063c51b018d063e26083ca831315d45dd8620830f088c40b41759f9a3efc13f85670bb103462ba86c6819f27a404b40cd97b21acc2bb80cf0e6d026606880cd110d00ee7278d791bfa05d41098461013200ea0c2c7fb05c105e628d88a9082617540bc41818afe1a240bfcf5f0c9a21b43db8653015a029c20981798e9202da053cf5f0baa0e9c32788111ec61c2405340b79f9a09fc05b407f81261d3c03f40c99ebe3d3406483a682db2104419406d8b3e055c036862482cf102c2a741638e62200203bc27f1f9a22a41ba8413016e1d242eb83f300ed0586014869682a71cc40a98acd0a8e22cc2f341318b0e1542088c5d70de60eba05acd79016a04c45ec400b8222002a0afc173001505762e6800a822304442e6410b8216173209fc30f0ea60b0c33140b98e9217541d380b9027d02c62ea80b0829f0fcc04e40c78826053a058c4130e9202da053c0a700ed026e04d85bd016102de2b383b7016e031c2d0414f8baa13b43a480b70ace031c262412196821e12007c17f1c9e2f6c09085eb072e39e40078dfc827f22bc1938f6282670e2429f844a825f05f449282de823f1fcc3b8811c82370f743e487e8801b2f7c03a800c823316fc17881788223046c2748650821715fc4228684818f3f7c2a040b79fce0a92058c4d3075502b615b83aa813b1ee426a409b89a6135a040c849040501fe3d68bd680f306145ef407182c60602032c62f016d018e11a886880132aa40044057836e1232022c4bd091900360228bbb001900ee7088e1304260d9a006cbdf17ae00ec031800d00ae2f745008743008a144c4388873170a2f7452e8a4d14ca06fc151871680af011402b87f700c6003455f888a80af015c031807117b6063c31f856280af042c02b406397ae01143368bd880b70ef412083ce808b011402d80710ed22f6a02dc045007602b45eb404597b6011402b8bdf0c8a0442022c05b008a01c43b48bda808b016c022800d0076018c169805680c72f5c500874315322554040405b80762f5c5ec84d9008a00ec5eb80b117b101165ef805717ba01145ed876905a601c2022cbd917ae00ec14b8bdd00ae1acc5a0804505a6016a022c04517ae2f7402b857d0fca0dbc2fd806480b72d043c98abf10c60c6c1be859914c21e5201dcbdf168200ec006805717b21acc031804597b6185c2d6815700fe1964022886902b602a4219809d00f2095c12d87fb051e1a7402d406380c60ad203ccbdb0c2e01fc02280a90866))) (q (q (ReplayFast.packedGroup 6 0x179c017846a80870f6c30b806300fa15e40b1861d007100f65ef80230c7e0ad2016c9850f66178c1138a4d16e9009e500874717120a5c36d84d9040e040c3ca80f1148a210a005cbdf004618f431f864500262d044be8259004e002c01e803f005a010c5c48a07140a3e043b38609023a21e45988b2316562b345b186b1103a01547a68f03168209647df82b51bd60fcc78b8bd91af21c0473c807280ab00dc01f803d142e285450c830703421e9c4f389e313d2025c08780c501ea03a4075811711122f62021c013004619145ef863f0c7a009c0168f5f056a002c01e8deb168209647df83f317ba128c02a87f71cf23e040218d7880ab2f7c011863f0c8a2d0412c800b006e2f74251897d0cb6082c1838140805b2d0452b8a0b141a294c067400b804e2f7c011863f056a19145a0897d005a281c3b38b31001639e416b86828017016c781801317be008c013802d0c7a01547a68b410c8a18fc7c08a0104b23efc15a8deb07e63c5c6fe86510016069c13b84d102fd016e5ef8023004e00b45038b410c8a18fc50288790d6204244be876714020e344cc85df13b20d341288bda80ab281c5a086450c7e281443c897d0c122b3412c86370c5e128c05d86db17b100b601687f3004e1fe412587f71cf21fec7a78f8100be35e2021cf0317ba0afc7a78f171bfa15fc085868902ba09dc268851b082602dc3a485d5052621b40a18080805b2f7c01180270c8a18fc5a0841d1596015412c8bdd12fa196c105830717b6010c016405594ae294c42e824a804f2f646bc80550ff601e402d87f71cf2009c7a68f8100bd01ce6fe82af04ee13440c0405f87e63c5c5ef80230c7a18fc00982b51bd604f42bf814909a237f43448645168209647df817f0c723c0a013cbdb0c2e2f7c011806300fa034c009897d17b6185c5ef83d3013a01f42518f5f004618f431f82b50c8a2d040318deb0c6e18bc6fe856d019635e43448073159a017439a887700be11e4013834d090e02ac22840739f020fcc78b8bdf004618f431f8013056a37ac09e814909a237f4326886d057e2f6c03e83d3094619145a0825900c63efc4be809b0d3e053c20980b70e92175445b86571e06140c0398026813b028c3aa81330899026e2f58819004217ec316405597b20154011864516822f7c31f8259041625f432d805b17b6018c1e9807d060e026c01b803103de04041ea8347090e113a04dc0230c8a01e45ef863d0e8e004c31f80c31592016c5ed8b4104b20ad44be865b17b23e040218f03057e0f4c2518f5f0c2e37f41578deb1f7e0fcc78b86370c5e032c05d864d0db619b41c184cb016a21e473c85b5028a134443680af0f6e1dac04e8413016e1d242ea88b70cae03442f586891af101567a68bdf004618f400986450c7e01e43a380c315922d044be865b00b637f415782591f7e0ad46f583f31e2e3e0406b80930dce1b7c23188790ca2069c78181090c9a132c268805502fe00fc2388e7880ab2f7c011863f0c8a18f40098b4104b22f6c30b80930c460ad40318101068e22641f98f171bfa1b9c6b286510c9a0abc2318f03099613446f581a70dca3efc04a80e5090211f424180550ab235e419c83dd024e003c04d40d78d6625f431f863d16820a0c5958b230c8a1d1c0618ac917b6185c5c480630d9e0ffc39b89d90bbe2a8c07c817112ce09f41ab8889150a03fc38685e102b6042405a40d18be211840f5853480b72f7c011863d00f22e24322897d0bca016c3fc85e316ea29842cc8bd880b701e45ef802312fa004c31f8b410506016c5ec40cf90ba21e205dc0df01c2103c20681230475016e5958b23171225f45a086b300122a9c30381ed04de278c4c785b106b206d4075891f00b501e65ef80230c7a18fc15a864517b6018c5ee84a3019e1fec30b83d300fa02345ec80d101a6004c5ef80230c8a18f431f82b516822f6c5ee80cf0ff6128c1e9808d17b203447af82bf00fa1fdc73c8f4f00c637ac09e897d07e63c5c6fe80cb0c9a052443684d10a36035c3228b4104b23efc2d68293017606a403c40d780be00b4281802681a700dc018854702020f541a38487113214aa068c61712fa2d0408f86b304660a5c303834d14c227a43ca8acd1132058404b40cf97be2f742518bdb004618fc3228b4104b225f432d820b060e010c30b83d3011a2f6406886b317be008c31f8645168209644be865b04160c1c0698607006e033a069cbdf004618fc3228b4104b225f432d82b504160c1c1418b2b1646107425186370c5e1acc1198009154e1364303834d14c2292453180df01c2278c4f481ed0126048c04b854d0f7e15bc0f1843f03060d6448f80ee81a300b401b8097020a27a41a085df0a5500b67af8bdf17b62f74011863f0c8a18f40098b4104b2128c1e9808d17b20afc03e8f031e9e0ad40318dfd055e3efc4be83f31e2e009c2438f81005a39e413b84d10a36104c05b87490baa0a4c436864d019715fc6bc402d85ae19b43df85af0b55009e44e83d50e6e1cbc4f4856d005a009c04b4079819602da021cb4112fa0ad414189990bbe01f42818078808311b422480430082039a066c6910c71030e02e83c0816b218c43281470781026e78b87b71e9a195c06b809b082602dc0648748814f2cc459785e68047184c5ed8bd917be008c30b834b00c6034405384c1097e) (ReplayFast.packedGroup 6 0x10c000897d166238440de81570be218d440c8351159a08ec189855b021e022c33a86b9087a03943a780fa80ab055c000848b17b5012e0218b4104b1011e03a8bde8087010c31f8bde80872f7c02181990002084c7098e1104320b8c023806317b5011e5ed834305e20c742868040808708845ed4021801a00845ef404197be093c298881e8043008440c828517b900f630f8bde80770004401872e80732d04222402d85422f6a005cf4d1ebe02b47df841302ea22543a487a5001500a609d86d6804f00dc0fe81c2804b151c180402397be129c1c84019801a1e74000863106521832009c4b3002602b420980b9016d005e01b82170ad9004e0b284b90ca5003e28d80b08017195c064400197be008c31e863f0c8a002c1a584c1007a011c0148b4500022b34271805d10ee010c5028983000622cc2838bdb0bce0942000cbdb004a008c5ef800b00c600e45ef800b004a2f6401e80130046191431e863f008e018c30b8dfd1bd604f440c87a902ba173400d8019024e00dc01485b3168a005c7a684c1069618dc317800117be002c0128bd90c2e00f401b8029168a004c01186450c7a18fc023801717120d2c31b862f1402009c01681370c06190409180e101ca12ac24e8093042a1b3c188856d07ea0cc40cb80a9064615e2000c44f088e35e4054868900ce02040008abf15922b2c7df804b140e1b347c0826708ea04743d981090db63c0c24e8767060a3594265823d16622cac0d987e90eba015409b804105de0f440078933031a39e403b803b115d01561a586030c82085428b81c0809700f401b800b005216cc00b8bdf0046011c5c484c10c6e18bc31f80030662012c39d87d10252038407284ab0f31000602e8877083a00043fd802f04a100960128bda80970b142558474808302842e9402580522d140118bdf0c7a18fc0238017171200f400584c1069618dc317861700c622640128481097e0f8c1f3815b0e5e04240188bd9012a15b4367822d00822e243228043149a2b242f185e0808301043dd8313015e190413c828105c205ec380842907310096011864517be18fc023861700160d2c44c803d00c600a45a284c100962f7c011800b0052004c322863d0c7e011c30b8bd9168a005c02a80230c8a2f7c31e863f008e00a45a280430c6e18bc091802506250156323802c8097012c227810500d601a45038a05060a042443c402d971228043a38043159200b40048055001228045c4822f10c221942f187670d5a2cac08e84c105de1d940be891f05c2027c36780930c46019c3978475064612ac40240558a762dd452682270d9e051c3b3809302121ab459186230eca15e448f832307262012021c05d10ee010c5308478808710743ca87f9011100a6014897d008500a65ed802317be002c1a58509005218dc317861700c6153c2a4805517be008c31786370c8a18f402381230aae002c5ec8037002e2e24500802701c20394240849d0e8a024c10a877f0d9e001c13883f480ab00e4091861709820d2c22380a904e20a040338475093a044c3a2403989120f8c1f3803902b5014644f8185083900a6014897d008500a64be802880872f7c011863d008e1914566805d09ca31742718017171200f400584c1069622cc0288481097e0f9c0ad874706ba05dc3ca872f021200c45ed822f0c32025402182e10a961b3c3da828105f216aa028cacd004619144598bdb004619145ef863d008e139462e84e3159a005c01e800b09820d2c30b854b026e010c06a84470212065c2f38279050205641708861062e20b2021cacd171228044278795149a29843678479012618542f1402997b2008c5ef80290086120425f83e307ce01445ed404397be00a4005834b0982010c5ed405197be011c00b8b89001613041a586170af2058c01880410551010e30b889900dd00a6011864517be18f4023800b069618dc317802717b6185c031854f113220040918029004a1204347815a8053011c5ef80230c7a2f6c3228a010e8e009c00b8b8900ba1e545268a5d14c21b3c23c809305d2040c0718623058a0424356848109060cc41a48578804b011c5ef8bdb0146280400b8b89001613041a5864908a6089c3678051028e0ba43118109058a21fc2bc4017807a2f7c00584c1004618fc32284a307a61db41ed8029002e2d140128acd00b62f6a00bc03d0052002c5ef80230c8a18fc25184c107a61db41ed8017159a2d0401240178052005c5ef800b00862f6a014c02917be008c322863f0946002c26083d30eda01640238079159a139429e88b300aa017c340407980522f7c005805b17b501ce5988a070ecd016e293805a80532f7c0058029159a139402a8bdb0696185c2ae833c80532f7c005802917b5017e1fe83fb0cee07ba02ac00b17be008c31e8645008e2e244278bdb045e08c2014c6170a4e058a012c037094622cc20e87fb00521bb401280e7029a021c3cd404780be01545a28bdf17ba0f4c25180230c8a002c260876d011a0f6c01e853d0b1e2f6c03e857902a6019c023405f80aa2f7c5ee83d30946002c0468bdb00b70f6c1a5861700fa15e444c80670e5e011e023802f01d901565ef80230c8a2f74251800b09820f4c3b6803d00b62b34459805517b5016e5ef8bdd07a6128c005808d00862f6a02acbdd07b6128c1a5861700fa15e42ae80670e5e)) (q (ReplayFast.packedGroup 6 0x55c24e845f078e00f41af815b00ca2f7c5ed81370062000402985b3168a08841a5805d0ff6162c170862f02fa09a43bf8157004e117c1e3826306bd01962f384fd0c81016e0068bdb17be00c408c85b3063a187402980410c8a2d142dc841d159a004c02d4041801a2f6c11085850081016e0188bd900ba0d2c5ef800d17b60c74359805b02fa1cbc0f840318b7200c40328313177601743fb8bd9124a0d2c3598b4100b625f432d4065801a2eec02e87f717b22494032803716821f6c1058217018101962dc82b480c300345ef8bdb06961274254874502cd016e5ed861700b6153202fcbdb04d209b400e401380262f7a02ec13517b5016e5a087d6801700340058bda80b300345ed831d0179014e5ed8605029500865ed800d04420c7401040519f7e01443228052806b2eec126401586f214340d580348023004400a8229004101562cf80c0809b0664036400f809a003a029c04d016d01460ba804d80ea2f7a025c11100c22f7200fc2b5003d00c65ed80390019009e00680310bce07343f2816c804b02b42de8374803f2f7c026863f00960b3c16a8157177600340138bdb06b6185c0b5831d003e00340ab802505fa171c2f3404d8a2a2f6a025c76917b500a60068bdd000218c401440498c8a2eec435402d861e1fa200fc01f003600b2023c7f70241010e000883c807f00042494039800217e2015c001068500a61108bda8047000471c813b104d00860d586a480030004006401990e60d82009c3e30671002e0ab848a800b004c0058645000a00340008bdb009a1afc00c8acd0e820ad432a401997b60bb41108b4100a1004e00c8a01001a000471c8dfd02e6057c5028a07000a2f7c005862f0c6e19147c08f5f0c26000c0108deb027a1ea436b802317b60b2430b8029014a042401c87d902020c3c08a8fbf071a138c1a381b709163c0c44c8f4d0eba004c72740298c8a2d0443c40138c8a000471c80031076136c00981791cf20b5c32540238452064c08683d68043002c3228005043500665ef800d063a2f6a005c00d17be002c18e8bda8017001425f8a01001a00ac4be8a05140e008408e8b4105062cc478b80291cf2000471c8dfd02e63e043098003001625f45028a07023a2d045978282801737ac2f3813d0f521b5c022886d00463c0c59380191e9a0a4c005830f0d1235e2011cbdf0f8a008c1b4828c80572f7c3f58377000a008401483730c1a020c0068bdf063a2f6a014c02b001a2f7c15687eb097e07141f08f4d0b9212a424e8a0117be0d2c5dd8a05140e04743e78fbf06ee0dcc4c08f03189600340008e391bfa057c7c08f5f0c26000c1d98b410a8a14e410d887d0cb61ac46f580dd10560264128813d017e04dc2ab8651034e39342a48029061e045441d861109961d740bc82b309b500e66fe877c80572eec500800d000238e46fe817302be2814503811d1f023d7c30984bf000625f45a08545032214e40d18fcd15962cc408486b11f7e09fc01583c30712023a015c21b16462cac6f580190ca2069c7a686d7061e045402b8293018e3dc40598a1101ba02fa010c005140a281c0108bbb001a25f42a28acb03222cc409c821b10b200fc3958bd8804300145038a0512fa04745a082b505062cc42fe818b03b21e5a002c0050f5600244188bda801300343d584bf07de0e242e78667193e281c50280090f561ebc5ed40098ad22f644928bbb12fa2d0401c80650e022c7a002c59517be00340c38bda8007003400080050ab2384400181af0d7e2f6a001c003177619141608bda800b2f7c0018bbb001a191400482db032e1b2416f80050bee055c1098e131c220864000815b17b60bc442d8286801308845ed40059032043c002815700062eec01080031776043c3848645064a00244358bda804300840018bbb0c8a21ac5ed4021862a002600680030c8a083c306803a800b00140018645177620c45ed40058006329c00287fb111500160018bbb0c8a0b045ed4003801a2064004804b008600ac1898acd08422f7c384800500422f6c4be8b4106820c742a7861700c61534001822112fa055c00083250e5e040405385e70322011c13140038f8601cc001402b8086055c01580a712fa0d42015cbdf0056018c5ed402b82b6014c210804b00122f7c38481570092151c08083250a86133c015405380861fec5a0841c809302143118bda808f09a4170402d959a0c4c39440098002055c35f8bda800b01640108a010c6a17c40f080011922016c02c802115322a6c002808b00a6038a002c05900422a5c7098e1110a2212c0238a910482280402e86350e1200140168e131c22101402c8021152e214442580471522090454d8055140217c40f0804b00022b245658bd900120e4c5be856b0d9e2dd4233855f00fe1ecc5788049073e139a02ecb7916fa0e4c59f842f17b1016e02d843b0bfe20f45ed405b88220ee202cc0550042280431a85f103c2012c0ab804300b210e41628331129e252408386b90db2047402d80431682107202dc55b159a14a4598820c80b317fc210804b02ae000402c886f0b5a054434e871f0e1101662ff804b02ae016402d80210bfe015431a85f103c2000419880d901261fc41108bda80b7149462e852280b317fc02a8635004217c40f0800100b20cc406c80930fe208845ed4059804217fc02a8a010096) (q (ReplayFast.packedGroup 5 0xa400187f716822eec004820b1bfa011c359878b00e21c4c003800117b600345ef8017000a3e040058f4d02ae09fc7e6815f02e62eec00e8f5f1f7e00e403185e70026016436b829300ae003a001c01b002e00246f5813d1bfa05cc00187a91af21b5c344802c80132f645ed8bdf001a001c01487f716820c74023883f026e008400884df0c7e00544be8b2f096e00241278035153600641ca4021800e2eec139401d8042007c003801d113d00860148001001a2f6c5ef8007001600e450081db0c7e167c0cc8bd9003a182c3fb8aa70d661f6c26f8021000e2eec1b240218f2e013420285ff0dfd0076002800715962f6438084ae80272f6c0068bdf1042185c18e819509be167c0ab81b1033a004c1a383e311321f1c08280370dda01542c9858904221ff426185ca80231324006400797be2f6c3518bdf001a2f6c18e8617000e0bb40b581f103d2013a003c2b5002e37f400380031cf237ac09e87a9027e1a246bc4007801a00045ed800701220d3a003cbdf17b60034110831d000e004431f86a5115a066c0d680210a1a2f642c2817d05e2093c0068bdf17b60c7430b83470055001e0028017000e3d345ee80231cf200bc3228ca7008a1b5c4368165004a009c15a801c805f0014003801716823d345ee80231cf20ad402286d710da05940128259003900ae0068bdf17b6107c3a28718804f2f6c110858b111500767c08005001a2f6c5ef8fbf082601443a4804b034a0e34066401b85922f6a00bc0011c71001e78b8005801a2f7c5ed8031063a00e41a586170b7200140038bdb17be0034018831d0c2e0d2c002801d02d2187409b82210b72130402e8bd900661acc5a082b512fa055c00d87fb05c2005c393401b85de0a0c10b8b310605001e0b182b5001a2f6c2a384e30442055c39785e705c213ec02f8042800b2f6c031800d17be2f6c018831d0232088430e8041004e00143fd82e1005e0b942a3815b0056018401e400597b62f7c00685b3063a1874020802700a618bc00d822104620464024805b006e001414c812b00c2039c01e825507c6056c01d802e800b2f6c5ef800d005200040ab80050c5e006c08c82210982104401f80930bfe1b3c032800d0036189c108800717b501963f780610fa204941e6400785ca001a02dc02b17b5014e0068bdf17b600c418e861d10d601ea024c00d17be2f6c18e8b450b722b342a38049083901065ef8bdb001a16cc5a2803100020c7408c82210b72185c0aa87310ef22b342a385f309f601042f386450fca1072013cbdb17be0034018803906260c7430e85b3023208841a58617020a014c020862f00b61fec3f282e10efe) (ReplayFast.packedGroup 0 0x382a70002007c5ef8bdb03b600065ec800717b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a0000040800000000000000000a0008000001820200044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a0000040800000000000000000a0008000001820200044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a0000040800000000000000000a0008000001820200044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 45, 53, 59, 60, 87, 101, 103, 175, 182, 205, 207, 218, 230, 235, 243] 0x808400400a0000040800000000000000000a0008000001820200044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
