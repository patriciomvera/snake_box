import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac31843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba35462895)) (.fork (leaf 0xee1d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1622bc568a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434865) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15229c52889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x16e29c4b837) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f47a8ed)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da344668c5)) (.fork (leaf 0xea1b432845) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x19222424809)) (.fork (leaf 0x10e1b1) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61ac3182b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ce394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0xca18c22825) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a631461883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x102139) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b857)) (.fork (leaf 0xf61dc39863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c457891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c437869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc53837) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842e851) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de3ac578ab)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf21642b819) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x102131) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1942682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19231c62889)) (.fork (leaf 0xda1a432863) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x109151) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d459895) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc56831) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x102169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b616c2984b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c698c3)) (.fork (leaf 0x108a0f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca19422825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61ac2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d454839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x108159) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10d197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c434851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a432829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619431843) (leaf 0x120890))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3345686d)) (.fork (leaf 0x13e25c4781f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x79072)) (.fork (leaf 0x1622bc56891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0x10116f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023f4768bd)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0x1ca1d432845) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e434839) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644a889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45a839) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c718c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1ca19431825) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c457891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3783f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742d84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16626c49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c437831) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3346284d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1151dd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da39462865)) (.fork (leaf 0x19e2444788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234466851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0xd219431825) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x10c16f) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x420740c815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61742d84b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12a824))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5588f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x106a0b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1322240c809)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e639c728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a432849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da39471865)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a25449815) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x73066)) (.fork (leaf 0x1822c4578ad) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a432849) (leaf 0x12589a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2d84b) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635469853)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0xea19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e434859) (leaf 0x132834))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431845) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2d452895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc39853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c457831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0xf61bc35863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3785f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625c49883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c437851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3346288d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1151c5)) (.fork (leaf 0x10218428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x11e23445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc5a8b3)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x106131) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e2444788b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b44682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0xd219431845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xba1542681d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4578a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13625449883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x10a16f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e29c4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2d459833) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d236464889)) (.fork (leaf 0xea1a432825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac738af)) (.fork (leaf 0x1662ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c728e3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021c434831) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21c434865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc53837) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619431823) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac5686d)) (.fork (leaf 0x14227c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3284d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ce33c63847)) (.fork (leaf 0x105163) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x15a29416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8bd)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635469893)) (.fork (leaf 0x10616f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d432825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d459893) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45582b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b234464889)) (.fork (leaf 0xea1b434865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d638c5586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc31833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61bc3582b) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc21742d81d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021c436869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc59837) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2cc51833) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642a849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431825) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc54831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1722c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da374668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec578ab)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12223c46889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219422825) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43b869) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x15222414809)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61ac3184b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ce394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4d81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5c18045278d721a72291c73d17ca1cda290c647166e040c28ec13102660c1228dcaf715ce15d2289c5970ad913fe48a8919060513d62b684ed87420e7c18042bd9682251415e894889d32cdc225807f01f5138659b844b010a03ea26bc399072e0c021e9c91307a50dc61b583710609134e7ee8fec87670ecc71944cf876638c2252c3b31c5d128e1d98e2c89330ecc71541198232351a249c1191a89122e08c8d4288eb04646a04473823234fa1b3c3671a7111c61b38d3688df0d9c69a443d86ce34ca21ac3671a610da61b48d1a88630da468c442986d2345a20ec3691a2910661b48d12882f0edc65e4413876e32ea207c3b71971102e1db8cb6880b0dd464d43818702322a201c38119110ea61d48c7c87730ea463d436d98da0ee41b68c5e87cb0ee462d43df966221c21eec88514510f5e04e846502450f5649583d3937a264a1e7c73d17aa1cea1e6c67310290f2e359873a8103020418043bd865a1904490863a877739144438e468767389c0008e2886fb1f4c3ea87d70fb20c1c485890f16a100ae091802b02510dde03f807a80b32cfc19b8059067d0dbe54c8a3286d3343c1978d1086cf34b4697835f8d7e2d0a1aecd1d170e347a0c4cd49033e352a08ccd3b068e34f2084c10919cd002e0058cf719ce062400583b5076e33dc08c8cad197a333c0058cf919ae33820c4ccc116fe330a08ccce719462dd4652400b877604641db8cbf076a32c41d98ca1070232440c4835f06ce0da41b7835d00163fac7f48c208017002c617435d86ba30f21b7c377188d0da61b78c5486cf0da4632435f86be31d20c4c37d190504661db83b506ea0e041d48cd319aa33046618cbd195a32bc6518c9d191631f408c836d06ce317462f8c59189a0624625411998da046463343bb99ae33921dcc3b918920c2462543b986ce31321dbccb3068a32d21dac3750766327a1bac3b5076e0dd41b6836718de31c46348c5d18be3164626818718950ede1d48c7e876b0e0464643b387660ea41be8c8087670e0464743a998ee000c63c4381990a0cb4643437d86be0dd4639435f86d20d7c631436986de0da4629436f86ee0dbc622437786ee0df47f48fe7183d0df60058c2c86ef0d7461d437586be0db4630435f86d20d7c628436986de0da4621436f86de0dd47f38fe518390dd60058c2a86df0d7461c436d86be0d9c627435f86d20d7c620436986d20db47f28fe318350db60058c2886d30d7461b436786be30fc1b383691fc23f7c60b4369801630921b3c35d18650d7e1af83671fc63f8460c43678016309a1afcc3506bb2ccc618400b965e308a004c009179a002a1adc0091796002a1abc0091792002a1a9c009178e002a1a4c009177e002a003c0091746002a002c00516c2001a1a3c00516be001a1a2c00516ba001a001c00516b6001a000c00116b2000a197c00116ae000a196c00116aa000a184c00116a6000a183cb3516622d32182cb33165e2d2a181cb31166a2d22180cb2f16662d1a17fc00b165a002217ecb2900150bee591800a85f32c8400542f79636002a17acab500150bce559800a85e3275c00542ef93aa002a176c9d300150b1644d80068587226400342c1912e001a15fc895000d0af644980068577224400342b9911e001a15bc88d000d0ad644580068567222400342b190aa000a157c84f00050ab6426800a8557212400542a98da6001a136c6d1000d09ae367800684c31b3400342538d96001a128c6c9000d093e363800684831b0c003423b8d82001a11cc69b000508d63498002845b1a4400142298cce001a113c665000d0896331800683f3198400341f78cbe001a0f3c65d000d078e32d800683c318e400141df8c6a000a0eec62f0005076e315800283a718a400341d18c4e001a0dfc625000d06f631180068377188400341b98c3e001a0dbc5fd000506ce2fd8002836317e4001418b8bee000a0c4c5f50005061e2f98002830b001c2f880048307001c2f780048303001c2f6800482ff001c2f5800482fb001c2f4800482f7001c2f3800482f3000c2f2800082ef000c2f0800082eb000c2ef800082e7000c2ee800082d7000c2ed800082bb1754004415b8b9e00220acc5a50011055e2d0800882ab167c00441538a7600220a8c5390011053e29b8008829b14d4004414b8a6600220a4c531001105162388008828711bc00441418612001209fc307000904f6182800482770c0c002411786020012088c2ff000903de17e800481db0bec00240e385f20012069c2c5000102ce161800081630b0400040af857e0002056c2bd000102ae15d800081530adc00440a7855a0022052c2ab0011028e0c380048143060c002408982fe0012043c17b000902060ad800080f30564000407782ae0002039c153000101c60a7800080df02cc002406d81620012035c0af000901a6056800480cf02ac002406581520012031c0a700090186050800480bf01cc002405d80e2001202dc06f00090166036800480af01ac002404b80ce0012016c065000900ae0318004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xbd4472483f9d2e0dcc74c48399b9e1f6c6e848379dd225ac7754111967e0cdc088833890271d5c1018307000a0c12408ce0d0542382a407cddd1bbe373c6e88dc3173e36ea406ce9711ea3a623e2c7c5167514fe276853f07d10cee19d8b3e81f32cdc07d8b7901f1202e5548b4290132cfc3ffc33f16ca0cea3fec2db16811fee4dc89928f1714dc3c583068fef03542e3827a8feb2b8456f8b508fe72a8452c47f192ce258c5a847ef966e040c5b280fe8fd7160c25647e58a32064c27847e38c0a22fa3f0c6e10dd20c0a3efc28104e11f7614082710f9f086c10c83008f8713dc10281c488271af439944058df61bf418143f988ee13ec25643b7861217fa1dac6f50dda0c0a1bacb3f14de231a1b4cb390f462f843cf436796722b94352879a86bb2cec35a87d50f910466490891d060504260938b730259041e1fc83f5169d03764cb8c051325002e1ae87c302320d9c1c08d2b06d2104c202800b06ea0ed41db8d0b19f634346608cd7020e330467d8c9301ba2cda083cc9b195e04246608cfb020e328a084ccbd195632ec6688ce1021233ca202c4051996335c66f441399ae104c6708cf5001634323e1c1891aa90d766b38d650f860d746ab47c38702349c2388493086306246a9438188621f0c2078cf50702104c67147c39a12103c6778ce71a0e33f45c18cfa881f0e0466b8cde87530db4663438186da1014666436d881e1f0c3e7838107521f041b647cf8f7232623e1c7a919511f06633861d18d1001e70c80071c351efe72980051ca91ef678f84691e3917ee7c1850b1f0916162fd8fad0b0a3eaa2fdc5fb16891eee7e6835b1f9d105e7ea80091fad104e2028cd1082e1ea41da8cac880b104c3dd87b908091eee3d48caa8f73324c59c8c95010a2cda1ddc3bb168508c61188b3a8f6f2ce457286ab0f351ed659d86bd105a1f323d8cb450bce1eb62db8ad08f53328c04f8ca48f333a447528ea71d2e3a647458bb51d0516f659d86bd105a16f23cbcb4515b22b6c49985e68f2b0c1c3c9c34506091e3e5a28ae50ed22b623c6c2e906420b1a3c5c869118d1e262c28abf0aed1e1e3eb87d50a6d1e0e4808b508f03238447486110eb60c1c47c8b508c8719043218b371682160c21d82d307811d6e47b875a8ebb1e8459c44bb9ec612ec7b2475b91fa0c1a3aaca6f14bd0e0e1c188f5167d1d4655088e110fe1d362cf83028e971cdc12081d3060d1cf64a18b408e5f1e6459c42418e66090439b472d870a0dec1824727812a0c12391cb4515a2301c56c471f94b62fc453145738ae62d1238ccb45160e2b42076c3e901da0fba128c19d0a06071211dc23b04a21cd238bcb3f067e016425a84ad027e0284182471581c60c12389c4fd08f212b2388c0c1018a0c02387c48309020c02385c37106711c26138827b17422052382c94516811c062c184770af11bfe53b8a7b05b60cda379caa70e651b9e7b18a3f1ec91b4e4bc897f060d142e2858a79167d1b4614e818f0ac11b3e38681c7171a070230fc38f0c3d1b364dc89c316a11b2e002851c849b373c1268dd08b6f24d42db403180622cda364c93313291b1e7d9859b1f6917ee7d58fad0bf62ba45a046c58d7a2d0a361ca41148e2d42360cd811b2d1afe4e2899e8d5b192c3e54235846a2cea351c94d16811a6e4428aa711c11a6659d883b0c9e1e0c2f644c189822d3a34bca2d180228c234ac29d02591a4e351869c8d233e541a98f968d1b2e64138468b853204b22e8c1f90ba11a064418a288cff11dc2bb43fd9dd20ff4775467b9ec63d945268a4f060d199e151812c8ccb0c1c331c869129917662ec8b3a8cc32284475465f96e2049a32ec6dd14bd17665a186bd0bb1196e75d8ed08c8f3ca41a48f2a8c7f2a8453246319f6e18c231cc29d024d18de3e78b3a8c6b11dc2b74633968621fc31345f38be63f02318c5f31f7d18263048b408c5f28e451b8b508c5b1b5c35c85a28c572c0c57c8b508c5320ec41988450bc62cea313ca2f1685087659d821d167218963ea87ce8c472c0c41c8b2a8c432d0c51745ed8bda2cea30fc5830ae1183e3b6869c8bd72c4c2f54609878a2ea41e345fd8e861d1c5a845fb9f56162c7d645f991d22f5447345f7917e2cfa2fac96f16a117ce7dd83571f7917c635e8a288bdf229447145ed961217ae35e87c48bd31aec5a145e78f061e0418145e5968628a4584809d167508d611a822d0f9d178e108826e8bc31b7453245df938a265a2eec73317d21cd22edc8ef11e22d422eccb3b16862c2455387c50f061e04181887f145117564438b428ba712c45d484b28ba30b1418342439b9e090c6e8452f8a5e2d022e7c92b137a26722decb3b0efe2c243e245b792660c0a2d8ca770dba2a8452e45a986ae16a22d3c57116891696189830d060102160428647168114a618e85288b470cbc3ba86a10d3916865738ad28b3f1ae4399459582ce157a2b3c32f0d421b8434e4563865e084410e8b3b0d761a722b0c279173a09ca2afc3fb07ee0c122adc00915462c0c5954553968a2b7c57c853a8a8f2ce447788f10f361e8c5708adf16a21f8c3f085368a8b238c60088e68a7b2b9c57583c08a772b645a24539968a2fdc56d453791e623b41834535936e26fc5a8452d92ca14b2299c9a713422d42298c3a5074e0c02297c2bd129214b64b483068a53) (ReplayFast.packedGroup 6 0x38f21ddc3bb1ce9100e3ad84030f76380a3adc7150f7237b238ac6910f52375a348c60f0f063702307c60f0f0236aa307c4730eb636622fdc00110fe23a4450885a88e710d42398d82886b062421a8d6e86ef0cb400984d706ed062620c81891ab900be007800d0612013c2d2802e80f70cb4060807f041e01ea1bdc38511f624141bd87948b971d3c0fd88128b3b1bac19786b90d4a183a1adc82106b626bc5418af3164d13264e8887288db2c7c3b0438988da0e22243c59d090d0f262e584c88413172c104436d86da33ac1e487151a0510661b684190d2233b22c2c5fb0b09253e4a7858493b73d847b949d99ebe3dca4ebcf611ee127567af8f7093a73cfc7a749cd9e7e3d324e4cf0d099d26de7738efc936b3b9477e49b39dce3bea4c4cee51df5260e75d8ed292fb3a4c754497b9d2a3aa24bbce951d5525d62458e7e876737dc1d949739bf20eca4b8cdcd1bc125be6e58de092d737346f149679b3e36d24b2cda11b6d002e0058d8e92c7002c6c6436d92c60db46644963998a337220bcfc5082d124e7e1841688e33f147e444319f863f221c0c3811aed0f961c08d7480170e040058d7887530f946af438192c610c4249847107520e04694496387ca358a4aac3e51ac1105e7e384168be73ee42f945859f4e1612428cfa310a117ee7c085fa929f3dfc2fd44f59efa13d23decf7b09e9133e78d84ce894b3c6425246479e2e191c3de8f228c8f191c797494d9dda252e76b89499d86251e75889459d36204674287c1877639c2245ce43091511d6720847488df38fc23747bf9c7610f21ddc0070f821efc71c83bb1c911efe3df8e568f83398473143b39c120eca20ece070839102e702840a8933380420140078f7612640038dff1022383a003c0071c391eee6f487b99ba61ea66de87839b4e1e066ca875b9afe11ce6b584358312356220ccd010791062638a818908e610d46908cff083106260c48d4c8e2b33a4348ccc519b10ee662c83b889a7315c1dc441789a6105c3dd8fd2882f105c7ed44d389a61a443dd8fd08d23105c7ec45fb8d223e4c2fd8f8a8d231a447ce44f589ea3e442fd8f8889eb1a447cd44cf899e1ef479344cf8c8e3cca252c4a50f7a3c92252c6471e61128e25187bd1e41128e3238f2c8917122c25183bb1ca1128e3df8e5e89173984735447588ea122c1dd8e4e89171efc72e44759cc239a2237c46f08ea0eec72644758f7e396a237ce611ccd10f621e846f0776392a237c7bf1cb110f67308e6487670ecc21e88111c2d10f60038e24883b133c20e88111c2910760038e228817129420588111c25102e0038e208807128c20188111c21100e0038e1e87cb0f9424583a91a4a11ba1f2c1891aa10f261e48475087a107469143c98312353a1dcc40b0f521ee420183b907ca1f0219fc041166d0cd635287750d390b1e7898f11058e3c442268f12858f26a45a040fd8fa61f5c3ec87d50f0221e4183861111c61d6c3c1405980022cfc19f80590e2a0b1a07dcb3f166e00fc07e80fb066a2db439640b381662d0405580d30792165425641a5968a165c27a415f865e06940b8815e9287000443f885a927706743ef47fd95ca2bac57387fd09691e36000878c8c870e9432146f3865a02dc04b807a8cff013430e86f28c3f2d142c1867e8aef2d141c785830c3e2e742bb491b8c3e2d12349c32f0d25188e1a4897313b10dbe196807f072201ea028c04d00a22a8439940098012188a10ec21104390bae5a182eb06dd244618c83d487472d141d18512921f2d145728ad28a4f0cbc293490d8cea1dbc1de490b87e62dcc1f64907932a2f744ce47a384e22e3c13a47a196721e8c5eb87a08ae32d142bb8b9d0ae1197e32f812a816b0d1405a45758aea2d122b6c56d1689240e2bb8b448f9b1f3459d47c98f922cea3cfc79f16711e763ce8b388f971f2c59d47c78f8e2cea1e0c3c116812406000885a91ff28ac5a148fd94662d0a473ca2d16850d5e1ab8b1c91bb28a45a148db94622d0a2e6c35b0b9903fe07f8b368cd30d1433448d192962d02466c9471681156e4e1855a918f00041634657813e2cd432b48c592922d02461c34913b123064638b3e917f231459f48bd865e057a1dfc3bf16810f0e1e18b40878b0f145a048bb87922d021e3c3c716811b561a386d4916b0cb403d410382062cda459c0fb166d22c607e8b368203040459b4337866e2cfa44ec309005d226e19a8b3e861700141854075800601d234ec32f0d3908de11b8b3a846708cc59d4899867e2cfa19ec33d167d0ce619c8b3e912f22fc59f489586b62c9a449c8c3167d224656a8b44911f2b645a2488d80122caa445cad116891e6e3cd8b3891132b6c5a2477795ae2d1231dcad3168915be2b78b4488530cb431d440f865e1ddc108869d0d6e2cea1d4c4290752341467e8cfb02722cda1d4c40f166e335c66d83a9198202fc6614881853209ea438c321064e0c02435cb4516121dfc39148618546013409147499af61d246be485988f60c022ebc0090b7e175a2ffc3090c3217fa1e5c7410795215e4b9897b16a1215602e830490a72a6c52c47c18f8231aa2c2c5851f6121462c28fae881f103c67847b98f72325a3d4c7a9194d213e59f803d00be0ce2426cb3b013a0a8c118484b96721914423484991822cfa423cb390fae1e7a422ca8d14c6))) (q (q (ReplayFast.packedGroup 6 0x309605d819b17fd212659f86050fc60aec4244c23968a2c2429d4bef938a2fba610c43b13cd307e59b80c5050200cc4594c1d8e92355a60dc19b17e901165a0864512fe1cf2018c0450062227260cc1f3088a113c5a749fd83da27f260bc44d0876241a56ac0bb15a92b064798ac0982b2e1c529830498272c2456e4c118ce218541db485d90ba21d44804c0f99fa04e467d42b98572236a606c43b0865301e06580c913293006336867106052bae59d8b290d7a2bac1da456786061aec2b34ab7956e2cea5ffc04f17eb00cc44e4bf1967e242453488c097df2a8430d83b514712efe59d8b4316122a6435a8bbf11b528a659c87d514511d7659c87d50d521d725f5ca770bc12fa64428a3497c32a8430d88e084a71e6c129879e97bf00dc44e4bdd813601ea047c87f060501f6047807c85730ae446e4bdb8b1a2f562bd857897a30a040ce8272979b028c18247418e821ac41e74b27967e14dc5934bc997922cea5e5cfb516122d0a5e4cb0915052c9659288c0950b2cfc4798a84811b023403e4bc780fe1bca5dfc2a90f992ee63a0830697633d744ed8ad917533dbc7a88f56974f0c6c18a8b4a90bf217c48045a98b0e16a25d2cb390fae19145c64ba38b1217325d0cec9171f3b747794b8d96721e745ef879e8d5b2cec29b87870d590db666b836c89a7020c4f443b989a601041dc4b8b9cee3a2a5c4c18f16e92e1e5a0808307f618225c1cd7b03ea35f25bfcee9081a3baa5bac30513d200e40e54b7391e62b0a5b8c6b311b609b439d4b6d9e8a3d5a5b5c431092506ee20986bd03752d966bd87571af92d866d28dac84d72cec358873b04d618da443c88707e52d7e59d86b10f9a09ac39d4b5d8066072a5adc1f7060d2d664798aba96af117c5aac12b01da14720f1c1e30c6d1b4e77486d31dd5078e0fc81e31189089e35182270e092d4e4318900969b0c9418f830096970834107830096930a441394b4791c62ffc4724a85967e181c5428892967b0a040c78272966b35ec3a78d7c966738d41708e3696630b4c1804b2f9e2226c47894b2d9c6a0b7c71b4b2b8a3a22c2594c6bd1536104c0ddc1bb0e752c5e3e98b16964f0c1c3c58869164b2f3c45f4a8396761f545414375967e21b41ba4b238c2e1512590c64106052c7e58a8b42963b1a741814b1b84c21d7258cc29d02452c5e3ec8b50960b3b8477b407d80fa22d23a5c17f02f606f43a54afd80a627fa57dc2990bc52bde0a48b4e90ef14dc183887711d12bae32987c495d32a6c2094adb910a2a644744ad9929e1ef42f98851086218c42494ad7953e223256ac2810da12b4e1088b3b0cca2f6410e4acf8fae0c1a566c325063e1f3a565ca770dba2a6c52e46d78dae1b6c1814ac59b5a370a561cab917fe2b0255dcb3f0c0e2aea560c6131542239255dca77112721245fe88929573184c55088e2956f1f5c32687ca912f09bc5c682748c07180c1db466596761ac43ea87cc849f0aa412787cc83a3225c0e888c08a5f2d04297852d0c8a199255ac52d060e21a4468421d8422087459d4ab389fa1f92287c50f09e12ac637c87de843b1ac410e4aa981aa0a64091458b95ee162c5a042258f3608943ae464b8c962cea54ec56d0b2e2cea063c0c3018e0c0254ac81b146e2052405c80b0a322382546ca8d14ce298a549cb3f0a0600fc19b4a898606291c1db4a87842e08544ef4a838d6a1f32540ca9d111928661088a1894fb2a345348a6294f7206c53cc6d91029295e2c18a12839707145c281ca94a72d0416c83f7117529465538412948f1bbc3758302948706641804a3b88be02f421946978d2e2d0a51cc8e111c60ad43a54a378dc61b7c1814a338c0a0eda518c6f115422962517c339174e0cf24e8cb410c822bd44e846938dbe1a4a4e8cb4110da2742312cb3b0d6a1892516c3070a6e21e44744a2b8f0e14dc514c6a90f39288e43289009443206c37288148f171e2c59f464b8c961f5c50fc63717ce1f2a50ec8631285286e2c585830eed286606489e2942f165c2cd888a942b28ec51e83069427162c31d4a0f8dca29c45324a0590ce250a42cc47910b113265a183df96122cea16ecb41167e0b7454383df09922a22500c2cf118d27fe01980c7032222724fec167039127ee40a8211105e2cea4fccb450b2e15b44fbc217042a0c024facb3f006e27924f9c2d3118d27c60f681f10abd27be168830102ca11fc10a89ed82e222f24f5c1c11716070a4f4c1ed03e20c124f3c0d508be10ca4f2cb3f05b6142419b49e3852e0a040c7827a807b00f40f881c6835700d40d5889c93c319ac21449b188a226c45a049df86520cac18049ad8ed22ce243ec87d120111364d689a9089a2d024d6c9ad167d21be15888dc85bf0b7c4378b3e93bb3bdc77c83fd1dba3afc76449d19682269438249af966e040c5b788b0929b020c07f494b9e863d624a4cf431ea9128e79c8f150945251e7778f00928b3b1476f48739d8a3b6242dce9d1d6520867398e868f7f39cc746449989321efa409cdd51bd520466ea8df08f83183c6df47bb9b5236fa3dccda91b8911ce2398d96831306246b947a99ab635ca3cac1891ad91e0e6ad8d6c8f031d844a68f028ec31d844a58ef08ec310f44a48eda887b10f44a38ec6887b100c4a28eb488070eec4088e9e8777001c3e08e88800f0eec201843d000e) (ReplayFast.packedGroup 6 0x34ae35b8d2881b7036c1804d298d4a1a72693c2b9060d349648a88831a011d163a287389a4721ec59483069a432b9c65ac7691969347e68b83029a3b11f423f830097e72ce45f9879a99bb190466e4d1b88c210ca68cc29901aa11840944d1782ee05cc3b28566819b03340688300817f02fc59b4b6782522d9c09542c7858e273268ac0b903222fd2689c6e71685344621a8c5f0d822e0c6b44b6982522da40964d0f9532283a686cef31a173174782864697731d145dc477d8efa1dec1814cf5938a264a577ccf7132a269467a489595de2252684c88507d5341e33d8b429a0b0d847414d039d2e0e0c74c4d0190ce240267fce991d2e0dfc67ec80d167d2ed674b8bb51d3133ee7a28c32928f251c2514cf7924633da67cc0dd19ef0e3c5a04cf5871e2d022bacb450ade2eec2ba4cf3938a186c4714cf18df62962677c7cb17c61f222c5c58b167133b614c812887bb2a641ee4ceb832e066c180410182022cda674ca9b19cb0ed452c4bf397e61cba09ec13d0609338e59d8db9107233866e18dd881af330406b8cc288332cdc66b8418849b269459f4243849a090c5a745eb8bd62cea66fc929125a0c0a66ec92d0ca610a266dcb37017604544d74cd9835e003418e80351999335601a833699a319cc668480f9bbe203c6dc8dc28e030e3c2cb870096f709dc5bd826e99a7285446d4cd1925627044c949f385d20e344f94c39923e30e2667c2cf06813336180871111391b6e36d85fe998b03346624bcb8ed22b42260cbcb0d8e2cea25dcf631eca12ec2604ccb9b9e1fa46e84cc985020712663cb3f09f61c2a662c099116932fe05b80b906011ffe2618b43060a29343ff4cbd95ce32c2427c111109e0c1240fcc5b1e91066640d881f033232a253fc81d14fe225265dc6770cea0c0a65ccb4105b22dba5bcc12316f2049265bc44d134a0f1265acb0b15b932ce2ea890a97570fbc5d583ec96df2d0445d8b6f0785221e441888699632d0416d8b41089622ea657c82f0f8932b6226899497cb2d0c47e8be511cd32ae024865e810b021459b4ca98a063282653c77115ce2b72652c77f16122b72651c003080e0c12650c03f03851c2e59f83110e150b7e43182df07f22cfa2dec09f013a16f23ffc003060d045e08b813d0ffd327e59f82db0e2d3276441890099372b9456e46798cf2323c0804c99967e112c5494c97889631c20fec1fd0402041a64aca9b17d5132653b8a6482bf01c40af84c899270a843e647b78f6e2ce2648cb0715b9323e0998b36991b05a40e34c8b9036207c0e247b78ee21eda644c6770b6d321e640802b190b03b418242c19d063a84751880d1cde20820e8c8c103a20b0418342138ed6084c59d4c839612222a640c131012604a2032c8b300ca22c263fc5c901922f4263ec4f30a1d31ee5a282110a2531e61c580c908b6303263bcd7b1afa07ec101830498eb119404e83e898e70b6c29e4c71967e0b6c27d833698df070c04481c48f2f2d14584879698db04d409b8b4e98d705041824c69906629ea1b7c09b06dd18d65a285830c69319e0cd81c295a32d145848ad0976310ec228899c8833303c20c4baf8cde1b8c30b8a32811f2a9c2cf808f11c10cf659f889b175e0cf21dfcb41077e2edc1e04b33938a19cc4c94ad9889a11a420d899c8f2b0d1c183447396662ec21dccc2f1ad22cdc1dc8cd70f2a1b0460e847293932ccc56c42c7858e2722251cf37058e128a323c2c70c8d2556617895489332cb424c4007985e2cb459780071d1911be596846e8e2b30bc59787151be111d6596847492eb2cb44ba43e5985e0f921d4cc2f075106265978c2f03110e06617838098cb002c6d08db4887b2cbc5968c2f087a3b621ddcc2f165a2cbc1dd47c1985e2cbc3e04691985e2cbc3484403965e30bc59684031d65318e5978c2f0f291d6e6178b2f0eb531865978c2f0e2a37aa62fcc2f165e11ca21acc2f165e10d220ccc2f165e10621b6cc2f165e0db2307cc2f165e183c6e249678016259a4b2c00b12c9253e599894e8b0b2ccc2c244f5966613d23decb330f79274e79b89d2939b3cdc4e644a5858e1292267c2c71e1e133a62ecf371e75316e79b8f3c85c30b7c1708b408cdb2cdc09980390205069e33689351325015e0e180570391068e0d181a706012e0613b8b8104f131660d681af0601315e37c87f298ab203c6d18dac94cf299c5368b508fd31fb43f4830698a72d0c1838a1510f2189a628c4650252049c04c804f0601313e140819d0385313641986f1102904060808b6301fd2ff643f8b52918b23345fe88c4989702f40944c4996820e2c2af8608988f3a5c1bd8e988813186c55388e0880310042048b4e988b2a6c5a14085810a2ce218ac31506360c02621cb450efe2c2c4454c4196762c2435e87cc97432d0476083fd174130fe14c80bb04e930f6140819d04f130ee4de899e987326944ca4c378ed21dc459d8213052e09e261ac83f1d1639b473b4c3396663d745d489db0b0a1ef4616c5f310a218c46164c318f8e2fcc3e2476b8ed62ce251fca3f1685284e5378a6292c7206c59c45498a92284a005cc2f12c6002c5c18d6880170f940054c2f9a3a05a468f4b3395423e32597c3b9166d2cb65968b3316810b1e59b82c7165e2cfa616cfcb082d2ad655a8b40985719b4614c64f0851309e05d829d1679)) (q (ReplayFast.packedGroup 6 0x222459d859b0532027467680870056067c11b842b00d5009615782e10a162d0459f84390716117c06a89331686118429c8b3b0b360a6404e8ba7155200ac1f783370abe00946b2808680d701ac64248479266250c5a14253908e094a5e5c16509590f7e1b58a310e3e2a845f68c5707be29624c2c61d009e2392034c3c100d222ea4b9c74f0e69129662d84a5185e2cb459787611e0d102e62d840a8917316c245449998b6126220ecc5b0839198662d89728767316c1d943bb98b60eea201cc5b0805179630e88e488c32d0c5848d5a87bf03542858933166e0a041ef898f130a2d0c5fe8b41195a382459c846116822cdc14082131aca295c0198a53165511863ef8b810b8e0a645e543df92662a845a1887f0bf61984230861d0e42179446e8aa907bd358e59d8b0b0ed2222a595cb3718de2caa1b5c61b138a1c7c2858aa117da05e462b893302ea2cdc1408e31199231bc6b18b430cc238a459f843f06d5358e0648d6286d72cfc59b82810a162a8470f88b100ca016c18282d706d538c659b861b138a24cc550803f167e19845a14e2f97ee22221b5cb37167e00fc1b54e2d84261f3c2d08b389c572d04182855f05aa0f1a17ac2f505bb0aec16e436b913603ec1b58cf28f2b1e541824ba7885a2e9c1374e29928621fc17088eb114203ea330c94310fe1982713c17719c938961c68e2385ca231a710caa1076a299270fc44d120e2cdc48f844b1681387654c8a629c37216427d84f09c330fbc1f684690baa23a2239cf51168631747ad847313b63d144e48f410dce3db2269c29704dd0f1645d83c505aa134a70bc9c51471080e01c8203199138562c085cc8b4f13b42d34e13966e00e44d74ce595423392708c39312462d02707c3f300c60fa2706c5b7065e27ca705c5450c2628b2448cb4515ce245c4484e0987160e4c4ca45a1968a247c2d04e0780aa2c62702cb451256222a701c03f189d38064e28673134a265a6ffc8371da92d866ee880f10722d822f4c5970bd22cea6fec055021137ee139868d1925181e59f85370f16181c44947458c261d126fccb3b04d62f645af4df7967620b43be83030d6e18da6f8c61b106609026f6ce97120a3a626f5cddb1b461eea6f4c61911c137964d2899c9bc73da47b586e71e8225226cbcf631eca293c6cb4de182d212b26efc0850f39375e22689a51525375633b83d49ba71dc4634408796760a6411b80870461373607780f3066d372e1fc84fb0143028425a4dc58c2a35526e0c299046136fe0488b68951f29a45478a649b7b1dd43bc83029587205c41288148e971d2c5614db58d761a726d5c675080936a63b48c129b4f2d146ac888a9b43162c2c1888e9b13066c01747d996762bfc3ec87c898b737f41458dfa8703316c1c08b971ae10e061c08d88972f35ec6be8b971ad136667578ead0726248c5a04d979ec61ffc7b2423995322d0a0efc1df04720c0a2a1c58b0a86223a656c43b195936562198441086e2d3a6c7cb3f09f60b4419b4d8d953629bc5324d8b83422ac26c1cb37089600fc07c495f997e0032337c09f0baa257c23283e88cd719ac33783029b0307cc0f78b4e97db298c5f68a589aff17240d4827a9af3355c3d48d851b0e2e0c6b487829aef0324140868d8d1a09ca6bac83d138635ce587888c9adf2c243b48ae515b9094e12983069adb2c5446e4d6b90c6046448044f789ee143a6b3cb3b16121da45418acf0f99359600087cf16962d145e5cbcb167514e629c888a9ac702fc2db89929ac30ed43994d5f8c3635526aecef31dea20dc76a887292db2a842f045f592da17d26adcb430d7a2a6c46e4d598726247c5a04d559076104a5cfcf6909e92df649589c1132525c6750883f058109de1388b7d04ed25ae4b8896b1b9e37446e38dbb173e36e26a9c5c50e1e15b26a8cd1d0b0615c26a7c3930716264a5fdc9a5123e267a4e9c211187d27365a2863b17f62222267c4cf13a511be26789cc8817102c23743e587ca362262dc3811b15274e62d89d298bb316c7a54781894a3bbc783448b89462cb45978c2f0f0111d623a8b2d09163a024fdc4751cf9191e23a8e7a894b191c62e40db9e16129206cc0d901b50a2e1458b36819732ec065829d04e51dce3b986e5103627ea6a6c17502d633a2690ca9b17d51dae5a2876b190527ce438830110b227ca610c38b18412dc65b88b4295a7084c5694cbd90fe18cc5f388fc9963247c6534bff922e34821eec3dd16850b7e2c58cb082bf219c16f411b8b1632f203bc07702bd043e08d8025021e26ba558c0b917fd2a763788ab09433171c50c4a1d8ee22d143b98763153927863b7864113c10dde48e8a1c83570c740d5400d801a0dda68bc1791a2d34560268d14822f045c59f4d4b91f61cb448287948db7181436d47ff898a1ffa6a4c479071a0b4c3c648c5918a2d0260dc0c51835351e3b3863d0c9210a2449c893167d35163b686a10dbe1a72517ca2f167d281648e8a04833f084c0cf880304dd1ea64aa87a8929b253459b4d43812204a266ec76719b935061508299186330c459d4d3f960e2222092c12b16fa049269ecae70eed34ee0a58b4e9a731dc431d4d37918e0c0269acb450e1e15ba699cb450b8a15ba698c70f118d34be78484a49a5b186c399405380a62272515c303076a1adc3b28d2886eb2ce41ba8af51455) (ReplayFast.packedGroup 6 0x290e5a2839d0b2e178e5a285e30ad926c64d88b3e930f016c18249818b8e222237bc81f1eb51b5e5a28597123515962258cd48317062c5a2856504262d0c54d82b90d7a0d7c2cb871c8cbb29dc32e45ef8de2214a01dc44b00750fe616d83f888a3068452142c39026126204dc2db058501ee04d839100f5062e0c588890bdd0b0e2c184b483170b0c2b28b4303c2356448f89331682062c36b8b391b7a114437b8503166e00fc5df47b185b6226237bc18b03c224cc36b8b391b7a247c6ac856504261bda01dc03b06811bde5a182c308a22d046a484fb05b60c441848a9b05722fac1af8b3708962f744048b8710b20c0462c837102c622f236dc873128d1b5e6748b4288a32a9c43c861911c9062e48f8b41166e11441fd8d591266078416185650f622d0c5ee8b390eea062c6de4451923e2d0449981e1058615943d88b4308a2020c03f8b390eea36f40c544519686078449987b10aca33a448f8d5905862cfc5a0860908a2230445f850b00822f3c5df8b39154e21e46018dbc831733a4184891f168224cc6ac81e10426001442c86db0dae062c37b81b3117e13f44c0854513e62efc0b2803918ae22f236dc91f168224cc6ac8c33167e181445f85b7130e1b6a619c4fd186613f448f8b41126635644c389810bfe01040c38bbf0a8930ce45f841f030e2efc5538c3298af05b41824c3390f223925bbc3f116ee0fca601c18711c92efe5ee8c4f167205946de830913e50b0e15a82c317c92ede6e782471ba12e9e064818f050230da5d0c24b1b4637446d68ce095530a6406a8896921f0a640ce82810176171413d48b9853202ec61e48af82ce071a21ac84519ce303c21a48ad8b2e2132423c419108b330405f8cc28ff736bc6e18dea8f630acc15f8be48bdf15942f78b4315360ae41af8d5b0426165c38e47958b2e0e3c6a8476f934a1cf608c89068e3b02746e046d18c8e3a3a364c58308ee18d45cd89028bdf21e45a145e3978615ca2ecc76d0ede0c0a2b2cb4316761af454d82b88a932d0439e8c05119914e65a089a50d45130632a8960890f2a6c52f44858df61a7221cc6271806236a215c03318cd108620389790f29107e020803f117d0de659b81331c250be674b872d1d31067e75287991d2e3a646f68e7711f6332c06bc40b1bb237ba058ce971a963a62012c02501762cda012caa114b21bd401280b119ca1be45188e2701ae077459b8281033d0bce05f844d08422652156cb170c6d082e2b5856504e1067e59d8b430bb22c2415085610f61035e5508a590dea00940588b3b0bce339449a832d0df22fb4518871f0a16389c59b8281168611846098b0910f235d435e82f90f621a5c2b086d105e60bdc15085d9177e310432483070c261cd415681d30eae2d4436681c90ff6267c4718165073a171c2268b4d1a3502ce1c68300816302c405d8b36816300945508a590dea28c437c8bed167236f4672871f0a1624d40cf8b410166027450b845f05ba0e2c07683ef05322ce459b82811aee10ec2b082790a922cac31d803900662b942af8b4b02ce0b4c05884ac816728c40128ce515422fb452c86f9126a1bd414c8b391b7a067c5a08da31aae0ea41c08d931b3a36c450b80d71bce1c7c28584c11daa389c7ba8eff166e335c20c8281181e35e4346856104f2366c2a48f9f0c7608346d68ae51b92203c7a08df3083a0f7c673841f1a2211a42328ad90f7226740598e8307520e046328d9d1b6225ac1d9847516820ff47608d99101a17bc45c897d0e4a1c74736865b1ad235f432389890d223a3c1638ddb1d4a37bc75c840b1d9a39dc7708e8b1dee3a846978eb7103e2e842158c3281672cfc1b5803f05b6238c19b88b118de0714595889b0e4a1c740998135027e0de405984b5040e082c2438484883f02745a082dd0baa355c1d4838118ca36746d8896b076610646bc8d9b1b5a37244078df3083a11d459b8c0f19ae0ff47608d991daa339c0918d110c3a107c1b087b911ca0dac40688f3115a23b44be8ccb1cda196c6ec8647131237bc74782c708163a9473b8eb91d163b347508ee11d6e3bdc5d08d2f1a16207c67d442b9a163d121efcc0119e90dae59b8b3f089600fc16d8c6f01f50b761ef83e8833f0c6c59b40258e3e28c462b836b004a067c16e441f813a3a0c6828c7507bf2edc1f5431b85320a042b082791672084c2d0419f926600045508b43033e250c43f8bfd167622bc4508b410532267436485cf08d202fc04e802b024618744c288e516960d8459c83df010e157c1f542dd8636027416e80bb166d0b764998b4312860b8443f871f14622a845f68c5706d60c6c59c8299167e142c000841f166e0a0401f827918de2d2c16e8d89024611a456c80fb0bf10b7630e8b3f0a162fb400082131696243c2d0863b006e36244c282f905b9107e14c856105022cda1efc59b0a7215542f143519c5e222a16ec84505b90c6e0cf8b3a855f1efc4b8419f968621fc230402586d61c7c5508a3118ae29641ef802507be2cfc51880d518ae00042e3839d033e0c6c4f3843f166d067e3ee8b36804b211c157893300022ce40128d6316722cfc06a829906a2107c21c819f0b422d021a8cb3f01aa0a645d389bd05c2142c5508337113200dc0358b4b112e109c04e8aa880d718741a888e0804b0354499845f004a168457382130ed2)))) (q (q (q (ReplayFast.packedGroup 6 0xd3401f814b088e114c28f8cc918de0514295852500be16341c48209040e364c3a7839f09da0dec6668387130a048408e811701c63422314ce630e862ce4108821309b62cdc0528dd7050238c45a184dd09b22abc3a38561133618a448384cb09ba135426c84db0a1e057459b8281073a1e343e780331992029c20d499b89b6100c483434d84320d3401b84ec8e8f032405f899a8e872cdc14084dd09b209da383cb371cc62cec108890e8d8f1aa450845339042216a12dc8631939062e5a18b3b04262ce45578b1315a617ac329818b0d8e0ed20c5c1bb134a14ba052cb3709b2029414e80bb1679029659b84d90e0e2abc26d84cb09aa2cdc5a18e6309b238c405286dd0a66084459d82a10d7a1cec3a18b3915da1d1c579818b0b162bd425a814904b6057414882bf0d9a2672383c0bb17a114ce2c58574814b2cdc26c8c2701490afe1ce845f02aa365215bc39d087e279a159c2b705661a8a0c5cd750a6502960c58b3b014a38c459b84d509b22abc5d282bf054202ec5e842bf96862cec35e86dd079606ec39d83070e861d1c15c8b0f162a2bfc29982bf0aee2d24351418b9cc62cdc26e84d904220a645bd40a58dba2abc26e8b3709b2084c5bd82a116862dac35e873b0e8e1d0c0dd83cb02ba38c473184d50996136c5f5880902962ce45328a750e0e1c0c5f98645060e062c5878aff0aea14cc2fe857b0afe301c1a480a5169d2dae26e8b3709b2084c5bd82991675106e1ce8d931b2a106c22a8b6b169d0afe15f82b30c4d39a65a18b131a46356a733c7650ece0c0a590c85d16420af2732cb3f087e0cda718ce63168639947188b370502137426c82769ccb2cdc14084dd09b2084c13b4e639cc634e459c4e639cc6084c2d08b389cc72cdc14084dd09b209da69ccb4515ce34e2448c21311222ce2137cb45072a1b22125cdcf04963742052c26f014a09c2730c1731bc539665a1887b1cb1397e41a888c985f2b9c6d48b3b15f60a642d0821304dd18c67a88f47185e3d5c3184e5d8e3a2cea43ac87510bd396e1ce843f14751ade35b869c8c633dbc3184d05896a12c42c58d049cb3293447f4513873a144a72bc82d1029395663681089ca7394c5a14c5b98b61f3a71bcbe71c6d394e35e8b1f105a235c3994e3f9ad238fa4cdc9c513350f761ee8b429ca31bb435b8d289c9f1f3c2b64d89910a3622726c4051c8138fe6318e3e9c9718645154e498c32358243ec86710f92e7e4ea881f173d391e27a8c2c9c8b092c1824e4396fe0c14203cee9080e3baa720ca6f14c92d6e5af87b505722d6c3e24e3f8d8230743b04e3782fe060c71b4bcf9d0639e43cc8e8b1c520b047668bce9c7b1b344cf4b9f9eb63d147b68f57173e30b2651cee91dd62dfc65186d282c305b40b04e3b90ce21fc4804e398e9e1d5c1834e379686285447e869710f21ad41834bcf9dc238bc77b8ec9179d38d66e78dd887bb2c4c1ee4e338ed22c243bb4e3184222ce459d8ae718252f4e5e9830696a7245c4418b528b1f163c5ea4e1f959e18da705c165189d378e5a18e1f060536de0b481c89b3f14dc7054d998fae1f5455a462996761af44e286290c362384325854510fe14dc6b08d3b8c9e18925b5c57f0b992d2616282b70c4d23ee5268306881f23ec183434d806e1e343e7427d84fa2d2219dc69f081d00de59f8037113a0d3419d44a3928e128c47cc3fd1d7d0bae2ea8b430c4e2f9c17548518fae1f5458b88f9060d18c627a858510a217cc3188b6a9a2306fc39a4c5b89da1e32617cb431ea23d5c6f14bcf9dba34bc779881f1a163d6c7a28f6d1eae16147b485f309ea2dac597c8510c61051619b833b028a34ea596c57b0afe2d3a422c58b15ea12b2363c8831ab51066422841888e71b1c2394761979e211468844a59b322f3c42284a4891736644228bcf0915128e6cc8845179e316c2518b2d165e30bc3b08f00877321145e783b893931b1c4e4485b9b32216a003cbcf108a316c0034715908a2f3c38a49839b32260a32dcd990cb506264228188887b36644228bcf18b610f23e0c845179e1f02348c845179e1a42631c84518c51d6e4228bcf0eb531864228bcf18c1317e4228bcf18bd0db6422836c8d832f3c360460f979e21143074967979e259a005cbcf0016367c6db45f38d8e17ca318c6c70c6138be6cc8eb69b3b2f3c6ce4d9b979e366a714cd991d71389e2028a6497a721e45168bd311c9387e35d88dc9c13272c30b88e09b830da46b14d93968a15ec2c6890297372d144818b9b0add2b3e3ea8ace9b2300dc01748bd82ca22f26c4cb131ab5358e3cf87a10b163782682c1690f351cbe0b4872e99f705b445e4af789622bdc676c4ad02ae12c2201cb3f087e2a4a0aacb450af6240c0aa84b487772f3c6cc88450776216c58d8402985b1b1c2c28c2c99c30e3c6d34cd58abe2d021ffc3ff060932865378b3f0a1629c46504cc3938a265a660c7bb102320442054c67807e319a642c163060931d65a28ae51a71319e0b28c658a12070a1e3ce11123e0f1a62bc82f0ec6288262ac06d00ba04f2619c86d0a7105860b088bc98072cfc284889a96372ed474146c78d8e2d0c7d98b151f691b1e3638b3a92cb2f3c6ce8964901f372440742a985522c6a125c7db04962cea58fcb1f1ab52f760b289ec979f36441098d92977f2cec6dd8dc718a9) (ReplayFast.packedGroup 6 0x99c28c8a0f0dca136426d8b371cc62cfc0718e5b00d62cec28b851109aa132c23489b913862ce43b1881b1a2e02ec1798cbb14ca29ac53a8cbd162e1e846b181690d4e191425684b119da15fc3ff8c6d022d0bce59c8763103602ec50786e510122cfc4ca8a21089a0a8419b8c81067e1c5c2c5857f0af6212c6368d4b16ce18e404f861d121a0edc472887f0acd094e4ce80dd0cea19dc59c87631036159c43a887f128623a44a0893f120a094a11eca931bae00fc2238453132a2ce4245823d06fe15d420d81551b020bcc0a2437f8af62cb41a6cd8105e70a1c0e2423d8ec619d450284051976079635d8d28822f024c5b340e3814a2cdc26d8403166501ae59b84cb09b6202459f8267014a398c26e85970a362ccc04e82a3047a2cdc1338b3f014a2d0c73185110a2e2ce428d8b3303560a8c26584db1012135426e8aaf141e01ac151809d0a32145c28884d50996136c26e8aaf08d226f45bc81e501c6320405d406b933a037422680bf05e6116403585d510fe32ec1978d451a2e13b41af8117115901ae0358109026a2cb4098871685e70a8c04e88090a32145c2888b7919020794035888501c508f65498dd7007e2b64179899d069a2d9a08bc8c7042e0c02071c2a3013a2de4023861d167e06ac2cb8809022e175407188e5060a0dfc6e5857f0af62d3c11f823d0421045e2cb83e907d613b420d8117190a27b228dc4db080506ae02680b90355143e3cf879d051636da263c6e5099112964368a6f0d8d0e1e14a812686a71a7c3578484855b08545ee4267814a398c5a184d509962abc3788387134a363459c82670cee0ab425283531cc60842252cb3b105a1af40dd8bfd197612140b4869f108a12b4258858303c60c1c1598a4d0c4d106e2a584ed00e612b21a9c4d909ba136c26584d5166e2d0c73180a5070e1bc45578b3904ce02fc3398677055a269420d83531cc62cdc4874353967620b435e8ae9037618745fa848b0aea162c2c181e3094a2cec41689a516861af430e873b0a2a131c232850f17ea0e745ed878d1b2a0a1c0ff813503920d4c09544c791be2672252cbfd19760cbc24284ed0d3e15b47298a2c89172b9c6d4435382ca026418042ad86ee1762133cb431cc602941c389a5155e136426584d516721bc459b84db09ba08244ca8469073a28741a98267166e2d0c73180a5070e2ce41a9821084cf2cec41686bd15d2395c39d861d103a097413382ad0866048c6408109013e03c431b8c8b0fae172a1a9c4d509b226944ca839d143a0824234841b0de2136c26e8aaf17b6243c59d882d0d7a2ba472b82810e76187440b881d180e10cc13d815d055a0a446ca83530f8603c471e812b013e1f62156cb3b0d7a26ec4e38683151e0ab220dcaaf17d50e1e05286f11cc62d0c59b84cb09b613745578b3f070e2cec41686bd15d206ec39d861d1672106c2018dd70916265405f8bf51c0635940b485631975122e5a180a509b62cdc55784d909aa398c1c38b3b105a1bc40dd86bd0e762ce42018dd719321d8c574861d09ba122c05f8bf5133a394c46b851b08c2189c0f1856d04da13b4183832f10be32ea245c4db166e100c6eb899488372cec3b1882d0de2206c68b8a21197629943818875159e1e82017c035005d0f261ce843f019210ca1a6c34d06f50e2604e8b78870f2cdc731890f04210dee23489bd0252147462a80e307d50d366e68c6e85d726f44ce42618a3a2da2104c9a5133d081e5798aed16a1062e181865113c1048655a8bd70a5d04765838ca6814b2cdc26c8c27166e02941408e311cc62d0c26a84cb09b6137426c8aaf1bae062c2c5857504222cec59c86bd15e62bd45768845096a059c0a480bb0ac20a840ae827d02420afc08e851f0a4a0f241038bf50066187466487350eb21d4c1bd4207896a2d0c2ba821116761af459c821904261f3c27688c7120605542ea82e5162a0d34263418b89b62cdc0528dd7050238c47318b430996137426c8aaf0e0e1af43a1821304222ce405d827d0ac20a8408e818b06122fd4019861d021e0144664873503c61bb45908e388317379c20c80a51af2366c3838955070236746d98e630e8608446dc8dc716c237cc20e8b391b4636b46718def081627ec41c862919ce2cdc60783b90f76204c24c8e790f3238a426d84d502423a0c74582c11c5e3b3c71884d909ba02ec13e82810ac20474406896512d60ecc23a8e9112ee260c150821904262d0c35e8dd71f42335c2658aaf0f9e13b446385d505ca081c14084dd017615840ae82a109b209f46078b391072368c1088db91ad2355c7d08de71ea2135426584db056e117c61084331cda3afc0c58437088220847648ed510b63b8c76e89b713ba357406d84cf083612ec0a689d51af6072c0e484a50072059c62e83051eb62dfc2458630840f081c3eb81e31bf62c5430f42079582081c1308ebf0aee160c58a84b50f9a082447f4261955e081c7a08b430cf63bfc73c87991c523a0c74582c11c5e3b3c59b80bb04261af41408f5109b23b2477189b7058e27541038f41168619ec59c8f5107ba0bac76a8bcf1dd23bac5bf86d308421f541308ddf0cd90dee366899c869b2b043e68209949a2b3a103cb43142a0baa0f1c7d703c5048610c8c2518b504760ae80bb0432086c1408b4309aa132c26d84dd09b22abc59f88091526)) (q (ReplayFast.packedGroup 6 0x24143d186f903752f3e43488ed117d0ade18a82b6976b2b3442582ae96d72d0c5418d2696b720347504b35860606c46b04b338bb6238a590cbfd0c3618c2587c64b15060c1a57bc5c70c762b9c5a24af3968a2b9c7194ad7962a2c2455acb45073a178a533c09f07dd293656682ae83bf2d0c0ef85ee947f20e46dd479394de2982204c4090931130e7b18f650cf6131426187929443172c0e5448794de121a508cb7b0ac203143e741df955e077c52c86f91441077e01b89a5155e2d0c4ce886116722cec2458b45166e2ff452c89b913862cec35e8281155e02fc37c81b703be0ed42b081dd054218dc5084a21966e0c6a508ca6314fa29cc58b4037806e0092138cceb04e1091e1238e44855b06341564a0d8546048a4f6cb450422171c2f14037806e27b2505c09d05462de24f6caaf0de2296201bc037155e29621bfc19703360dfc675417f830a05fc0c18c52868736ec6ec8deb0686332a01bc6f9168a00dc59d8211166e0a0405d829904f1278626184b492e331747ad4037806e2abc3788a588e0f116c18783c8806f2d0c59c848b006d12c635d869d1a5237820cfcca3033d00de01b8aaf14b110263638812855f086c10c87cf1a3a0dfa0f2c76503c9029e2588bc3095500de5a280a7167e142401b821904360c543ff8b36833f10f43c04037967e14247378de7167220e46ab83a9070236746d18db1168a029c1088db91b8e37746f9841d0c8e2e7437c8fa112ca25ac1d9897516863b547ba8eff006e3a0c74789770812339c1b68d791b3636b46718dc31bde067c2058e291cee260c59b8cd7007e0a0456a8c0f1c7e31bc6b487bb1026126415788211c5e3b3c77089b713ba34bc26784731a16029442d83bb166a311a207ce971d3237b420744098e4e2714066c3b510fe102201bcb3f0a12086410d85a5006e0e7c23e82be806f08643e780cd006d0dfe27682be86872d9436042af9cde0abc59f415b80021f7207dc5d505b9029e37c8b45014e171c4828b36814f1c1c37c8fa1168a39bc6ab83a9070225946ce8da31b6225ac6f383b312ea2ce441c8b3f1ea22d0c5578f751dfe03ec673836d1af2366c6d6880f1be610743238b3719ae00fc140884d181e02ec3ef8761039609e40b4815b0b5e1ee405382991bb236e46f787bb0816204c73b84990f323a443df89711c5225dc71789831aea0d0c59b803f0a123d8c7b284bb0986111c595434386fe3d0450283b516721d9c3208af5151a298c3ce834314da268458b470382ce2bda1a1cb4314061c0c2bb8b150d7a236a07dcb3f0a121be45578b37007e0a046378907089a0d0c05d80fa8e0f1be45a287070b8e241459b47078df21c1c18d8b368e0f3bfc7378de71aae0ea41c08d9d1b4636c44f08ce706da35e46cd8dad101e37cc20e86470df23e844b2896b076625d459c8839167e3d447ba8db919c637bc2058e770f323a44714897713062cdc66b8c0f0ec21eec40984990f7e25c4717884d092a12347a08706863702ec18d49e18df22d144f085c7120a2cda4f0cb3f0a121be45578cf5017e2cdc483803f05020c4c2268c6f01f703ec679484d850221324cdc7110fbd0b067178bb50581241606487de91f300cc59b48df9d161d321ffcb771c1e0ffa430c9a51329213601f8c6490970c9461248459be61072210cf63147e3d92206c40d08411ffe59f803f1cc904f602f813c8fb336146cd434386860cda367c1fb0d9d1d6e14c85608e9f172c6be47278c821c9a3a6cea11c5d1d1e5a28ae70ef218ea3a1c03f19911c8e05f8c388bcf2d1458485e70e450d0e1a1889a86b32dd428e8116869f269465d899486270d3c1ac8808806f2cfc18980368e4f1d9c61546d582e2213235ac23d1ec91aa635a8a3d0d521f5436a47178d8236ba383cf6306fd1c0e5068a0b0e091b1e36087ba8a97157c2a5469f9dd23bac5bf84208d2f1ad452786968ca32084058885a8c7339e4745442192fe1082318c3b50e9918a67508e2f1d91099e0dd82668bb335ec6be8c77068a38e22bdcb5b16850dfe76a8ecf06fd159e76e8d0c8a970fcc1f782e70e4d14ae6f7840a8a4b1b046d78dc28a3f0fcc7078c6a8a370ba41f4441b813a021a1bfcee1136e27741638d2f13aa207c7ad8f6d0f7a30b2179c09d10c10afe17488c6852b29b45a18a670c5e2bfc46d42878eb61262133cb711a4d033e06780990245094e5878ad6847b130c2628304846b2a6450940f399760f4a052cecb1dba357447c8ef280d72cdc26a84cb09b6137426c8aaf1686398c05282670a22145c03589a517fa03cc03580a5155e131a079cb3901c6345411a80e317fa0e7405e845f147630340798e4113a21012079c23d023a122c0798b3a846b3794175899508d226e44e180bf0cea19dc65d84050bb20cbc7208a6509da29cc53482531676122c35d8db5162e05540b484ad0afe31b45b3809f046a1f6441186cc84a70274151859716ce321c09a813702ce2cb4256423d873a28ec220843708be02f468a8155057e36046368295050e07245b38c8113fa2dd40b280991c460c02079c09d0546165c5b38c8701e603c463740e38ce62714104406b84ce029428b85111cc62d0c59b84d50996136c26e84d9167e01ac59d81ab1cb608f426c84db166e398c59f8e5b04ce01ac59d84cb101214640528b43155e094c55780a51686) (ReplayFast.packedGroup 6 0x2b8c6524ca383a61ce2642c7cf050209ea36acb3b0b2e085436a4c658ec62b3c3d04a298f721c0a3aec75d14520a2c04280f898c3291c1818619105a104a62dcc6f0609100e59f831908051e963b18acf0f49124e35e82b8886310c42494c2f96861af4617417f968638dc0bf4c558d6623fa1a1c3431c69312e31b8bd90cc9311e671852a833f0a040c7819e874f0db43c143a59d1e09c67528bfe81b30e941d380d904e130e626c8036985f2d0c589888511b930b67718ef69857345469b4a81813a2d9a468c169014d14e65888a808853269429c8bd711a10d0e6dd8b3b068610a46f5475b8eb62cea3a7c74f1af530a6675856092bf2c2c56e43c59682112c1e24013802600544af4c2582f235aa1a9c76d06a51986008800f19b111d6330847487670ecc23a49758cc225d22f9c3b312e911c62f98470886317cc21849839c52260a610ce291d9d2ffe7148ecc87cb0f946ce43818702367220ecdf508392fce6c38d9a8b372d0c58a859b1675078e0f18b3a86f727141bd47a381761e8a287cb8d0a1d2fbe5d58e1897bb35445a24bdb9aa62d125c2c6fd1709077e0ef8b40883310645a04253907a094a5daca99098d21f648a887c915b22b459d45658aca2cfa487c211121d1b263648b44974319cc6e94aad955a35d233cc679166d1c9e65e8b428b5b248439342ad88fe0ab208ac5ad02291dee3b28e50805f02e4017443988722d0a03cc2cb1c4901de03c80768d271dec35d8692856f066c15b4499860628ac053876502d236d203ac039026607c4023807486270c4c24c4b8f897a12fc28e4b858c3220b45744387934a30ea09acc6d070e2d3a052c135026e31b40528b2d097a0dd25b8cc6d18951f9e0998caa8f470a043d143578fce29241ab460b8d762dc2301c60b0c05255e4168b431626255a5b8cb3b0caa32ba171c2e3118d0f765a186bb07b92dae0c8818d06012d8e630849896b72cec2cb82368d6b1ad47b14b53948a3d9201bc037155e1bc452c49db96762c4c41689da967b20b4590c76310292c365868e5e8ff736245a147159bb22042381c7030ff5102e38a840a8fef084414c87f695ef34742b74aa9937a2b6a521c8851c1126662c1857493032704104495796e239a2448c6b9066922261da85610ca6350238ec25b0605179e36087b88a5b1eec2ec86c086ff33ac3ee431b8532084444b43139b46318201bcb43006e2abc189837f166e0c6c05d8281168614b45a186bd07b914b659d82990ac21be4429431b86362d0c5a9852c86372cec2f389a506351a064d2899c8bcf2c1c2f388911551179e4c08ae7167114b642986f50bcd0dfe01b837f062600dc4d289bd13390dfe5a1837f16761af41ee437f968a171c1088a4286bb270460089988637267452c895912ae1be46ad831b16750c4e5a18313006e2c1c1ae888915ce2ce21aecb430626353401b8aaf16722d0c5838ae717fe2b7459d82130b2e2d0c5838ae717fe2b7459d871d1b7a0d7c340431396722cdc05d8281168a2abc18982990ac21be452c4313968a02ec1408b43006e2abc59d8b1315e60d741bf8b3f0a120c4a1bfc885137a2bda1aecb4316761af45898aaf065a1d9c329835d1a8215841bf8885137a258447086130a590dfe6758197167e169423e837e95ef37a46f14af396862c4c4418d5a949b2cec58986551076276e35e8c3093932e3c06d49b786f2157a4d0c0430609125e24b849b038f07245b181c692cb35e46cd485b9d4638ba409cb37007e22c414047078b8e1c1a3d1cceb11011e66140819718cd1d1e3788e568e0728fc6ec462586e20d02262cb3f0a120a043ff8c67062912be4e28be088e714dc679411f88be047c1f444298d8200145d08c76883321a44bc853886eb12d45c284ae856f03446c841e9934226e44ce41df8c8a25fc46241158a0e15fc08a419f853a09ea08ac44105121732081c18d17b9029609a81370e06147201bc0370bde2d0a01bcb3703be00dc59c8aaf014a084c0818b430b8e1d1c5fe8ce88207241437c8a58814b2cdc0ef80c916722bdc05281e9167902960ef8b37014a2abc59c8af70502032434686f914b1029659c81df166e0a040648b43155e2cec57980a50542158437c8a58814b029459c803703be2bdc59b8b4316762bcc35e8aaf0f462ed45fe81030fae18dc0ee8ce882072abc59c8b43131e33a40ee86251b3d029659c81df166e2d0c59d8af30502032455780a50542158437c8a58814b355c1d4838112ca36746d18db112d6379c1d984191af2366c6d6880f1be6107423a8b3919c637bc20589fb167620e46dc8b370206303c67383b90f76204c24c8e791d2225dc3cc8e291306077c22f803715ee2d0c5798cd701923b5455787a30436086415b8e6d0f7e2d6c7178ecf1dc226dc4ee8bb51d0620345fe882110b6029406d84cf19d22ce45a18af305022abc32084291a8e027c08a880d1d0639b459c8b43181e339c41c8d691bce3d446d18ed51aae3dd412c89a5185e3e8423983751e82207c7ad89db13923db47b18f650cf6293c2628b65033d04562b081230df218742094103806e2ce40ef8af7166e2d0c59d8af305020324557883b0c961e8c5268309033600cc1398115020602146148b20949b20ec3e780010e4e29345f747a396862cec35e8b3b16861e8c56b87cd0fae2daa3d1c2810192))) (q (q (ReplayFast.packedGroup 6 0x22bc5a184e7099a00b405f8b390ee234e431d888b15c22b7c5848b03167619cc33b86750de202746908a9b151e02e4484807f10b22274558861d0cf20a6423486cd0252209407587370ea6072a484c0bf166e22cc140467991c63544047453d87de11a447040b99a2a216403f83910cf22422016cb37005a13944578d21168500b623b8b3709ce133429e8477168a139459b88af1686139c2668b390ee218ec4458a5715c22b7c5818d39005a2ce41c58d4f132a0bb4491402d8502072c6378c15005a02e229ec859167201fc5a287710c760e44140853d0922070a491c6f1151e2b0c5a84909912a1822457cc97167d22562af89f1115d141e2838ba28f4b142c27e8e1c86fb269c44a42fd88a2140c278424d9672093423b8c38849b2ce459e87a506222ce41918b3f166e26944918907132a0d6c5a1824d017e24244318b2505de263459d876300aa11a458c809f0d7a20b407b87c505fa0df259ecb45123e30aa4fccae71949248e3d28321064e248c48f89f90f4a248448e8a371672206c4848b3c93f32cec4fc85c4921311943398055017e32ec58c832f18ad0df658b890906f92c863398b2098af026443847a598ae2d1459c891f18551c7627f871c896f12dc25e8c6c8143028425646a78d4e1e9262bc5c508ee2aca05cc0b911392c864178b20873719cc62b414987360522653c91f194d358e32d89889a8710fc2988d089a7b362c180424d862209344ce4d3795ce14ba21cc35f0871338e3538c6499bb1aec6a24c39968a1dc42d04c2b968a1dc4602cae70c752fe65a287711a7929ae5358a6497cf271406e400d813e00325c8c67519b92d4e4e086731325062e27f818a964b2c9459f4b3385422a0a4c6c055054626323e3c7c70f922fe459d4b158c5e28d23f1cb3f180a1f8c08c4aab8a061f92514c7a90e921f622d3c5970b4d287e0988dbe931b11941c448fd96a63d8a405c45b0865182e5378e2689b3368c6d68a29167113563398cc2893304c46a1434d9bb2107201bc4d5006e2abc24c84d90699136e47e8be70c4d135661c803689972cec589860a874b191c1d240a5880a297201bcaaf0932029401b834d923a24840aac40514b104d604f80f7943e2cea052c4cb014a2aac23b80f7162a01ac4918d93167e145c2888b9109b62cdc549803f088e114c1a68b4e814b01ac24c8ce309aa2c5459c806b1246055469b8b3701ee146426d84d5155e126459d8763155601ac4918b43123a24844c68991080a0a0405e80a5105e2f64630881506a62a0c40b881d02322bfc30b8b32814b045428b85111722117c51d80a516ce365421b809903de04d40e4861d02ca202c2ea8c2a9a6f03dc59b84db09aa2aac0358923172212647008d150502349c14e80bb13fa231c2ea82e50a3a0d646c3810899c72abc48e89211c99075e0eb810898c32cec3b18d36962b247c0354aab96762ce45a28ae709322d0c515cb450efe2c244474435966e335c21a47c18426225a24cc0f709322b5459b462382d2313a26ec01b09b915ee1958d6289bb006400e8b7489473a944c14499968a247c01b4497858620e459c443d887a128a01bc06b006d0c7e59c87c1063d11c64068e6e863f20e416141e18c8a1e7207bc47101ee0c7c0f0891d076a13645a18aab14b10c7e07b8b3b063e1d8c59c431f96762ce423880f703c224741da87650232084c59d8b4315561af430c87330542225c05d8b36855f171448f8b4481ef03dc2388921123a339207bc471124203dc48e8a4716862cec2658b37055e2e1418f81691c050abe59b80f70996137426d84d509b22cec5a18aab105a11c4490891d148e104c30e891f168a30144918b3f092e126458a856d055d126659d882d049d125e5238b4316722cec35e882d0e7606ec5c28c61155a12641a9857b151e2994258849715fe29cc3a986cd0bb62d4451686230fae28aa157cc1b055d28ae0f38df6863f046435b40f79b22338c5a18aab01ee171452c424f96762d0c35e81bb02bb1f1412787cc82930c7c15f40f7968611c448e892119d211c4490891d16862aac59d8ce31abe2ce46c889230d7a067426a84db09962cdc05d8bd104fa0a840ae84130e76187430c82031836126408c8a2b0fba052425888c70afe2cb424b80f7014a11640fd8d890609366e05d8bd09b2311c448f8b4499c711c437a86ed023123de741880d0a6517b659d8b4316121af42f68c410376093e0fb824e90a323dc4284ca38632396a588c17b0da5035615080d5112d22366d68ce288e301ac01b42b9937e2c4441e888c849f236c15c824f060d105e238841695732ae43098ca2930319cc4c04d89812604aa6c3c4690c3a202a693c7cf033d2f265e48d269ac70ca46b14d7f865210bc3e78d7e883310640ef83069b0b1d5c39a4d798b162b9c5cd4d75967620b43b18c4a837306e445f4d6b93fa2dd26b1c7cf120935760198cc8947f204451f840a9aa7107423a4d51904a176a113c22703a21a8a69bc9c5105e349e3258d268d7f19cc35f4d278a6e28b4308854481b73bcc06d419f8176067a684c0bd1a3533d60ce8d7699db27ec7474cd99dea036a379c2170de532f61448e1498972cec35887d5189532be29b88770c262d1a377c82d0dde18542094cab948e2c725ecc9c71ae508a65ec863683f308a40fc87c70c6e166c1098572994f) (ReplayFast.packedGroup 6 0x29459b8a33053202ec61e4cbd932606dc52c4c7f86de27ca61dc5c51a7d28ce109821101d51a6e1c58c0c830f029449589bd030e06cc4cf81b7166e2a644de892b133e02fc2e48cf518fe24ec61382a1042617b20d9ca99133e06dc52c4187910a26f40d989bd0d360c8c0c3469b8b922cdc4d28b41137a186463c869a8367387454c88a514b206cc47541878c321a6a052c92b160e19dc7228c3b16822ce43b88dd5111626f465e8b3702ea05ac45b88a7030e02945198544997b19dc37e85fe9467170c1918c568dc71b8c5194c65817e201413c4c5f9326267405f844d139d039636e8ba281bf037c07283c091bb166c46e40a59532029262bc39513352a8e30d8aa70b3d00265518008939f2cdc28e8d87060900264e7800893eb2cfc18e89f4988b165c50b85b7168930ce2c585830e6d2e560b381ed038d2a2600f80191ab2247c66a8baa8c2b0c0c30a8a888ecb187430d829902450f961f28d7b07020ea46ab8b951af912c63b284b0930f261c59c4c0b82e6315a187c30f1a852ef61958d7e8817102c307cc5f0c1d014e00880528cf3247c33c45a78b4e2d124b1cc65167103665de80d892bf24ac4af43c98b8e0f22252caf50949197623b8c450cb91ede4b187b689cb2c1c2724bbf833a2efa1c3c913070d2aae1888aaa961b113c65e4aa5954a2c3212dc91504b5047648b811c95fb30cc5a04a0d968a223c605863a8de733bc59d439987321bca3c2c6eb0f09141e0418a0c80fb0e8410d80c100f90a26144850684532cec11487cc8f1b0e7c3c6468785421a1a192c32515f924964928bfc9b170c9c6c54c2582ea3092514ca2912c934fe69f8b449cbf007400c8c769caf008c00f8c769ca71bf420286fb02323402728c9c7152e0022726c50b14b5038e08c80e29c8f2a647204be59532182a5e6c5990b223602217c55f16ed10a6217842d1c8e0cac1948b4b085222041408b368853391c0ce42f788522d02069c4b3179a0722040c8f10bb618ac5f282f715b900a606980290101391e518842d1c8e1be46bb8b369c8f2a8452c4e4592260e1a3c4c59b0f110b261648e229c7b2a842644e379ed23e7c7234cf58b9233d271ac5c51c6711dc5594e318ee22b944474bcd80ae2f32717c33f067138a65a588808937127c0b3849b16de01a4635494d82622532521ca991485260648989809c4f19cc4e280dc94bf2a6452c423988ee08e452f4e2594de00fc59f4cc580fe3312347c1390d1d386628187429c1f11a422d89929c1701a409e88ba98872d144958c429a6334c418046f380fe1bca3dbc0850f6d2f664178aa317b11ec659f84fb0f6127b65a2839d13d9382659d8b170ec603da700ca9917d937d6234845f132d37ce04383049bdf29bc38f4ded8fb21d244b24deb8b362c2c2b6486590ca32726f4c213042214ea6f1c5d5110a0fb26f0cb450ed22c2429d4129826e11640944ddf95362faa3c2c7850a4d268607689a116a9376623489bd07dd32ce77a8d0a920332cc4804c9b8ee2326a6ebc2db1b95374e4dd8b509b9b247c5a082d90cf1372665f8301009a04226c8cb3718de36426dfc61d11c1367633b86751b11364628e89ae9b130c0c2db89429b0f020c08043c593e20f1269ec8711a7927460c989d09adf16dc6b74d5189fa2f2a684cae515b9325e0988d88916b026445a40138132004a631c7710002325c6318caa99232b946484c978ee20c0c3528caa992324ac6484c839062156a631c1690e25315e35c8caa8553089415483068a0f113c2834c2f89fa382a614c2cf0b4a0afa3c6c4810f192efe37c8ba3953629825b1c711112e086c58c41a38eca1ada029c1a300a52d864cb8b37010632da59ecdad177e37245b04b19850230a2561c35f0d7a08c2049c01f0032024c2af83ee947f2d0c5538c2e8787018403183c280df26f444288e080cf01bc03383c2941b0fec04981310169274627e89fc8e07142c53b81c88c1f211c4aa8d710fb236bc30787031671266e21d8d08930f1a4451f41178262045a491cdbb16c5025e04b8a0c92130b644f448f799ce303c63148af9cda23da450cb4112422742221c443166d1f7e43f8a228e6f2d142db863a8d0f027c34381228e332d143bf8c8289cb2c242cd8b3b013a03b2266c1cb18de261a075cb4512561c6205cc2130ee21f7a028cb45160e3812016cb37005a11dc5a280eb099a139c27288af1686348459c87710b422a6c3788a6508f611e43888c4f050205a42488167091e26bc293851d0cf202e44458cad10b233344008cbb1562014430e8a2711ca22844a146799ab20fdc5b741d58abe2dba075cb3709ce11ec23c84e30e2203ac10987de81d711ec23c8b370e2211dc5a28b4309ce138c0ea847b08f22cdc27284e70cf22cdc23b8b4509ca22bc5a184e7099a0e4405c891f00f62cec5848da11a4203aa33cc859009a33320eaca9b13360a045e8868d05422cec2f6876b0dda1bd42db40eb9992313c4f8849116dd02e65a2888b161201ec59d402d88f611e459b802d09ca22bc23b8b4309ce138c2668a9b17d62d0c54d8711168a33244cd828117a2084c34682a103aa2cec2f68b090dda1bd42db888a805b139459b88af08ee2d145a184e7099a00b449a891f126610146908b390ee20a040e181690922123c29383bf060601fc1848858805b11dc5a284e5166e)) (q (ReplayFast.packedGroup 6 0x2cfa2cfc8071002019c5a18205166e151c4028b39121e2cec695826d071e1f3c0098bdb0b362a6c12742b1921e2cec35e838f0562167c33f8661154e390459f459f8f9e004c58f8bda8a8f151c2c58b430cee20145a2863b0b6e167459c454796862ce42ce854716862ce42ce8b37040a20144008807121e2cec35e826d0a8219fc3308aa71c822cfa2a3c687168915061c785c50f9e004c69a426d961232246844205800232ec5a182050b3a2ce2102c06716862a9c59c82d309fa000440280bf1002201c0ce86730cea19dc65d8b370d72167c14083cf0c3a15042de85ed04da318c3b2868b040a16242c385468a83019c4038b43154e20040008cbb0b3e184c30e8b370ce62ce41c68011002a201405f8b4517ba171448785830b3618d459d87b50726097456781670a81151e2338c6c8a831b2c084453b85b20eac4e7451f967636e441c8cc089cb0e3c31d44bd817e2cdc1408c8f1c2512c62e48b45072a12ae5a287cf0c6912165728a0c87bb10ec4e7406780ce2d0a1d6c04702110d9e693822d865634520ebcd81039102ae23385d680cf02fc03385c5015608444f18b36839f144428b8b4e8157019c0e7821b04322cec0558b13100a20042e28b3915062adc27e8477044a221454c822d0a52075c59f422d839e02ac59d8b3907ba19dc65d8cdf166e34546b2422590e21f920f9c8f30a89075e29b89bd11d1073e03385c5033e2cda055c22516822cec59b8b39015606ac59f8b3706ee073c65d40ab833a019c2e284fd0ce62cdc0cf821904362cec59c8281053a08945a08805017e201c693870f09da000465d86bb03ca075c05580af1a2e121425889d109ba05a42a081c7014e147c0f981ef08b2119c59641d796761aec2788d17090a00dc4e88169059a071c28e81d6844b2cec03385c5017e067433986750cee2cdc14e8281033e2ce410c821b044a14a459f8367002200cc6e481cf06060ddc59b838f09fa160c0f689b704590d9e59d822500ce171459b819f04362ce44038d270e1e00040558cbb09fa160c258422d99721472112c0670b8a2cdc0cf821b1672201c68a8d270e1e000465d84fd0b060b4c25841cf850220144038db519ba05a427e842a839b0a741c785c508be2ef460641578b362c2427280931be503e61808859117901de59d86bb1b6a1e443e64067967213f44028675168a19dc028867300ee2cdc0cf8281053a1fe405f8801100e067461c8b4106f2019c5a2867718722d044028b37050219cc3fc880715ca31d46f0853b131616dc59d8d290d4a26343578a27144a0d9c11281ce80cf0a2407c8b3705022d045a2819d1c22262c2db8067065e2d0459b8281053a06742cd8abd16122cec04e898d00f604a40ab86af045a289c5128225039e1e6a0abc69d0b4609b40b489fd085627c464388590602119c2e982d302ae3602033c88f1b42373435c806681f32b444458a57167602744c6807b041a04a42ca8dc9060204c417981ab006611a42338b3f176203e404281ed182a0c142a383ad02d2073425584bd1b01151e5818547154e23a443f8a27195507b60f68167039916565a0838d05a60e4c2ca8b6e87270b4c389406796821a742d181690f2227f42158b890f9a2d2c28382d300cd055e0ab8b6e839f23a404285371b062cfa03bc4fd0b92201433b867304d2098c2df85b304ae02fc403819d0bea2ce461c8b41166e19cc05f81cf021204c409b860113d236044f880770726161c65c407796822d1431d8ad118ea222c2c58b3b00ee0dbc16c8cb9097a0e3425a830109be3452300cb4518722d040e7835f166e19cc05f826d191232ec568888b00022cec03b836f131a0e24180846903562a9c6ce887f133a0f2c59f45f5966e17d41578b4106f22ce45a08b450b6e067430081ed0d7209b2300c55f168a16dc1978b41072633145a286011b9a2dbc28e86208d0f322463a45f595a217d4445462185a63722300c58b1b4237842fac59b1cb90f2e44f88e8839f0d7c5a28b37017e01340e7826d191232ec568888b00022cec03b837386de0c02136c69d0b4636da130c29904c106de4668085116506c654d83ca81df142c27d8a5a815b180430683b6814b24ac4de80ad133e02b40528b3f0dea05d4488844d110a26f454c8a650a161864077417595322962077cb3f11c223ac1db83731c5d02b6052830902ea05cc05f8677180206c40db80ad089a03ba0d9cb071a7e2fdc445418785420a7452840ef966e2cfc44289bd12562a640378a5914ca23ac18883730a160ce440482db05a22d0471681871256027414c8b69167203bc5738c3b187d061e59d848b167102b60b98175180219dc59b81b7036202fc0528b3f110a26f449583090366173c18c843f0b922a640378a6511d6346c1b9850b0672202405682db168238b40c38b3b013a30fc0778d18830f122c59c40a5953224ac4de8187014a2cec59b8885160e28cc1ea899d036226ac4d188eb11c223cc476826d00aa1af42fa855b135a188405d84650d0d18863e48acf167117d659d86bd197a2cec4de892b0e5223c44428b0710522d442fa853714921882136c9bd110a23ac478892b133a26ac5838a51155a1af441487390bea14dc1368620997b23b44798d6716713196109828118c917d632685f512c128ce49589bd030e06dc4c940a5830e26f44958a99197a) (ReplayFast.packedGroup 6 0x12c02e865e90b733dc6ac8b448d1702ec28e868a90431d3442d8b1b104130ee5a18a9b0bd93026232851a97f3190409741c1838207ec39d44c196261302516c5370a8a2a9c3098a2c97ef0e04423895497bf21544054bd3862206a43f54bcf8d7a2d0a4fcc91f13f12ee62e48c78976f2a2c5348a64971f2d1448b8bf8957b0b5c182412f96822af403540498266012409740538e220c04438803300a52b462db8ad08d6f1adc1814b699076186c5288b42957b0b843824ab38dea3042476ce11123e23b45bb4aad833a1a32485c7cf0b8a24ea3e2c3f11216027c2cd87c48e9335a43a48a3294532cf4422497b9b462cf22aac59b0aaa222a409c4291cb5111e2238812834f27140d347ad96121da468b87ac92ef11a44e28b788f7738fc3dd48ed87ee2d0239fc6f115362992360c59b11d914363788d8c85070a0c2d7850d1c29147e56c810088af0e3c18087cf19890ee64bb897b16363a3a07ecb4d18ad003e6ab800f19ce0db44b2851f01fa2e0c21a86c083eb368c59e40fd801e339c1b689650a3e2cdc60783b8801f08444238965097a003c10d80fd14522d0c5ce86f116761af4419845703ea21c455941f58de22a6c52c40fd908e259425e8b43154e03f43788a5881fb2ab442389650c362d0c5538b39097a20cc59b82130d7a19cc4e28bd90de21d1c22b873f102e20740c7821119e603f40fa87b51c322bfc2ed8b3e955b2cec1084a79938a21fc470451b860213b428d4a61954e357a3c1c8470f0528d65e78b3e801f003c00b87ce86870d0c29544bd9bce12f429542b5895e2a8415a8cf2946735c43ec4a2988ee28a45184a2f8232379220ec41d0979147e59c8da309b2147c1084a299bce14ac25e884712c928965a0810716dd106e20d8b3a918f0c5c46345138b86144a50ac42914751a8e4168a788acb2cfc18e85648a4720c458b41b796821a8c4d481b686970cbc19a869d060205a41c9411191620444291433986960ce2506cb07122e2b7214dc28d05362d3a503cb3f087e363a4fec8b100ca13320f5cd8103d527c65508a589087371c6ee482b9056210c5a848df9d06203446f49e19af635f43a9875916a127465a18a9b11b5115e5508d2c87eb115c1fa8b76935b208c40a49998e1e2aaa217c38b085d030659f80c10e2214a44b0c2cf1525255e54c8a62920329bc53248ed96123972466c2e905b90f3640b83cc917b0ba450048b38b36165c447461182d227aa0f9c61103e522660d98b44911b142c2818a608fa306f447442e3860e2b3c32687d085970b2c171487b932e30244ca41e58df60792242c4851689150e2cd854290ab02ec59b48118de22a6c52c480593322d123d8cb3f05b622643d88e4c8ff3162c2c18a0c8fdb2cfc225803f13c91fae27d851909e11f96169814888172d041c58a52859b0b34171424b8ec2368c3dd88471452136459c88110816092c665800518ed1f261668e22879b209c1e6416382c633ea3d1cd7d1af6373c6e8824b0fda172a3cbc2e102d2281c3f547138b0608f436285d302ce0c12365c5d508c11b1616c89e08d5f2d04356c58318291a9618289e900723322249c49316850f161e281c48d0f2d042c582db077d17362e682c280a301445a145cd8496173233fcc01132d18ce01089ce8c4702f405f89928c43107c460850b13d5180668e830109da0afe16882be8beb04641a741a183420c745ef41f78f9a07dc3e245eb8b362c1c2f145d7860e2ee40de87388b9b20e46658b3b00062edc18245a3949e31522cfc2a1053a2ca22a3c64d12d225822a0c64b15061ab45e9453b967631844178a828a4f1f3c2bc44db89b62d0a291c06510aa28ba26fcb8f18d912f61088b391b462232142c2850b990f2e0c7874287132d0421d8c4885df0a641c442b1937a09b64898680840b0a84416827282db2cec2cd86c51861009e0138b4282472adc29b40819686009e0408b45100e20044028067004e2cdc4878b3b0bd6193454d8956811f2cec2f5864d16261af46fc81bb060e285443d8a3481032cdc03388051002201c040890f153617b2040c027100a0142013c205097a201405f8801100e067433b8b3704da13f40918b45056201ec013826902da19dc5a1867502462d144028b3704da009c1348b390aa6201c400806705620a642de84fd050212f405f8d8b006626bc553855b0262023c65d8c89188a367443f863b14ae2b0c170863315c208f404084df06e905b6180885901f20cbc0b68cbb191231142af8a5717960b8429d8900804f2cdc4038801100a19dc09182b100f62d0c5a284fd040a1e8c5a58b390066023c5a18123168a200459b8673100e201403386750cee0ac403d82050f46083469e855b154e2ce42a98b4b053213f405f8cbb1912367443f863b05c22b8404089df063a009c59f838908d20f2c4ce408f8d72149c2d1862281032d0c5538033033a32645fa861d130a023c29182ef010217f43a98cc885632d0c5a28b3b15a21e5c58485b700ee2ce2091cb371686019c4028801100e243c0918a9b0bd9048e0338b430ce62cdc4878b3b0d7a160c1c785c5040a201405f8801100e150431a861f1b1619fc59c825d0b3619843e287cd15062a9c59f809f0fae06ec0918469145909b659b82051686201440088070a8e243c59d8b391a561af41368cbb0562167c33f86610fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x926124888b166d09263e582491682247c59c829b042234e214dc24916821f2c48f8b3905360e7469c429b966e0a040ce85c90492215413d87cb06462d0448f8bdf185610dc22084770b1e0a6a124ccf5166d08de04a8591049208da122c245097e16a247dc87506051f2e5a2859713d91c0610887008f8f171423b84f08e531f2c39487c68fb305a4355858307f10eb609983ac8b472d0c47f85a311f51ea63d487d917e62e5c3c1452b9b462ce406b852b107236ec363461185161842514cb830fb128564dd89a3133d281e3fa862b111d27ee5c186c693f32d041c58c14811338640448ca88e672b8c48f8ca48bef0154399433185c20cc459f86050bed21464288ace936321b44d288c0930f26f44968992930b26f4657498388d2117c4c9496581360284635436d86da1f645f98b97074d256e2a78d7117e61d244aacd57074d0b564b382d4888f111c59b434b8eea0d2a0abcb0702ad25367538bfe92473a9c61049099d4e260a476cea518410ee64fd83b8917b27ec74846478c8e0ee245ac6471d2114ae6ed852a87cb0f946d848af87ca36ca005c3e500150e061c08db091470e046d947b98702002a3b0c7610f71211e3b08dae8f53211c3d447eb908e25521b6c36d0f51099e1338b428f8b2ddc3e246a5831e1a920d9c1b31689005600a8c288cd70c443f546018b4a180230ac66b0c29183e3078986903305e4605457b976615ea36cc6d9104a206440a43938b2e0e4a445c3231771219648f848a904724ac47648138652281a289c5131689010e1c580428d2f1a5c5a147ef9c622d12343cae70d0d0afe18682be8fbf253459b40ab853e02aa3cfcaf114fd168e2d18b4282db165c0b6466992562a221a8c35116891126326866885071124141429b98fa0a6a3cbc9c119be267a3bfc9a502321afa3a2c92910c91bae2e18ca28dbf19cc3b885530dbe39446e946df96a21b164d189968c4b117c5054621954233ca16ac96b0c41016e032805b05aa1892348c281155910065fb8de7080236cc1d988451b462cf2331c4691459188651483b28af329dc52d454d88ca03a226ccd5707520e041b689650802335c3b084d90a9a354a0c4c57912ea06246ab83a90702368c6d88b3d108e25922dec6f113e115e60c48d5707520e04005896b1b4636c20c4c1890702211c4aa41898016368c6d8896b0be625d459e8de71672125c0c48b450422211c4aa8749052e0a040c7885504f6171451841899bce2ce40c48de716722e84673418986da25546f68ba119ae06222a7c36d12a915366d98daf101d125e59d8db91072210a233c1310106041222cc7630dbe1a846da445190361d8c351862d19121dfc5848035111510060058db312d507b628481ec8313339c6078188871b0e3445e43938b36223a1c1c6eb10662a8a1bdca9914250a4e348829286df22bc59f40ff966e1fbc4d880fe867b2a9c3a242fd8bb62d4454888e885770e4c69e42a9993a32ea152cd511a790a4e24b89228343208c704419989fa071a0c6c165031a2f2c48481c6810302045a04161972a14720afc5830d8a136a01ac035102103e6326895b10ed02061fb8cb880972c943104035806a2d040404035806a2ce44fc4035806a012c5a08cb1167101ae22880f880972cec51887010421010e21d8a14806b2cdc6318cbb008600d44088673017e3674035804b167d05465a0834700360c1c206866280d72c2459d8ac71955012e1708001160e2c2459d809d0b36012c5028ac70b8a0b8400081510a9a0e84035415196122c1c2cd80e880972d041c7836f08960fbc2848565007e11443878301067a012c0b0855e80d711dc0358d510a520bf2074cb3b013a0a6420d8c86808720446318ac708d2117c65d8d9d133a2b641708043071e15341d08b4102be269459f81650a522a4a021c67308be318c2328d9d05c22b1c56c8469133a32ec43f846708b200d440885c516122cec2cd80bf008621fc2e28b3916122b2455f859b090615e455385f90fa2227c15d8b3f0a1203a459f82bb05c22cec04e85810afa05441498b4f070600fc44d415189062ce41188ac300e2189c0cc8797055103a65a0894102ca06643cf87e90b79010e0218399116a2d044d2847717aa15e42bf8ac715b21194233846916122cec04e8aa70bf2238430e8299025a395407483830679010e22f8ac718c632ec000881103420c0201acb09167615ac40885c518c62b1c05f8cbb006a117c5438813181a010c59f403598c602fc5838b09167619cc4088cbb000227dc56385690a9e15ac10a82171b3a2a9c2cd81a1006a142c39f404397fa2d0201ac2e1013a03b420082e1013a0fa42ea80ed07de14a401a87df1146372c4c28b54806b00d404e856510120cdc5a0844d08a628144ce8dcb096a0dec021815105260a92200cb3f0fbe2ff40508b410126010a152c2a50801068665d80bf08d211946ce887f154e26742fc88e1113e18740d08b3e99572ff43808b4080870c1428e80430cbd318e5848b3b121e1bec52f4c5b82d2071a4f5c11102ce27aa2decb3b053216f411b4c578b8a30aa1d1c91f074531564d5899683ab2d041c781d485ab0b542818c5a935b393c5a249698ec6205c4d647d18fa22382334c6450fae25a433442c185821d32380c5c50e0131266698b42987f2d141ce85c31205017649987de8097) (q (ReplayFast.packedGroup 6 0xa045a0838f0b0602045c447259376268c4cb41479daa27740a38ee089272a6c249414791da051c49143dd8042007c00c8b37017a0f7236dc0dd0cee28ba1a7cbfd069d17d60c78281007905f640d817d030a338a26dce8319da136a11acb3f14de1bf437d81190bea28bc11a88cb14451b1604a83fb17550dce19287e5055a27dc1b94693807e14241688e648a7b378c29e40fb8a8a239423480fa89cb216c27242c19cf23a2c16041ed850200fc0f64111966e00fc21f82d102ce031c08843c5968200fc1e2462f966e2cfc21f803f085227aa1e6c7710799185e4dd86c48047008c010826082f705ec0be840e8c1b060c0c2840e8037006400d82608afb0efc06f80e181c2072a26dc27108e2054a242c44d0c110cd60178b450e561c9430c83350b6e31d220ec07f078d0df65a2877109090b3e01782ce86d32d1458487ee859f2d1459d8c75126624d4725423593622cfa10bc61f1532166c29d41b9837a06e210ac693152105565a08ec107fa1b6a071c9ab0f3d00be0178b3f0a1a2d0a01ecb41071e112c01f85091176137444a402f95ba2cdc01e802f1462266410d403d968600f42868b3e807b186c59b80e31682112c5a18a990a1200fc56e803d042a085c30e8a3103561c3c29489f709ae28041678ccf0baa2a4c47a857d11d1038e4608b43140a2b7401e8b370c3a08d47138617085227fc4fb815501c605dc56341559c4e055401f8812846b2d0c59b8add007a1874312836882ab187471389ff15321424502823502aa27bc3ff4369940a084c30e8a0b08d203746d58cbb0e5634a201ecb4306fa2cdc5a1803f0a120da451881930a1a343c01e8b3686fb143459f403d96820e3c22589f518e21b7c01e852886d32cec1b48b43166e230459d8a990a12343c01f843f03ca28143ae860d06060cb472d83150502063c63343699686079454c8add04262cdc1be88c1140a142401f8cbb01ba235c4dc89c306d2394c4b4862f09b50da6320890d06d21ecc3d787d3162907d645181f50839230659f8a6f10da269446088d3167e1c94480402f832200ba1bec81d14da0df256ecb37033d033e067831493df0cb40c789ee8ebb2bd43b1875d02fe2b3c183864506d10dce063837295b32cfc01f844b05b61fb45d68c02958f2a64305416b940a2a640f2860b02d617d24aac9550d8d1ca659d87630c9a1f5c394498799be2b1a48cc675130d2316320891911890e1e65d838693370c8c4cd46a782fa06143534ac98b6e265247dc11911f52b1e6a38302958720847644a299ae228a255fcb3b16262a0a556c21110aa278a551c771168917c60c985f0812f0ab404b83008f4f1e9c1614a978fae192407b4a918b6e2b9465240178ee2324200ac38f002e11f400a4a898646170c719414182820dd2535c74d12451c565a089170e2901b6036860894831b94535495f95ca257a4facb41089601fc09648b599da22d20a9ce7702a5245648a8c9c8bcf1c5c2f347e588fa1f920cac195032605d201ecb4102ca22ec01e855e924f247c2454153917a054a14dc6c705351eae4938c2a8f4f368c363458f967e0b6c4fa858e8a472d0c56787ab0f4e148c52088e6950f11fc5e54a7f8a5213c245dcb4105b6160c45d412d96820b6c2c183c081230244098812c8c23347425a436996722bd41b48b8d0c221e72273c6f909ce29624f6c50b14b925de28584fd0e3d256e48f8adc84df170c137494d92ee28b245ac271186a253240bc9130a5d1efe16d83408e9321fc3e847159a6e2d0231dc0350c751b7e27e8b9480df2a64037457d88d2282a212c469084a264a2b8c58d0afa15c2356c4971b4a2cf2343ce77116919ae2c18b9a8bef18742fb45f188ee19aa1f5c3eb17760fc22d4c303080a36d2293c29d1bf911065a084fd172a1ab21fbc3f7168510de73c87be87ef21fc55383f71676243c59b43f7961217c21c8c44b0d0d0cfe2c1852681670e4405942f98b86264a131ca971ae5015e27e805684c30be467e42498f521d246ab42379ad2256a0a9c271129a051e58d8e8a81ff19cc5be40a9886e17140548b41055e30ac59c40a9886e09a4131885501520f5c07f8c7f166d03fe21b85c5172609a40548465013a215407f847b02c62d1459b826105ce051c4118a56828f10dc5c9826908f6058c42a80a9013a17145a28b39166e098416c8dcd18ea354207fc4370b8a2d143b88b38815311041248673086e17145a2826904c6095c5c985b30b7e21545a183f7067e16a436f8b3716721dc463a8a57015210dc2e28b4516721dc43398c68815313f40b281c901a6174c4ca808302a603fc0548147169e08dc38c46df98fe2cda2d4c47b18fe2cda19fcb390b521dc449989350ce60cbc2db8c69067d16a663f8b36867f13f40b281c3148e0cfc60843f7849210dc2e28b4519a21104339826910aa0b9c16c83f716722e842d489351266291c59b807b18fe30bc7068041182116a65a287711a92295c7078c7516ee0e442c7c30110b23542220cb390882092433989c5132511065a184370b8a2d1459b83090b6e2e843c288f902d213f4627443790aa09245a18b390b1e08345cc820f042221c45a28c39168227cc1eb8673088210da1ebc04f07ad163e42a819d11020a0459b44bf82d210aa220ce510ee21bc46268bb7102e207436f44378fda2cda14dc7151715) (ReplayFast.packedGroup 6 0x51c02c8b41166e243c61c4059968628c459b819f03de051c021870100f60a5c04e885502520eb40568771187202ac5da8b3f08960b6c0d580590932020c1fd8469078e264a02cc05902de145c0b1416f966e28c40cf80ad028e02ac0f78bb5167e06ac22584fb0e021dc461c807b052e027442a8129075a06a402c888104fe058c28881cf020e16441228587060a37341ac416389f61c0403d81a909e214a40b881630d82157c4478ce105bd016659f82db09f61c0414b81a9041a2d2c29480b31c36327c02c858b0b0e05bc6f0823f039d07be27c8589089e0a12055ca310e021dc461c81a900f60a5c04e885502520eb436f84fd13c60a04144855f041a045c5c4834f1b9a35642c5858706a62f340f78d81039e02aa1a9ccc900660c04172839307d9067e056836d12660d4c49a8a371ab2206c59b8a31028e0a5c42a83ad16861c043b88c3904d2095c0cf8353176a2d0a0cfcb3f09f6112c16d87df033e162c1f1870102de1b0444743e3860a38ac0428d0509d604fc3d843d182060cc21b6c147146202b43b88b3710aa16fc2d9826900f606a452b835909a228c21acc98305e62a041ac851d0142058c598435985b212dc25a4353966e28c40a3829710aa027409485bf0b661c040568771187209a412b807b03521b7c27e8103022e2e2416c834f1ab219e42c38d81199200cc18084eb0f910d3e16c8a571306020417987a686631f9459f423f814208fc2a18232828f051c5a1419f814230520a3c147015a114459d4147968628c40d48b370dbe051c5a0828109ba157c0568b3b16120d3c0568b3b033e28c40d48b370502137436f8067028e2d041a9872506620e3c46586ae86a728c40d48855015a2cdc0cf82810dbe2cec03381471682045c395822c869f2cfc3f6858f0f32112c16d841d0a510cc63b886f1145639441e68bb715c2281a08bc1170f3e1f7a116cc830ee21bc45158969176e154c57087f50d9a268c4cb419f9462051c59d8b3716862d040d486df0502137421d838b0a021eba0a3cb3b015a249c5a140ad815a04465a282111462171442a89e3166d032e59f8a7710b502b659d81110736044459b8a31168a171442a829d015a2d042bb88050b060e3c5a1821904360204065851d1532375c2638b3e81bb06a428c83270f8d032e5a08dc905a62dbc1e883d916cd02b659d8b37022208b40cf80cb028e26941ad8b4310361d8c3728a771a2e0d3c36d891d1242262c08c89b9152a1b8c30280ad119e235c464852305c224e46e040cb94622d142e2824d16862a640a3817d10aa0a741d6881b0ec61b9468b83310356093442a829d075a2d142e281a904aa086410d87cf09da14a470d80010f920b444638d930a22145c06588090baa03742348117060a372c2c5857f174a39546a585e4866315d42c58ba50d4619dc65d8119148229944a1872703d221d453a82e1060e1d2423489c3022e2c5c11e88d10f41067e59d8111166e051c5a18b3f02fa1d8c53b8d17069e216c0cf8ba4845b2cec59b8111028e28c40be881b0ec613ec2858a85167e216c0c18ba512c61a840cf834f1685067e49b87e2828f28c45a281a90dd62cfc0a3819f0f8e2abc263419f94622d143758b3f134a0e740be829d0ec62ef412a8d330b162e9453b8606828f28c45a286eb167e26942e2839d1b26117c0be829d10361d8c42a850b09f213cc542860703062e944b1858b0d4215d461f82550432086c2c98bbd16e231b472a8a3b013e0f8c6e4804d121a34c400083310605044659b8b3b0ec628c45a285c503521b7c27e8901166e051c7138a3109fa0a040d4811114622d1454489c5167616b4417806709fa1d8c0d489a50d7e24740cf8b3b0ec628c45a285c5177a2d0c12e8a9915ae14ea0cfc7c716861014557889517b220544b48c6115fe20741a985db16461dfa088cb3f080621343cc83190221051e5188067166e0a040d486df168a171442a819f0432086c11680dd08d20d644b08a3103522cdc36f828110aa2d142e28067045a03742348359033e086c10c8aef028e06ac29488ec828f2d145188067166e17140cf821b09fa08641128aef1dfe3d040d486df050213747218ed5167620e46ab83a919ce0db40fa800f1d0633b46d18381092e259c6dc896f08ea0ee442a80dd08d2045c13084a313120b1c3b18e6d1cee237c0a38d2f154220b435a8e431f422d147a08ed516863d4435e8b9f1a163bcc76e8ec91d7e15dc389855f0b3623cc47f4961967e06ac29487cf09da1f22480cb410bea1cac402838f167e01f45a1821904ba039c112821691e717543e2422d850206a436f839d08be0d642e2819f053a0a041168bbd11db1f243e748e5871610a460648d395321bc448046178ee2101430b8bb7140d232e226843b0bbd15f615683990af90e967368b3f1d0620341d248c18b8a0da22c7cb41089600fc3b88c9b05b6286c4f283bf062e01fc2c74895955e146429d47af968210ec3d789f890b72cfc4d28606902739dc46f404b91e6012a2bec2a301cd14060c984dd08810fae2808b0c83e3157c1f540e796820e3c0c984fd0dbe160c04081611b920b4c0ea84dd03e20eb4073857c8fff0e64225852912c20c023f2c5290fd908d659f82351c8d1ece5a2838f0c3d1ebe2c58a2a8f4f35640598a5708f635423cfc44d1be91d763d3836e8e57))) (q (q (ReplayFast.packedGroup 6 0x2e0c519404d968a0bcc5a0861f0012160c02682d307b62dba026c2f316862d0430f84ab009a2cec3b18009137a22141f083e716f20a840918a9911d100ee5a0858307f201cc23b8b410b06112c27d82db117627d4294896515b60e1401d42f396861b9454c8a5882f73b740bd862885db08cc7b684310f7a0892122cb0504890b3e7a889d884ff3d1413f42cb9d0625f42388646848b275469782450dee105c7b687bd04690abe7798780855335c45f9428f92923daa144cc5d1eb90a1640f89d684ff207c7ae426f9dc63be2134cee11369095e7708ef884ab1ee44b7400b801625ba123c00b12d509167cf894e847f3e7c2c242359f3e2cba119cfa1129d08b67d08584844b3e84597421793260bb44ca4091943e0242056c2ff015903ee5a380fa842b2eac29e41f38f5a2d120f6c18f03d907be40d86a683cb23145a041cf8ed2257a0e6c38f0ae1014623b8050839313f44f641a98dba38f20bbc177103106862d981ee833f16ac1f5417d82fa2ce20c5c26f168905c60b1876082df0c341c6416b916a136a0b1c7a9108d024624c809108d236fa06fcb3f0852142406f82810c5d058659d8b130ec6132c4178a4313962a6444284ff03161f4443a8b0e808f04cc023810881c32cfc16d85830fda1424070415f828232e20a3c017172a057c3524129939607cc59d8763162604a2070ca870629037e59f82ad0d26031a061c0c3064a2d041ca843b055a160c68e80c7169a0b2c16980df00d20f044f480e08287196c4d94017802e16f2071c5090f7d00be59f8e6d1025005e00b802f0012170c1be402f80120df400480171686050c017814701c621f454c88a10c15050e00b8009167e050c5a18335110a2a644de88e081c7038c00b80431681051e1ca899b137a221454c88e0825b151439888e881c7005c00480e30b860df2071c01701c604b20a1c3251556120c187412d80122cec0968143168a2c2c5c7414380122d0c0178885153226f4470412d825a2cec0048c43002e2d041ca843b147504b659d80091886005c194836682472cec5898abf0245005e00b850d1685045e2e28aac82232c0455b40178b7a005c5a141038cee337c15440e98ce6270437d86fd19be264a00bc009147e2cfc0748b410012005c5a28b3b03561b543ff40e9801228142ce80f281cf0d7c0d5832f167617a445684ed075a02744fb87a104660c5c1688e23048d038e0048a8906f902b60d08b3a810f14d44cf4059968a0e54335400980b2021c5a08ae71686002451881a9123e30e462b8ca5090612042b48b3b052e2cdc388828104f5021e518800917822cdc056807b10b203745a18bb5010d037659f82db0ac902b65a18059010e2cec22c8b37001228c423b8de10e3216dc184885900fe0e445da8b3e810f021c0048a3118722cdc05680dd00f60a0403381a917821b7c26e885908562714465848f1a9e305206ecb37015a01ec02c8a3100ce002405d8297050206a45e0847908f621646e48d1505e610ac0b08425091e3732056cb3705022d0c02c8771010e30e45188067001206a459d8de11612162c6708bc10dbe13741e28c15167e10ec1164087801211dc51840599462002423b8b4480132d0c0568b3701ba01640438b4101ba044449280ad166e215400489e304221eac5f240dd815a021c5a08b37001228c40d48b3b06d21ccc0718009010e2d0445080dc81c72cfc68784fb0f32213425384a90aea00dc10d8a7e81bb281456340ad810e2d040048a310b8a0abc63a4087968602b40438009166e234c02c4087968628c40568269166e01ec1e88a31015a1c045a2800918ea2b943b888b30b6616fc1348257166e037451885c90e022d1463a8935126628dc3db86ab0152038c42a8d5904d21fbc5818af90ee230e44608ae51166095c0338a95010e27144138725175e039c17e408781d2027404389b7090a37d206ec701168a356403d885503521b7c26e84fd00ce040c2af80dd060a0b646e6849d094e161c21581c90602360417283ff02860c2a073ca27163902b60568b4281bb02ac08b40ad80122cdc0738b3b194e2b946f0876309ca04b459f80ad01ba0b3c54c828115ca2cec6f080350ec613945848da1194e020442a8a31035214ec08b8379060a1b7c3718214825b112c09685f481bb039c0048ae516762cdc42a8a311bc200d43b184e5194e02b45e98b3f1a9206a416784fd050203740f28d6f0de20cfc3e78c850dc60edc2c685930e120a3c26e84410082306464540e781ce28c442a8b37168a02b44028219043609541c784fd044a0cc459d87630352085c0e6825d075a002422581ed02d61aba073ca3110aa2cdc5a280ad100a086410d8255071e13f4112833116761d8c10b81cd04ba0024687823501cd04b63db812c825320bc2a040ad9676002451885c506d22d0a004c0091462019a004c009168502ae4e28bfb1682232c6a78b868013051c59b81290012016642a8a3113c608441078c391682278c106833080132ed459b80ad1462051c02c89c517f62d044658d4f170e1c0409480090ee221540d486df09fa1a94529858714ae24d449980ab13c613f40f781a911ca10a422e84550f9236046ae8b4a81573154055412996862cdc0a38a31015a171461c8b4100f6016400485c904d227141e8899318aa069c49980ab8de20f3430b40599462) (ReplayFast.packedGroup 6 0x5a056c1f315321ba453240a796820e2c5c340a599ce303c0b84097841a134a046cb4512562262010c9890041022e244848d085501b6240848300d901d67ba82ec80df002456a406d8e221f72035ca7101c901a631e8b8c80cf21044e3826280c716bc2c0857280c313843ce40599eea1ef202acf6d09e901462c18af6808f19c44c9403d8f121e7201dcb59167d00e62ed88c2806b10fc18a8432803b3d4437b401790e60aba004c01d0012244c615801d0012005c4e086730072244c17c80170012007401d8039002e00745a1803d006a005c339801d0012260406f83d2807b17c40b080088077260459f4035803a005c713801700122d0c01c8477003a00d4339811d0ee6144a01ac39b167500861638244802f00ec01082a3168600e4004801d122626f44428a9905620bac3118091167e26a4284803d0072007401d800905622cfc0d58913168626f431180210546221454c8091002e00d423b881b049a011c03787d10c3a01443b686a101ce3512028c00905622cfc1e9850912260bac54c8885054600d407981030002217c170893f128227dc2cb809d16b608c433387e906be323c313823d0e5e029a01ec193007e2e546638aa90e5a01d455e8c02807700e40108009168600d4544806f0c3a1892010c039003a2d0c59d8021008e13f40c98b950012244c4de82b105d6188c59f89a9007e00ec0108009003a2d0c59d891305d6269c58989bd110a00f454c876315521f4442887b4808f00245898913049a345c554806f01e626f444282eb037a245442f8547127e25040f7830680432d0c0048b3b162600745c888851532008401c800916861bac01a4021967e096c7308020807700ec385403d906214e201dc13112260ac41758b3f1352142401f810100c22d9c1aa833880732d0c408402184b60e1a00ec009003a00840288477154500865a185ee803b2d0c00480350042007408b4021801200e44e08673168200f456c8b43006a160c010804700b201540238b41007219cc00489c1007600f45a180350042007421d80c300d901661fd8b6080ab00740048b43006a011c5a080390ce6270401e8ad90042160c02a8191055a2d042c1843b00d20b4c4fb80c7011a2daa02ac3fb16c1011e00b803b168200245a180350b0600e433989c1004201640238b53125a24a42028a5b0a16063c5ca86a4808f2d040048b43006a00f41b9801c807300744c6803c806b2d143b880ea803b2d0c0048a4d003900861ca8cf8803b011c01d803d1682005c27e8d8b1686007459d8763001224ac52b8719182600d45448e35033e00845708adf08ca02946568321007200640338a8b016e32fc03181650ad6174c0358a450871011e5a185ee807300244c982170a6a02b404f88551c0d007601d803d002e2d1400e84fd1b1600e4010cb410b06008402c818d09ad00e65a28017007600f400e8b4115b2064c27e800916862cec58980550e52067c36f85830ec6147402386770cea02fc01c801900ce025c0c984fd0032019c222808308d6147c4948cdf0b520cbc0b482bb0ba6071c256808b1b020ebc0ac80b4812f04ac04b808b072e0eac152404780762d1401e801d15122d04004819f0b0621ec22680a50032019c05b838f00c500e65a1800916762c4c3b1803b060a27a40018039191a16a4494885d008e2ccc18340639682020c27e819300aa01a430482d300c610542088d3d02ca071c6c0846b054e2de2052c1930dbe13f43524097817e2cec589812702560a8404f83c318620b8435d8102803b2d0401e8b450b06007401d818f172a142c3788a5a803b025c00e82d903a9025e02a8b43001214744ed809f10aa1a5202ccb4105b2057a01ecb430012025c02c877101fe03ac01e8a1880b32d0c0048097148619cc44289bd153223a401d8b41002e2d1401e80a50ce62d0c54c8b410012062c02c8cf1085a1e5c3f688a512ad029626a80a519f203a43648a6509d622943f6409796860024037861d153222144de803b1682025c49587710f4a0654075812d07ba051c3128b3a812f00ec5a18009110a26f454c88e900de18745a08017168a04a40d98b4516820e642c1843b072a045405e805901c210b421385b911ea27fc32f8075012e0b4c1ba84df0936053c25641b38afa0292094c00916761fea052c0a514bd00f65a18009153200ec0948281031e00f459f40a592322a646788885137a23a437e840519be298c64e899d0a1617ec17d82f480db2d04041806d0201019e00f8632809b007c01083dd18bd00ee01d8ba10076002400b804d168624ac5a0877114ae2cfc16d844b1c02014427d80671222327c04183be809b013405282a300aa119404e8b78814b00ec5a184511675019e49580a4809b002401d804d125626f40338b43025a17240218b40825b264c052c0350365019e01d80090ee22cec5858e05009a2cec033803b009a00244958b41137a188c5d8829d07aa0e541fb8b43110a029422c8047130e1abc1a3853702590136372857880770bcc01d804d168a17145a28b41071e1b22026c39b167500ee5a28b41071e0a741798b450b8a002401d805505e62d0430f846507ce2de201dcb41168a0e3c1798b4500762d042c184771736171201dcb4516820e3c5a282f30b8a00244de8b43168a005c1798b410b0618d40268b3f08960b6c034803a80e7)) (q (ReplayFast.packedGroup 6 0x8740b685e28207040c6aa42a584fe0b3c10784310547089402c8f5116d90a763f98e3b07690a5e54d8ba31406189a011c0230c1a1732144ca6b08e2075a03ac4cf00e909a61fe81d884c7001c31442559ed208f203ac9d900e909364b889d9041e105c1128d13045509261158224800f183c1498e79000d01ce3f58073003d091611b854f145108fe7b7823e845b3dbc11640599ede016211ecf6f09e908ce7b6822c84573db402c42219e8e3d5a10fcf451295085e73c88bc841f3dd411941f3921209a20f7c65b04d107b6251898883d724244c441d9921226ca0b1c163101d075e4108922839b208476541318e9a3b2a07fc131167501363b180fe80330064026406d978a01b2028c051168906f63be85a881ab20b406a40a789fa029a031c063168906ce4fd87ba835707345a24195908a0b541654193856e1424543830083232a7c15c418f95420ed452c418d833a29fa0c5ce0b01c5039e07383ba82472cec414812282e30ed419d830282c33b541fe8b04820f0a8414881070f89057e59d882d0de204b20aaced502a9039e073853282b32b445a2414f968a353458488530dda16dc1a8414782c6370a09dc6ed112104c6232841b0a9504b65a18a9b049d04a62498b42824f05b455a411785861e8c18941038d0a05b2080cb3b0c9a1f5c37940ff96261af441682e281e7214c1bb83b481d73b541fe89c881d302a442940e78046176206cc19701b1039651e84a481c3363437a8d6e81a335f45b2871b02b9030e2068886802f0b0c00b40bf8a0a12b4259813b09720c1205bc1d3117d02d606883d681570a842fb40a78a161c7a04bc0230a5902561608ec881232a9c35e85dc80ef1acc4b9406f9eda0392029caa114e21782025cd0d19662dfc3288872805f1af4553861b10761772010c6131b09007e3f58248801301bc5a280090502063c2d080bb186d0026017802116822b64004801f052e0a040c7806f168a2d0c54c898d034e014c04a808307f602ac05f8279041a012c6ac89330cd22e1c06185990b220884222844f1b0202d407881ca80a702ec0378b45005e00845a08ad9003e2d0c046898d034e1e9454c8009052e0a040c78c370d1a09e40298d591266030c26e8b9516ea157c1738dcd1046029c5d583f50b0e1624231836306ca08ac0f540538012007c140818f052e09e4106806f168a30dc5a08b43011a01ec0108a5700ee0044029802480ef007c106806f168a00bc0108b4115b22d0c4c681a70f4a2a64140818f0166359404080c31ad50086140818f00de2d1401080770b41008605d806f1686023400f80090502063c3468021012213ac68a4091804a2d12010c009003e0a040c7829704f208340378b45186e2d045a1802107f6025454c8b4b01660b4c5b785431bc637645f0809080ef02ec61b4021817601bc5a28021167e00245a08b43011a1fb400f807b031e025c012402181763d44406806f168a00bc3f58009003e2d0c0468b4100f63b043d28e831dfe0a5c140818f1bce30dc34682791b4608341c080771aae13745ca8b750f521ad42af8dad167a0b54422897d0cb6008401981cb016e13ac0ec8c1a80432d0416c8ec1011a2a645a2830101660b945b7858b0a8637841f68dbb043e370c6e780d709b6008427584e30f9102de0128b44814f15542a18dcc80433dd4509802080ef00240c7801f05021a340378b45186e2d045a18a99005e380426484eb0dc21ba439b85b718662b9468a8009003e0a040c7829704f208345a0807b060235942ca83df075900be0178077168210ec053402f80de2d145d385a1005d01de0378b45174e1682017c06f168a2d0c3d28a990012007c14b8281031e2e041078d770b8216d467a8ba7168210ec70e8bed09ba2e54352838913f20b64042858b0b0e1fe46d084c514fa29cc0178b4b05ca01dc217848f08aa075a03bc2e500f2108c217402f8502063c0378b45006610ac0e581691b021e6c3ce8349055618aa00fc06f16762d0c0178b45018e2d0456c80e101ce020c3b48b091b4e223c2c583fb196e020400f80b706a224cc49a846110760ed446c80770cfd039e0378b4516862cec06387691612369c447858b01020a040c780e7005e01bc5a28b431676031c5a08d2115b1039e5c48977172903860378b4516762d0c58480c7005e2d041a8888b126a24cc67440df8fb6324a056c3e5092d012e5a08083182e2e1c60f80b2805f01bc5a28b3b1686219459d80df1686038459f880d1cda01bc5a28b091d061da441c8db900120a040c78b831bce2d04760888f0f1e0d446d3858b1e821e940468dcd1daa0ff40568d5709ba2e541d48305182a157c12a8345089a10ec5b785f31dfe1ea44be88a30cb6125c4c48845058e0e945828d2f005e01bc5a180df168a2a6459d80e1167e02b40258b3b0ed2271441d8bc88097355c21a402f8e2e311c0178ec91dba34347a282891752039c1708b3f1ec619ec24f804a81cf03944a589470eba21ca072c2851c6d02b653b80ac81c301bc5a28865007e01bc5a28b090ed22d04225888f1b4e162c16f8c7307621e940f680e31c160f2c37f80ac80433d0401040df80de2d1459d800916862c241a88935126633a42758c2680433b541fe8020818f2b9c3b48b0912b5030e3f084c8812f14a42758096817b184c07d40b781761474293401786de) (ReplayFast.packedGroup 6 0x166c068408b9e82187c31a859b033e368c673854f046e075c0fa868703d62e2c1638a6b02c234bc37b89d9050206741028dfb0cca07dc3ed83530a0e08cc3a78417044a01547b48b6d1a1a3b7431481311d820dbc0658955058501b60ce828116762c2405d86bd0b8a158449d82051bf635042ae815d0f0e02f2027caa10c96271406682ab08e5000e0018b431022002400186f1167620b45a18ae90c3a21543b18c3b168a0e3c2e286350246099419388f91139000e59f8b3b01761194036804f0ed22d0c54d86bd1bbe2c24365846112ee236c670828100062cec3b48b43161236844328ce101020a0400486bd1536119405d8d49033a362c485830301be05642f682a1040a138c069816702ca14746284003829e214c37c8561054235043e2815d0cde0fec00185590e25013e0368f4108ca02ec73680091ad22cec41c8db90016379c2f98b3f07fa3b5477f8b4516863d4454d810706be339c11b82450d5a21143238acb050202fc273847f08fa25dc22b804f011600cc64b8f6318de09846d18ac501ae1a1c0f682c713aa083c20b822504561bdc697816114d610dc1618cd706a902fe0048d6906be339c59f8b431596355c1d382811cda2cec41c8db90016379c2f98245046e1ab44228647168a160c7a080bb181e0ff476a8eff017e0a8464085610df2065c0cd8a5b08ae142c16984ad0142368c0da8261158a35ec06b86c70d0e0b0c0f68437058e008c0b082ad039a335c1dd40bf968a15dc2c9859b035600241af8b3f16862b2c6ab8e6d1676379c35e8a9b1ea2160c1c78f41017605b404f836304261d9c2b785af017e21fc6b640bf96862a6c2c18d61076a187452d812b192e142c0998c6d0e2602fc47f81670baa07c21b1cd6919ce0e9c59d88391b72002c2f98245046e1ab442286470d7a303c1fe8ed51dfe2a0c06f81f7081e1d3c6cb852501ae1a1c0f682c713aa083c20b822504561bdc697816114d610dc66b831e86bf2cec0048b4315362d1405d8281033e15dc273847f08fa158422b803319b5067e41d8b430d7a2a6c2cd816d0c9e19f434286891ac221bc4c94107968a0e3c2e28d8b024501b659f8b3b00da03845a1406d967e119405d8b3b168a0e3c5a18a9b0d7a363450986f90b8a24ec0cf8d8b17a2084c10c821b00da1f7414f887105d213dc08340e18ef60382181cb3b0ed22a6c58483030d32308c1a881590f2224cc6e286b6828f339c11b8d6911ee051c60e852486b3010461789f286ab303c3dd435396761af47b18d970d2e198c06fcb3b0a0e037c640434f801235a405642278dea089a1a4cb4504221a440628bda811f29bc1408bbf1676002454d86bd0e8a2c4c05d8277066a0814109808e868b2d045a180e483c32d0c54d8af50aee20142cd821313a2312450481e083af08dc0eb4069860e2b3c03442278232089a1a1c281033a24ec1028ad2867f269440b41d7897a24ea056cde7108a368c056402394d6008c0eb433b967e2694431822686732cfc29b878b1126184c68840ab992e02ac64043358df22222198cde701ae368c56241d18d7a2cfc53b8d1703a10c9659d8b130d7a19340808d410f810c8659d87d7179e0674140893b040a084c10d82190c6e07dc438809f0b362ac460441bb85c221a43c6830714220a840dd43138e820a846cd41d1967e26941898869109204640e84313860e175c55d41d1967e074417b421f9e82087a091cd49095501464de8122801b02ec5a2889700a200346a0430d9daa0ff42b340bd813e02f2091c10116761af45538885145a048c5f4430b835e06b422b41238bf2292409185da847b281411e4303967620ec62042ff968a247c60242df817630f41068d3c8487227c475423f9676090c7b18f6511fa1ad45258a4f068a08fc516423d98022f9a118caa7061218640598214845b2cec14c809d0461087e10f822d082e089416f823c82b31bb437a8158846b09fc7a8823483d73a0c67681ea85f731dc1dd4243907a156a11fc9b90ed21b3458b8829188108d611089d9047e08d420b413b8eca03ea02ecb4500ba04ea04bcda31b762b147418b3b16720d0c5c5862919fe340c3068243012d0a3e0668b451b7a1d442a9882a82772d14572813b168a36f439b4097812a18a404b82c2846b08d411e8f6905f60a3a176c6bd05d90bf6204809485f7344c7a04247915e091a039c073115d091612288ae8417179c29540d981b2082a03acd2f12e201d2025cebf012a3b74137804b04990be676a83fd03d620fc0f6424d9a5e0932025cebf00950bd64df8aa485372c1412b8ee91dd62dfc76e897f0e9e0a6c314424d899e0932179c29901690bb63eb8acf10f2168a0f5ce8303d607b42388b8a85133a0c31c828885d72c1415dc9d51a5e1bdc107822b044a105a156cf4107fa3b5407582ac81ff2cec108838f0b2e03fa126c24d05750afe21b8ac285773d0415141f388fa0e7c15f41d983b237fc0f942a599b21bdc15289d905760aba16fcf51051d00767a080db050a083c2188225003a08aa16cc225098608aa156cedd05590b3e10c821b0c010ab668682a280970ab40c0804a854709fc167820f0546105a160c6191ccd0aee7748eeb16fe083c4bf84310493365c12440959d06025215ccf410549094e4e18252855b3afc5a08d0d1622012e741804a85572cec3b38d3a854f)))) (q (q (q (ReplayFast.packedGroup 6 0x2b141028ce70b3e061c10982c717161cec1d386d30c3218a4101829b02323b742618d2f03462a3c31f8d0d050a05a4539827f043e070c0e3894700821d4c4398a3506de0c1c56782c303ee215c07b86c715fe079c4f080398d9a00e202ecb4300122a6c59f8b3b0d7a067414085c500062d044d28861180e24ec102805d043a07745fe8b3502e605c202ec5c5167e000c5a089a5180e24ec1098b3b00120a040ce82050d0221845a184fd00aa2a6c35e805d14aa29a4539873b17fa094c0f48b1701ee1f340ee8aff166a1b342b1875318b501762e28b3f16822694603893b04262cec0048281033a081454d86bd17fa0ce43eb80f70c92388202bcb3f168226946c68af510da29bc3bd80e5044d015659f8c9480a32cfc00180111681013659f8dee800701445188003009a01444958027137a264a028c003168602345a18051011601440268b430502214c0018b0716761af405d8af3066901464878003009a2d0c59f8b3b0ed22c1c4958da903222b8402b8050809b2d0c026805500b9013602e8b430bde00240018b3b168601746ba882d0de22ca402689db0c9a348c54d8b3f16261d8c3da87d30d7a0bd4013874710f623fc40e89a30d85020659d874f0222278202ec05d16862d14040808b95360a0405d82990ac21be452c4081921e2d1202ecb4300062cec5898b45167e2a6c02e8b4315362cfc59d800301762c4c35e8b450502015c579833514b1017655489bd0f0e017404086530ece1bca040c9bd1536339449485fb14c5017605d8b3b0b8a0d0c1928d9e80af0a040048a9b01762cec58986bd0b0617146c58d9b09fa24ec1a1808f15e6242c150821304360cd41698b2905c63964308404f8d1e22c2008c9bd134a244c4ce400380122d0c0088b3f0006013c02a85ef015201740ce87a5004e0a0414c809d154e1dc442a807b1bbe1bc439f806f00da0cbc0bb86b902d2015c21581c710b20d2c05985d30a86028c2af8c8717de22946fa406f80f60c242ff8041116e30bc6c889951bea0c04172882280db02745538c450b6e2b244c188a50275017655386730c360e0c2ef81a719e629e4453861480ab2d1438085ee8023000c5a18b3f009e015405d82990022009461e820d04261a440ce87a505022a9c04e807b1bbe13ac271805d0dda1ae434e816900ae174c21581c7169602cc1a580a30f92150c345855f0c3a085202ec0091ad201546738b43167e000c02780bb053201b40088ddf1aae0e9c0128f411bce303c11b87011b461a442718eff048a2cf44228c3d04260bfc76083a502c234bc2df83fd1daa203473682470be63a0c4be86d103da0b1c0d0805d1bbe08341098025033a1e941408701013a02ec584876b045e088c6d085b71b9a08c428380d302ce26da02ecdbb012e3b74686823502aa0dbc66b8d6906aa045a008c07b168a01740088b1880db0154001829901762d0c03d80b508ca1f9c02e806308ca02741088597071e03fc16e81570baa356a031c07b00ba119404e829901760a0403188531a9a1be437685b704f20d445a5859b1199018e14c807b1a920b7a02ec7951689015602a8b4516862cfc004806d00de000c5a18b3f00aa2d146ef897700f60174140832f0dda1dd435c869d097e27ca02ecb43167e01545a28ddf000601ec03185b7120e069c02e83de80df12bc310861b138a069c43f88f111de388453988ab15660a3a036c0251689017654d805c80c70c241ac8ab280bb186c4e28d8910fe090a02acb4300062cfc38088530e3e1bb402a838f00061c0459f8b4310a61bb46a6876f15961c7c28586f90b2e1b14012838f0b0602041408597042201ec5ee891b0bc6018c00880c5006610ac2dd8b19039631bc248828d060a08045124055895e188443f88a51802330a027cb43167e363437a805d167e2d0c54d8a130e02000e0048d69167636e441c800300aa007c45786ad1686013c3b3876300da29844e280cc809f2cfc00180551686002459d8d691542007c45786ad107236e4027806d0de22962036cd69167e00941bd8f511e8202ec4068e831cda002c4ba897d05020ff476a8eff1bce211436881ed058e339c59f837b1e82303c2d88d57101a3a0c7368d6919ae0de40a380d7171629ac0b08d2f055a1bdc09889d906de083c18f841716ca0b62027cb3b1076013c530405580062cfc59d800916861af402a82130ed22d141c785c50c69015602a86f1105a2ba461d861d168a160c23b838f0aee34cc2cd816d04ba19940fb809f1299015659f8003101a3a0c73680091ad22cec41c8db90016379c2f9897d168602ec7a88aa107fa3b5477f805501c2377c4328b0900e63d046ab8ec1025233846d0801f092e0a043c18d630102211416385d9074a14940b080d71a5e2e2c37b86291dba34345b6806d1bc201bc5708379047d015659f8003101a3a0c73680091ad22cec41c8db90016379c2f9897d168602ec7a886bd07fa3b5477f8b45071e17140458b450b8a2cfc001880d1d0639b40048d69167620e46dc800b1bce17cc4be8b430176303c7a886bd15420ff476a8eff14de3634373896d0df22a746ab800f050202b46d1868703d62e2c1028a6b02c234bc26789d5009e339c66b8b45071e3d4459f880d1d0636e41fe8ed51cda35a43dd82c306de073476e8d0d12e208cc20b822500aa3da4110843d0c3e) (ReplayFast.packedGroup 6 0x1af40158a9b1ea23b546b480911aae339c1d38245046e02ec60780030f323d0414088391d7e2d046f38b451dfe274c2008db9092e0cc442283b91b46028c41f82b708ca07cc167860116c62a7404c82a10b3e17dc095813309861a7c66b8d6303660b1c161821704e201a405e8262819713b416b82e701da14fc1f885510281031654d80bb05020a642cb82ef0ac2321c30e86f902ce1ce43678a5c800f35a4122823705aa2cf442283b9074e3d0475f86c70586085c13880a90c52335c00340bf846e35a41228b3d032a3d445a188451daa3d0475f8eff09b607bc05482c7012a02f466b829281473b547a08ebf16823bfc26d81ef058e028c17e80bd9ea22d0c76a8f411dfe397c72b8b650986390c17540a39ea22d0c7a08eff1dba09bc69780a3057101a677f8143185a01a205acb4112262bf44a8826c81632d0441b8ebf1dfe001c3148c2d049a34344a283bb002239ba054cedd1d7e2d0477f81ef04de0b1c697824d01471bdc68689d91dd23bac5bf820f12fe092420b409781760adc1bf409180561b745508a58811f02ec140803f1162019409c8449016101a616382ba80572d1423b802a807713ec06e87ed062e242a01bc61d0c3604dc092402b806e00ac01d4055833a140c01f82810896171405d827708ce086410d8529109d00ee5508b450b8a0e3c63d8b3b000613ec2bb880501ba2d0c10c821b0f9e1af42948a010baa237201bcb450b8a000c02a8799006e084434880c5034900de02a8b431676000c5a2879909f6067401f8cc91c06059c2e2800915420a045a086bd04a602ec13b803b040a086c0f4852914fe00dc16882d7199a148430e873513fa1d4c3ac844d040e04ba02acb45121e1b745a18b3b033a000c01f828109f600ac5a285c5017609f46cd8277053e061c10c821b0c3a29fc2948661199a13b41688d8f1b26114c0a2402b80aa000c281819d007e3324140808900562d1423b805d96822d142c182db0506112c1c7857703aa22ec2c981fc80ab00ac5a08055168a17142cb838f00f60d2202ac02b168206845a2858300060b6c23b84fb16860674001803f05021b7459d8b410896171405d8d9b04fa09dc0c3829f0432086c30e8529199a29fc1a0839702962892028c1691c0500ae5a28477134a171401582110746301c57d81af035a0692015c00900062d1401580bb035200ee490891d167611dc27d85c50f320a0401f819d12762a84102821b0a5229fc01b82d10f9e3334184861d0c622d0a015c00300760b6c4d2899d08d2301c4838b4508ee13ec2e288050432086c0288b4508ee171440282130aee166c59d80090b062d0c35e80df0436000c10c8529154e0e3c16d84fb0dba1f6419e8e470136028417686f30f9a1e8404f82a1051600ac2b0830505920c2a028c037031901361688036807726946038b450b8a00ec109893a80772d0c4d28c07168a11dc00184fb0b8a00ec4d28c07133a270c0f48995168a171402682a117a101361ad8b3b00121af40268aed0bfa1b741e7404d80122cec04886190c2626945fe8d1f0dba06c40ed82bd00d100ee3cc8281007e067449d821b14fe00dc19982d71655000e026803b0ee2000c5a0891f15ce2cfc4d289950c762d0a01dc04d14622d144878b3b00062d04028891d009a00ec27e8b430073067448e80091242291c59d882d0ec62cfc4d286bd04a62ca45c283cf037a1cfc547816914e6313c0e380410ea628d471c8acf10ae07dc6fb8aff03ce00e45a8403b905a1d8c59f89a514f600ec65d881b02fa1a84593818312c501465a18b3f00062cec0048b41134a241c026899d137a270c0f48995100e19d433b846910aa20b45a286bd14a22a9c39d861d11ae32545fe873f014e2a3c6b68cbb037a0a040ce8a73065e05a4704842b0e06027c27681fb16a901360018b4100a22d1448f804d167e015443082991686214c17f86f918c901560018b3f00a22d145a089a5123e0134603829905fe084c61e405180a2015402e8024811702ec2a6405d80ba01540018b41123a2484672405d967e0134028800316822694340890708d2027414c82ef180e165c1088aa105020c6c2b081970336139c2d384ed0b1614fc64383ef0baa0d840ef8ac102a10156026800316822cfc2e280550e461a4202ac2110b2e17142f1839f0742316414c8b7a809b000c5a08b3b009a2d143b482fe809b000c0268b411676247c2458b42809b000c02a804d1682248448e8ce480af3afc0a98b8b1d7e2d04582825702f61b4a026ce6d1bce00246b48b3b107236e400585f3167e000c5a089a500aa241c6738245046e1ab44228647181e01347a080511daa3afc77f85b11aae0cc40a981ef058e368c66b8d690f760b0c15f8edd04de34bc1518d0d19662dfc20382fb10e5015659d80031682015448f848b1685015659d800916861af40ce82810b8a000c5a08a9b00ba24744908055017609dc1028e4902e10156004800316820174490891d076a2cec5a180571e8201446d184fd00aa355c54d8b3f0d7a39b46f38d69107236e400585f30b8a06741a7864705023b544d28ebf1dfe022c0018b4100ba248448e8b4300a2015459f89a500120ed454d8b3b0d7a17140ce82810176119410283211ac21cec2fb81bb14c2235464b841f1441022e74183a5003e203405d8a6104a6366c13b81ef0662)) (q (ReplayFast.packedGroup 6 0x2d045a18b4508ee001c42a819d0006140c2e2803f0502002459d882d0d7a1bc454d8ae90e761874330802304a21e643e181ff09da364c014827b0aea0a7c2bf8b2d18da111a014c4770b8a086c3e7804d14fd008e54d86f10e1a2992008c337113600a4050872c800f001c008807d1675004e10d8012802300240038b450006004401f82810176336c2b086f916d100460088a3e80372a843a58be3157100465a28023173a00440158b430006006c01f828113e2387402486f90a1632843a18c6f092a0172011c01b0006001c6738c0f09b2379c66b8d57001235a40398163108a20e46d180a501ae0ee414080bb0022108401f89af09d21e0c5a2831b1b7206cc161821705f2379c607801b1aae00246b4807302c6211441c8da30f062d1405d831b1b7206cc16182170022001c0158eff16863d4454d86bd004602ec1408007168a000c37c8a9d040a158410c8113021a00bc15b80970a36155c0b740238f2639bc21b802302c201d41868ad9052e0734741887901cd00be0048b430d7a00ac54d8f510006006c01f82810022001c77f828902fe058403a830d109a072c04a849500423b0456781e0803700ac008806b168500460018007168a004402c801b002b142401f82810f32160c16d844b071e00544fa8ceb0b4a072c637818a8037002400d802f1685016600d8007009f0024310861b15420ad441d8b430d7a028c39a87670c9e074c03e8e1e80371fec0048d6919ce091411b80111d82001c5a285831e8220e4001844b0056379c77f8ed5071e0ff45c38a531b4627d463b82d5167a2114027800700223b040048d6919ce091411b8de70006368c16a8b3d108a112c5a2838f170e00ac41c89f50035013e6ab807d009e0e9c6dc8e830596082c363816b1ac60b0c0b082c7012a0ab200dcf5116860ff476a8f411bce2d1477f807d1b722b1406b83b91ac60b1c00d804f8b060b6c027401b9dfe3a0c26d81611a5e1bdc4ec820f082e089411580590d6a2db400d830d0c522e2c5658e6e802301940018281000e02ec00882b115b10046225803f08ce0b6c00889af180604e42248d4b15522d0a032c007168620e4015800900ca16b40518ad9134a241c48e8ce880cb2d140018509000e160c16d8a871bce002467382371b4601f46dc8ac501ae019400a82b708ad019677f80070012339c11b8d69048a2cf46f38195108a000c015806480fb02ec5a2838f04222f1c14c86d708fa2c62032c44b007e0a0405d8467181e339c7a88b450b060b6c7a08cd706f213a447b86b51b4606cc161821705f20b1c4ea820f082e089411586f71a5e0584144804f802a064a003cb450056001c5508281167602ec14c85610df22962023cb3b0b2e084417984ed0115001e0038b41008e01941408003007e1dec32a89c11076244c30d887d0176013a032c0911aae20e46f38cd700ca035c6d180a480cb2d0402388371d7e000c015800715ea01f405a8e6f0312379c6078ce70122355c0048d6907521e0c15488af050200fc05d80a919ae058c42283b902a6050c5a28b9d01323d4c4898191107226f40c789f103d226743b386f9089a269c13c808f00ca0a8414c80811b72368c058407d981e002414088391bce2d144e98db900fa00ac0488281000600fc0038b4115ea011c05d80a9001235a46ab83a90f060aa42008de7115e2d144e98497108a0ee441b8ebf016a39bc0a98143031e1d9c05d800901220a0401589f10df2081402389bd19ae2d144e98db901323d4c6078ce71682244c0c88003007e355c41c8de71ad207a44ce844d134e368c0478065010202c2054cb41122634044338953036d026605d8b41008e00ac0038281168a2a6c35e8b131a4a0cd452c407d81ae335c0a340479686001c5a080470ef608f2025c6f902b60ed2024c0090ef62d0c6a681190d7a2a6c05d82810006281412989f1151a387414e81e91cce1be42858a6d052a09e43a18b1710521d4c14c802101ee1aa43248c52808f368c6f380091ad2339c1228237167a211416a883900562d140238b4301760a0414c85610df205d2023cdb9158a011c0048ce7181e335c3dd404781ae0b0c1dc800700562d0c54d8f51000602443cc8ed50ef63afc5a08b451dfe284c6a68e6f0232054c0f7804b03e60adc180832d0539001e00380491682011c5a1404996860244024800700122d042d680030f32028c5a281f3017a0adc232830100fa02640658c7680932d040248007008e2d0a027c35d1802113402740479382244c2d6802b008e02a40bc8883193a1cf449e84c081532a6c1da8a58809300246b480911aae01246d183a91466379c3c1820a80932d0400385ad0012024400188390056368c5a180a3107e1af454d8f511daa35a46ab83a9146622bc41d8f411bce2d1459e82d5108a0ee40248db901520b0c3c186c681533afc5a0821704e202a415f8e6f01e501262cb879903e61c44284803f05020adc2328299013a13b430080ed0ac2012403e83050df2059c0e040bd80122a6c41d8b4501760adc16784ed153a040c2f140a394c227140664069867e2d02003c7fb00062d140488da31daa00246738237181e14243cc803f1aae20e40158de716863d4435e8069014620fc15b846509da180403e8099018a36e456280cb01ae31dc00340a399ce303c05f80d719ae0292034c0091686) (ReplayFast.packedGroup 6 0xa60148aa114b100a6000800900422cec0648023167e00a4016845f0006364c5a089a50032003410d821904262a84140819d17a2277c27e87c704fa0a7c6ca814d16861af45308ae916520f3c30e8bf5192e1f3c3e4802b16761f5c32281f70f12143a015c035033a0d1c189802a806b074418387c3008228d2017c7fb167500b6014800d0426000c0108b3b003200245508001019200b40118b3f00320034000821b04322a8401789df0ea900be000843b147500b602785771686166c0b686bd08be2ba459480df013e1f3430e8acf024a21e40e481330e2623fa014c2a1000203245e88aa114b100360048d6900422cec41c8db90016379c0118e6d0be63a0c59f880d12fa0004064800300320a0406a893b120a09d42f1819b0b3605b42c9809f16863d4435e848708be29845748b291e82339c30e8037022a00341488237048a049425d8b411d7e210c0998da3108a1a7c56283a501ae050c5c58629185a11bc4ea820f0862089411586f701b63b743fd8ed48047000400180211676002401180d516762a8455a8b430b362c7c574824f10fe0b02011c0010032086410d83151cb5000e00c8001019200a454e82190502008c10d845f006a2cfc37c80211676081437686f5154216dc00180250032000406480290502008c22f86f90af628ec34d8443168213f41fb87c715ce2fe41da4029805205d45a1402980020324140802116761da4004819d040a30ea011c56b01b1008600c800101920c6a00cc0210032008c5a0886b1685009e21f831913cd008e00480210de22d1400c882d0ed200040218c3a8043008400c802280071da4625800280471bd45a286ed0b6e00040648a9d0ed62d0a010c01900422d045a2876905fd00865a280190ed20024000804318760004064801905422f440a78b42803300645a28b3b0002010c5a0891f1855006659d8b45000203243488025167600040648019168a2a8410980210002010c59d402196822b9c48b877708be02744ae89590eca238200cc00101922a7459d8281110206740ba8b42802b10a463c40038ed2000a009cb731682269438a40118fae07dc02280f70b36299a003c21310062412002c61d0c362d5a001cb0b02022612000c003000e00045a186f11536001442a801108a221945a0888d0bde112c01f8281033a02240144011800228c4000800700222d043b88b3b121e0bfa008c001168617bc001844b000a21540088003000a0c442258b431bbe0b6c5494011850200fc281819d011200a2002cb43000e0004378817500222194002401180021bc45a1800702ea1dc459d8011121e0bfa008cb3b16860004378800702ea000c07780110ee22d040098b4116762d0c00086f102ea1c0400086f1000e2d0c31f8a75153629045a0800305b6377c507817501de00443b88553002a32242db8a7b0db2186441a86cd16a2265c17888e2802b2d0406e8b3b00f6216422580bb142e295c1df84ad0106005464f80f509d613bc18b8e28802b112c27d8b3b18e2037418b8529169601c411640138de205d403d8027033a00fc140844b017603bc31f87990a5231c4037806c800b000c0048b43000e0004228803f1682112c05d828108ce140c62781690d7a2a9c4168251004206740448b090ee21e6416d80230682017c09e89cf09c20014567879d02363382008cb430002001c001862d00a21e12000cb43000e004c008891f09162cec00c8003002a1e6400980071686004448f848b16760844573828115362834487877914b233a437c80010e220a6413c4019804a02ec2e28690802b004c0038b430022247c2458b3b1536243c5f64011805a000c284803f0502001c5a180131682112c2c182db150e00bc01d8003000e004c5a1802d1682142416d8583150e00bc00a892b05b6112c284803f05022aa42e789bd017622a400c84e900220daa01dc38f13ea009429484771bae062c128402f9536377c5f6844b018200ea016c007168600b4012800300a60a040ce8089007e0944009890f1676031c0708055168100b6003828115ca2d0c009892b192232d405d8213167622e40164015802a2d02016c9f1039e1be43ad402b84060c12009c02b000e000c05d801305020adc0168b43153600bc031814f167500be5a0891f09160bfc59d821314b20a6437c8278805b000c009800716862a6c0178b4115ce247c016402f833a0c4401f82810176112c56c80e308ce2fac0448370802700ac0038025000e004c573891f005b16844e6821311722cea009c00716862d04001803f08960a04009879901760674044802301c6119c128805f060a04fc63888f50a122a844d7802d09d201e43fe8301199a3784087861d02162cec61e80fb0b3637a2009c00316820b6c0ce85090502002455080bb000e1b745a18ddf193203742758317002609cc05c82a10bd900ae0468b4280530714188805b1161008e18e844b08ce14a403f8105026602cc7154013969622e2003c007002600a45184013800e1bc45a18aa714b22d0c0048007167620b43788a510c3a2ca43b18b450046004c1c78003154e03bc05d85c50cc21c3c0158d0f02fe057c39f8e03159e1e24712828102d20182015cb3b0ec62d0c5538b4501361ecc2cd82ed0f6900a64878b448047001c0148023121e2d12014cb430de2297a011c023000e2d0c3788a5e8047))) (q (q (ReplayFast.packedGroup 6 0x406480050006116c3838b3f000e2b3463c839d1016110c5a18015001a084459d8b4110ca2a6c10d821904260a041538a83013e166c3c4851b0cba00cc0cd8bf50396187403b400f801e248448e83b51ac2187460d8d1d0f1207dc133400f8016162c00a8005000e084459d800100062b3463c8b4101922d0c43280090d7a2a6c1ce880b08861c1c59f801b05ee07e45a4830703721cd40df80b68017002400080c9000a000c22d8707167e001c5668c79073a202c2218b43002a00341088b3b1682219435e8a9b043608641098019124224746b0861d1836005c002800704222cec00480010192000c22d8707167e2b3463c839d1016110c5a18015001a1af4109821b168200644908a9b123a358430e8c1b1a3a1f3c0a482e100220b3417483b51b1a3d0439d8b291daa3d444328e6d1bce35a441c8db9001617cc6d183e5092e21143238ebf0502074418386d31aae003c6b18153160a11bc00e8003000a001c0008acd18f22d044908211167600245a1891d076a298200ecce70156303c3e283a70e9e172c4bc86c70a92335c161808507760afc33688731dba0c141528167033a066200cc015000a001c1088b3b16861af400080c900060e74566880b088631e45a082130e0e2cfc22d81e300321be437a86ed003a2d0415e864111f5007600d82f70e0a007400480190df21b7400a8005000e084459d8b430d7a2a6c00080c900060e74566880b088631e45a0870705021c140dc86410e6a012c3ab8b5c803b190418383b500962a0c61280310b36030a00dc00100060014003821b0036212c68e401b8002000c002800704360864170814910960c0200cc005000e084459d800916861af400a80010192000c1ce8acd1016110c63c821303c6116c3838b3f001a2d044328a9b043608645748b290c3a306c3e78d1d05d2052417082f7002e0c1c20c82b3058a0fcc2cd88fe802f0a9c541809f0b36146a006c21116761af45a0821312262c4c12d8229001a2bac5eb8d98802b0004002800704222cec06482a116860a0410286f917a2214a006cb4104222cec10989131626096c5698aeb0a5d001e00080c912762a744298b42800b2d140028b3b0ed2001c5a082fe800f000400180051676222c0a78b42800b2d140028b41123e001c0028b411855001e0008d770df2032434888531685001600180150001000e0008019073a0004064800900061bc400c8aa108be001400383471be2003459d8763105a004c33240078006001c51840138b3600b2006c09d0b2e0a64643400780060024378800101922a841408019001a1fdc003880d1ad22cec00f88af12f6335c41c8db9001620b43b180051daa117c6078e83004e39b44ba897d0026005c5a08ebf134a2d0c7a886bd14c214342098b29192a0f3c67381471e82187436981c908ee355c101834d192e358c01c8da304961ad45c580570c5211bc76e89d501b61bdc1198431044a09545b682af10e60dbc143874f03c61e240fb401781921a6c194832b0961004e000800300121bc41408019001a1fdc59d882d0ec630ea003c00108be006459f83c90632001a006c0030de206745a18a5e800f000c5184005800600640038d75121e0012003c9bd0006002437880011542006414080070fee2cec00d800d00061bc40008aa10032117c1e4831914b1003659f80f913b62d0a003c9bd0002000c00486f11542117c00c81970336097c13284e7143a001c000845f0032010c21481a50792004c59f4007967620b46f5801b020221dc0158a39167e187406783c8800b1bc45508a5880070064000839d003200040648009001a2a7410d802116760a0437c8205000e1b745508003030206141a387d50d62312c332821d0b36027c002823b0e6a38e40e580330f9e012c68e86430079000e741801900020324004800d153a1b7400780231cda2e2c59f880d002e3afc3148de71ad2008459d88391b72002c37c80ad07660b2c6768a6b1682076401b8f410502081400386ed0dea000c550802f0232269476a80571dba11bc22f802916861af41298bfd145a0ce41da898f137229545348a73077a2c5c04f87cd0b360fa42ea8ac10da6341c00e402996862ff401d83b4802f008459d8009006e000c5a186bd0032160c74180010192003454e86dd001e008c7368b8b1ad21be40568ced167e20345358de7107236e400583b3059609a421d8f411b46086c10c8281040a15846ab80070dda1bd4550804f0052094c673816113ce0e9c23789df002e04644d28bfd076a00ec5168339131e26e42858a6914e60ef458b809f0f9a166c01a8bdd006631ba00bced507fa10ec59f880d1d822e1c205862918ee3b7407586c7002e0ae201dca97167500de01b8b4115ea008c59f8a6f001a1bb437a88a102320ed41a2833a806f000421d8023167e032400c800d153a086c10c8aa113ce277c50940358876032422f89e7006a024c1f489a1015e1f3a01ac4af0baa047a014cb3b130a26f43eb8ab70452257439088e0804700040648019001a2a7410d8219062a396a006c01900020e740108b3b0032002414080010192008c59f800d0426086410d80290aae2d0c3fd86bd08be298401a82a104b2061c1e7861d192e347411c865d0066142c0e58c6f0b962d543eb8134806b11f45b1402d868e0904135861d013e2d52015c61b1c2d) (ReplayFast.packedGroup 4 0x219422d800501921bbc42981bd014e0c8c0ce847718fa13c40b48d930a2a071c0ff8d94802b02ac4258017002a166c0b687b503ee195c56785cb0cb221a45f8846d16be1d7a00acbc3019215b44d68acd04ba09943e481491016042425080f10999004e5a1800d168200240008003000e1bc4007801101d22cec432800b16521d8c22d8a9b000a032400a884b002e162c00c8013150500665a08b3b10ca1af422d89a50832078c3e283070baa0ba443487cf05ee049c56b85d111cd005e3788b3b15d2187435e845b002e086c12e87cf1a3a2de4174890307b21f1200bcb3b15ae04b200ac6f116762ba4033867316422854104881d151e1a0c7044011801a2d0400789a51686002c00480070de2244c008800d1682001c0008b43023a1f2a008cb3b1aea276c594864d0241003e002800100061c1c59f400d800e1bc4001800116862a6c63c832314b1002e003800500060a04000882d10662cec3fb8197008e002c5a08913000a000400180071066212c4168b3b05021fdc0cb830f167e14c43788801121e0844023800b16862a6c6788b4109ce35e441a8a5b14d2209453987f103ca1c7430185eb134a021c1ab806880170e6407e4007800a000c0008009073a001c109821104362b3459d8c7916822d0c54d86bd002a002c007800b0012)) (q (ReplayFast.packedGroup 2 0x171c5a28b430b922264497893119d1000e0008005073a00345a0800b0012001c378800500060a0400080c916862a6c00789a500221c1c22d80e916761d8c5748b290d7a219464a861d0e76004c4c8892112d200540068b41002624744908009000e1bc45a18a9b00160004001800f01d22cec35e873b192a) (ReplayFast.packedGroup 0 0xb39166e000400185c7168a172401280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080408008400000080001000000000000060008000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080408008400000080001000000000000060008000000810200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080408008400000080001000000000000060008000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 87, 101, 102, 156, 175, 202, 207, 219, 226, 235, 250] 0x400080408008400000080001000000000000060008000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
