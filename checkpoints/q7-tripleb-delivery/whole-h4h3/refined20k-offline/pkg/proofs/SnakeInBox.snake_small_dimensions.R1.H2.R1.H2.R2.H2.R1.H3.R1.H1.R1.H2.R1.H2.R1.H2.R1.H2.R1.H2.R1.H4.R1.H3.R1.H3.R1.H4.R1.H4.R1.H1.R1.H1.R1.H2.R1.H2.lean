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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eec1178fbc876f084413743b58e662fa439a43b391de23c45a843b1910e2d0a0bfc17f04150ebe2588ba909650eb60e7821e8487373c1218dd086970d2c5a043ab94ee1b745508a5c875315c45a243a786260c340fc4085810a191c5a04317863a0c5a1c0c6b90e650df613c8b9d04e50de61fd83f704190dde3f0836e86eb238c60088e686df23cc476821e86db2a644704369936e26fc5a8434992ca0d221b2c9a713422d421b1c3a5074e07e21a8cb4315fa21ec5238a2a869706ec4a4834992d2087a18bc31703f10d1e39e8be50e6d0d163238b3702060cc6098813304190cbe2cb856c865b15b4184c3a1073e07e20ddcb41128a06ec4a44307966e112c03f80fa860b0e641cb81f88557244c15543039fba3fb2146c28d1c650c061468e3085ff0a3471742fd851a38b217dc28d1c55046608c8d4685f304646a242f78232350a179c1191a810bc608c8d3e847708ec69c42ef847634da176c23b1a690bae11d8d3285bb08ec698423d847a346a16ac23d1a310b1611e8d16858708f468a42c1847a344a15fc26319790af61318cba8577098c65c42b984c632da15bc245193509461288c8a856b0944644425384a631f2134c25318f508fe6368269047e317a159c26918b50ac659982ec82e72ccc0b94087965e021a157c09d055b119409142ab937a264a154c73d17aa1cea152c6b30e750a6e1118641124218ea149ce45110e391a146ce27000238a213fc7d30faa1f5c3ec821f04b3242c4878b50849f2cec15086bd0f8d009e09180270251092603f807a80532cfc19b8029067d09061c683f705ca0fc211ecd0f044a344211dcd2d1a5e08e635f8b42846b34745c38d1e833f35240cf8d4a823334ec1148d3c82130424673400b801633dc6738235001609841318cf7023232b465e8ccf001633e466b8ce0846b33045bf8cc28233339c6518b751949002e13f811904c632fc1308cb104b232841288c91047608e411e8241049208d40058feb1fd23082005c00b185d08d611a8c3c8493092462342418482315211ec23d18c908e611c8c748477093c641411984c60984122825104a6334c66a8cc1198632f46568caf194632746458c7d023208fc11d8c5d18be3164626813b18950466636811918cd09fe66b8ce484d309a46248221189509a611d8c4c84c732cc1138cb484c3091412c8c9e848b09841318245047e08ec6378c7118d2317462f8c59189a04bc625426384a631fa130c2511919096612c8253049e320212cc251191d094e63b800318f109466428223190d093e11c824518e508e611e823918c508f6120823d18a50906124824118890926124824f1fd23f9c60f424f801630b2124c2351875091611c823f18c108e611e823918a108f6120823d1885090612082451fce3f9460e4245801630aa120c235187108fe11c823b189d08e611e8239188108f611e823f1fca3f8c60d423f801630a211ec235186d08ee11c8c3f047608f47f08fdf182d08f60058c24847708d46194239847208ec7f18fe1183108ee0058c26847330d411acb331861002e5978c22801300245e6800a846700245e5800a845f00245e4800a845b00245e3800a845700245df800a800f00245d1800a800b00145b08006845300145af8006844f00145ae8006800700145ad8006800300045ac8002844b00045ab8002844700045aa8002844300045a98002843f2cd45988b4c841b2ccc5978b4a84172cc459a8b4883f32cbc5998b4683ef2c9400541eb9646002a0f4cab70015079e55a800a83cb2acc00541e19562002a0eac9d7001507464e9800a839f226c00341bf9132001a0dec897000d06ee44980068373224400341b3911a001a0d8c88b000d0696444800683332164001419590ae000a0c5c6d1000d06263678006830f1b2400341858d86001a0c1c6c1000d060634d800282ff1a54001417d8cce001a0bdc665000d05e6331800682ef1984003416d8cbe001a0b0c65b000d057631c800282b718d400141598c66000a0abc62f00050556315800282a718a400341518c4e001a0a7c625000d053631180068297188400341498c3e001a0a3c5fd000505062fc8002827717d4001412f8be6000a08dc0070be2001208bc0070bde001208ac0070bda0012089c0070bd60012088c0070bd20012087c0070bce0012086c0030bca0002085c0030bc2000207bc0030bba000207ac5d5001103ce2e8800881df173c00440ed8b420022075c59f0011038e29b800881af14d400440b38a660022058c531001102be2398008815b11c400440ab86120012054c3070009029e1828004814b0c0c00240a386020012050c2ff0009025617d800481170be40024081858a000203cc2c1000101de15f800080e70aec0004071855e0022037c2ad001101b60c1800480d705fc002406982f60012033c15d000101960aa800080c7054c00040618166001202fc0b100090176056800480b702a40024059814e001202bc0a50009012e0518004808b0284002403180e60012016c071000900ae0378004805301b4002402780c60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x88c31f863a89eb1d0427a44ff94ee2972273c00109fd0e961d284e68aef088c05b809700f510c65a2858308610f4e5a2838f0b060f4c5ce85768bef0f4c5a245f5844601fc1c8807a80a301340288aa10e650876108821c849f0a6412743a3968a0e8c19745f38cea1dbc14d404580ba01141f645f18096017c1f645ef87e62dcc1f645ed932a2f744ce45eb84e22e3c13a45e996721e8c5eb87a08ae32d142bb8b9d0ae1106620c812a816b089c05a45758aea2d122b6c56d1689179e2bb8b448bcb1f3459d45e38f922cea2f0c79f1671177e3ce8b388bbb1f2c59d45db8f8e2cea1e0c3c1168117665158b428baf08bc58e45d5800a22722e6c2330b9903fe07f8b368ba7089c33445d192962d022e7c947168105ce11c8172858f000416345c1813e2cd432b45bf92922d02115c22b13b116f64638b3e8b6f231459f415f844a057a1dfc3bf16810f0e1e18b40878b0f145a043c987922d022dac2290da916c6111807a8207040c59b45a981f62cda2d3c0fd166d04060808b36866f0cdc59f45a5844200ba2d1c335167d0c2e002830a80eb000c03a4237846e2cea19ec33d167d0ce619c8b3e8b4322fc59f459f84662c9a2ccc8c3167d00260048b2a8adf2b5c5a242c58ade2d1215dc2230c75094e16282531a0a33f467d8139166d094e15d8b3719ae336c1298cc1017e330a2cac29904f50c86190832703f11646151804d0245163e6bd87491af9161e11086190bfd0a963a082a48b0b25cc4bd8b508ae700b410645398a7231aa1dec3bd1f6115ae1de8fae85770aec678452f8a5e325a294c529194d00f659f803d00620ce22b4cb3b013a0a8c118456794ba11d445585fe8acb230459f43739d2e0dcc74c4563844e19144bf86688ac3373c3ed8dd08abb3ba44b58eea81432cfc19b80a10671156e3ab8203043e1566002820c8aaf38341508e0a8aab37746ef8dcf1ba2370c5cf8dba8aa73a5c47a8e988a9f25d45a8454d8f8a2cea29fc3090a7e0fa219dc33b167d03e659b80fb16f203e22a5caa91685152659f833f867e2d9419d45479372264a279c36f09e6087a2a1c0d50b8e09ea29ec96712c62d4229dc2db0b0612b227bc519032613c21fcc605117d0fd61408270857b0a0413882b7843608640fc420589ee08140e242638d7a1cca130c6fb0dfa082a122c47709f612b211ec2210bfd08ee37a86ed0415020659c87a317c21e7a033c067010207e211acb3b0d6a1f543e44119924224741054109824e2dcc096410787f20fd45a740dd932e30144c9400b846a14ec08c823b04a234ac11e82bd056e002c122826104c6342c67d8d0d1982335c0838cc119f6324c06e8b36820f326c6578109198233ec0838ca2821332f46558cbb19a233840848cf2856f0adc6658cd719bd0af666b82bd19c233d40058d0c8a77067c6aa42359ace359429d82351aad14ee1288d2705de0be416ac19f1aa5094616a853b057633d412882bd19c514ee68482bb19de339c6838cfd170633ea15dc25119ae337a129c23f198d094611f82b7199908fe15d853b0a7a09441298539047d14f62978c988a7714a4654453998ce187463440079c32001c70d45379ca6001472a45359e3e11a478e45339f06123c7c243bd877a3eb42c28faa877b0ef45a245319f9a08cc7e742bf9faa00247eb42bd856e334415f852904c232b215bc2bd0a6214bc15b45318a5232aa297cc93167232540428b3685270a4c5a1423184622cea296cb3b0d7a20b43e645299946027c65245219d223a947538e971d323a2c5da8e828a2b087c285c227041913fe1748321058d13d6359873889e721a446344ef8b0a2afc2bb44ed8fae1f541b744eb92022d42274c8e111d21844272821f11f22d42273c6410c862cdc5a0858308760b4c1e044e591ee139225dcf6309763d92272c8fd043d0e0e1c188f5167d0e061c0820a89c71cdc2688153043d138626787e30765137e4a18b4089af1e6459c44d3840a2d3a268c733030a1cda267c7e70fd60dba266c38506f60832255cee91dd60ff44be8b40895315cc5a244a7968a27b204ac3e9012a0fba252c19d0a0607120c3c9e513ce082a0c1c183030e1cd2014cb3f067e00a425a84ad015201b4106449d903e2cdc01f80fc8907030406281f88903120c24081f8893325145a044979ec628fc7b2449592f225fc10f449393e62d0a248c97912ea25fc10f875116a1123e2858a79167d123614e818f06f9122e38681c7171a07021e9c38f07a512264dc89c316a109366e7824d1ba1121e7d9859b1f690ef67d58fad077a2ba45a044858d7a2d0a23dca41148e2d4223ac9f113de082a239cd811b2d11c64e2899e88df192c3e5446790d2087a231c94d168111762608b4e88af0a7409644459f2a08b47cb443d973209c221ac29902590eb60bb83ac886311dc2bb43fd9dd20ff4775442b9ec63d945268a4f043d1096151812c8843087c20fc8691299107641d883f024d10665b88126882f3aec768440b9e5208ac79543e39f6e0f8a202c29d024d100e3e78b3a87ff11dc2b743b987723f021f1c3b91f7d0f1e1e38b4087bb20ec4198845076e2cea1ebc5830aed05fe0cc817e843b2cec10e8b3907ab1f543e743d38b0615c21e3c3c517520f1a1e8caa114b90f3e3a1873a879b1d0c3a38b50877b3eac2c58fac877723a45ea88e68773)) (q (ReplayFast.packedGroup 6 0x1532398ca9b04c51cbe3408f3d0e4e1cb67a4872b9eb63db2394c885153223a2393c62b0a6a0ee42b582d507c60be2392ca9f00111236140848c8e47084459d842117b2087238fc7d7043d1c76192831f056d1c6e53b86dd1536297236bc6d70db6082a38ccdad1b851c3e3828bff0e151c2659f86070e111c2e3098aa111c91c2653b85998aca2ff42cc47058c262a8447147018fae177237fc7d70c9a177237dc26f171a09d2301c6030479108659d86b10faa17920a8c5a102a216f21a5cb4106960d2432284208def0d2410f88690ba10876108821d16751bce27e84f68ddf194415d450f8a1e13c2375c6f907e90876358821c8b172bdc2c58b408dd3240c47f8b508dcf1b0459d46e38ada165c59d40c78186031c0fc46c990361b2440a454b8a96146447046e1967e140c01f83368dbf082c367823c8d771ad42f241e784221aea0f0c1e103ce297236ac81b0db220520e5c1c5170a072a369cb4105b20fdc1e4469386de1f7c34946d1954e098a367c6ef0dd6082a366c45f017a10ca365c8e111c606c427146c98dc61b7c10546c78c0a08f219ec9f316850ce619c8ba706791a3e5a0864115ea2d04436868e87ab2cec35a83d48d8b087c1b7887911d11b0e40d86e5102913ce2798b3e8d83192c3eb86bf88062f9c2ee46bb81921a6235cc2cf058d1abe01980c703221692356c16703911aa65a285970ada1a9610b821503f11a8e0f681f106f11a860b8815e8d3f07b40f8820c8d3b035422f84328d372cfc16d8509066d1a6614b8281031e09ea0d5c0350356169234bc66b0575114622889b116811a56194832b03f11a4e1d987dd06dd113634989a9089a2d02349c9ad167d0b7e16f886f167d1a4677b8ef907fa3b7475f8ec88d1f2d044d284988d1b2cdc0818b6f0b4d18a67a18f5485ff3ce478a82fe8c4f3b1476f46259d8a3b62311ce9d1d6518860038e868c3f39cc74345379ce63a3217dc2fb0a6d17fe6ea8dea8bfb37546f845cb85e236fa2cecda91b7d156e6d48dc485bb0b746cb419f833e35ca2abcd5b1ae514e60cf8d6c8a67356c6b6453185da18a478142ed85da189c77842ed85da189476d42ed85da188c76342ed8572188475a42b98526187c74f4293800e155c744400785260ae417680071c790a4e1498e74857314bc15c85ff1c0514be29485fd1bd914a628a85391bad145617885331b810bc617885311b550bc616e852f1b310b7612482f11b0509260cf82dd1add083e1118013060a09220cfc2c1033e3572017c00f001a088402783a7005d01ee11180c100fe083c03d44eb870a23ec482837b0a2913263a781fb0ab508ce4108233135e2a0c5798b2688db27444da4445963e1d821c4c46d07110bd623682f4811311b404441758b3a05d2159c5cb099108262e58208847f08fc67582b30a52340a160c23f058213ac67643bd888a0ef2315c62b07791a2e7b08f728d0f3d7c7b946839ec23dc2340cf5f1ee119e679f8f4e8cd33cfc7a646679e1a1392332cee71df9198e7728efc8cc33b9c77d465f9dca3bea32ecebb1da5196e75e8ed08caf3a4c75446479d2a3aa2321ce951d5518fe17e8e7e851b37dc146463b9bf20a3231ccdcd1bc118de6e58de08c6b37346f146339b3e36d2318cda11b6d002e0058d8e8c5f002c6c6423f8c5e08fc664462f998a337215fcfc5057d0be67e182be85df3f147e442d59f863f22128c2511aed0ad61288d74801709440058d7884a70ad46af42518c5e0b5417c82ef04a60944694462f856a358a316c2b51ac10afe7e382be87733ee41dc43bd9f4e0ef22b5cfa30ad511167c084448c573dfc22244e99efa13a229acf7b09d1139678d84e486033c64180440b9e2e102c29a8f228817102c79746299dda189e76b86259d86188e75886219d36187e7428557852639c217ece4305f90bde72082f685e738fc17945379c760bb2149c0070aae14dc71c82931c9114de29b8e568aaf3984731428d9c120a32175ce0705d50b0e70282c285f7380415c40078bfe0bec0038dff0aae383a003c0071c3917fe6f485fd9ba614e66de85339b4e14c66ca852f9afe0bc66b582dd833e3562160cd010565067e294819f05e20b746908cff0581067e0cf8d4c8a5333a4275ccc519b109a662c82688607315c13442bf86060afc2988fd2857f0afc7ed4303860613ac2988fd089d70afc7ec4445888a3e4c2998f8a888b11147ce44e989d23e442998f8889d311147cd44e589ca14d479344e588163cca180c3010a6a3c92180c40b1e610bfe17f85351e410bfe2058f2c85fb0bf417f82931ca10bfe29b8e5e85fb398473542f785ee0bf41498e4e85fb14dc72e42f79cc239a2179c2f305ee0a4c72642f78a6e396a179ce611ccd0bb617682f30526392a179c5371cb10bb67308e64851b0a3417685571c2d0bb60038e2485d70c0417585571c290bae0038e2285870bfc16185571c250b0e0038e2085730bf415c85571c210ae60038e1e856b0ad417b82531a4a0bb215ac19f1aa10ace15982f305d60b0c69142b3833e353a134c2b90a5214bc15a8269056614e219acf131e220cd4788844d1e250cd64d48b4081fb1f4c3eb87d90faa13a443c821f0c22238c27284ea81f72cfc59b803f01fa03ec19a8b6d099912464be8490865b2d142cb832c8a9f3ba477584ab0a9d17ee0ce83f48bf3) (q (ReplayFast.packedGroup 6 0x21ac782840a8fc70154202477d8e8a1f8a3bdc77d0ef6082a464c9c5132522e645d8995134a22e2463c88507d523162158b4287073a5c1c18e9886ff3a6474b837f1187154c59f48c19d2e2ed474c48bb924622ea45fc0dd11770e3c5a048b9871e2d022bacb45058a2eec2ba48b7938a186c47148b58cee19d423a436d910a0db22eec5dd17c6178a2c5c58b167122c614c8128915f065c0cd81f881ff03fc59b48ab814e0832454cb3b1b721584396cdc31bb10b0659b8cd705810936170872c848709341218b4e914f24b432982ba914706bc006831d006a227244fc035066d15566ef85551b72370a137c27716f609ba428c91f10a122760fc84830b491b6e36d85869137033444a445d9ec63d9425d845c9133373c3f48dd0912f0a040e24895813216c2449c0b7017207e2100c4c3168608345268200807b028401e820c91230b847a4488f8cee19d4105488d96820b641e1488b82462de409243c5889a26941e243c396820f245b783c2911302741f74085810a2cda19fc503067d221e001840704190cfe01f81c28403000c10f40a38146029c19f4029967e0b6c01441fd83fa0804083488385421792440c169038d207e40d881f0389012e093804b02451bbe2d48027012a08322dece831d423a8c2a98e6f0c3d06f62de8151037a087a317c66d0ddd084e3178213167516a609880930251016e2d4805b0b4d0cbe5a28211065d21f61c580c908b6203243bcd7b1afa07ec101820c90eb119404e83e890e7070c03581c4909704d409b8b4e8fc302ac10646d590661b522fac09b0be90ffe5a2858307fd0b0640782c0877f2d041df8bb707811e464e2867313251cbe22684690836267229cc229043d0b763c887e084d321246b48b3704d2335c29c8473106e0b7219ac791066a212c7538eb91d421cba393c7910e4d199e19a866685ff212c19a82fe88170cd4205462d909218b217dc45105f5001e42484510f1e001c74642f388a20bca294c8490f1e14a46f842f788a20bda31fc4510c7d0ad642482b484a72124129419f8f1e21240cf425190920942149c84908a21e3c14946218f1e212422886208b9721243c785ca8a2b21243c7851485731e3c424845105723aca438c78f109214e2297c8490f1e14ba437c78f109214a46f5486d90921e3c16e424990921e3c12442c190921e3c160423f90921e3c11f42f190921e3c1788dc48c67002c3194631801618c2315c7910c550ef63c883bc89d31e4427445358f2214d233cc84b0cf119a6425866886030cd418044e5866a3c3c272486b90963cea170c84b1e790b7e16f82e11681219e59b81330072040a432c1a3034e07e2431c1ad035e07e2430c5551b4636b23f4c7ed0fd2087a080c281033a070a07fc10116c603fa42fc5cf17fa16fa42ec0bd0251216e74b84eb1d31102630d8aa711c110062008409169d02160428b3890b30c5418d81f88fd72ce432287eb09ad215e0cb83f48f9b2d0476083fd0f99215614c80bb04e9214e4de899e90a326944ca484f86e63a2c7368e768fbf1e447ae87df0d160ef429a884d877215ac1f188468ed7176c5f9854c8c5f1dac59c400b909218bc00587bf1ad1002e15a800a90973cd419e48499a3a05a468f479195423e323c7c269166d11463c7879116810cd659b833508a22cfa423cfcb057d1bde37b8b40908b19b432782ba8acb02ec14e879487f302ec0cd880883732cfc30283f90372159241fc43b0d3920de2c78d5690571ac43a7873a904f066c4034819968219144bf84de8d5b07b4356448d81761232385c8f30e1517c63e286d30419011602285f10205204e105823b102319c430a823c901f33f409c8cfa901b10ec21940cb819603244ca480b8cda19c4105478796821e1c59f473d96761e2435e873d04751e7659f89a50f391bfe37f8b3a9013013c403c0330b4920165a28b0b0add1c0659d864b0e011ff659f890914d216f23fdcaa10c3623823fac09b00f501f6047807c8af316342bd85788fe30a040ce82728fdf1d0435882a88e5f3adc7678ee10e5d0236046807c8fcb01fc2bb47e38e82087a3f0cf5d0d161c9c3efcf6f1ea23d5a236c46d15111f7659c87d70c8a11ba3e7c5890b991f3676487cb9dba3bca237cb390bbe2f7c2f0430396760dbc276846e847f335c11f42698606010413447c99cee3a2a3e3c18f0f691f165a0808307f60f1a3dfcd7b03ea35f23ddcee9081a3baa3dac20d0d3e00e40e547b391e61c3a3d8cf451ead1ebe04e81228f570b5417c414b84c61af40a547a99af61d5c6be47a79b4a36b20c4cb3b0d621cec0c484028f4b2cec35885e503121cea3d1c45f0f4304ac04a83308f3f1e7c20144959dd21254775479f82ee05842df417982fa05e42df417b88c605ec24c479d85be05423cdc325063e07e23ccc29104e51e5e4718bff11c91e56140818f04e51e4e6bd874f1af91e4671a82e11c6d114678884511e251e3e71a82df1c6d1e2e19885a68f131af454d82630297052c39d472f8cca1a443338f090cd20c0439747778fa61dda3c3c8690b7a06f423147858c8211d23c1c8690366118a35dcb3b0faa1aea3c0c61706e91dfe04285a88ef30a7409147778fb22d423bacee11ded01f603e85b089c7044c087814d09c51d8602986ae876f0a641db475d81622d3a3adc36f043e21dc474473d8ca6) (ReplayFast.packedGroup 6 0x29661c98eb6948f286c6ce4a459436366a520c3931d7128fe43c86c517a6239251ec9cb0c2e23824bec58b0ae10206040897c89c32d142bd858d0bcd0dde2708377076528ee5a285e717360b1251cc8330c2a250238fc7d50e3d00be01b802e82bf05940af497d8bc217a42c5897c8ebb00dc06940ed89621d7425680ed09610ae659f843f0dc103ae5a2857b0bce03ac25a429394360e4c4fd82930c46289415c484d890e0ef44264a37938a265a51ac6090c0528ce2ce8a318bfa0b0a517c03f02ca070e28481c2945b20bc515c7630d8500b602f802d115528a659f85090b45289e140848f0d5a1f1a512c8c11d05121e2438b431f662c547da4487890e2cea318ca1b1b3a18c2511cdc90aa9287e5a289ec943b1f6c1258b3a8d4305943504a1b9b22084c6c94861967636ec6e3886094332d142c18395058928465a2839d0b2e27ce5a289f30ad900ae015820c93a73bcc4e94a0f91223d6a2fbcb450b2e17da44fc44b113d28362258a0c848b0b6c12243918bfe0bea04dc2db141d01ee04d839100f5283e2c184b4941b00ec1a04a0b87e22ddc1f94a099b9e091c6e8472d8496368c6e88dad0e59281e14c819d050202ec2e2827a940b059c0e34a03938e1c92124c9fb19ce203c12449ff858227ee66080bf198527e66d78dc3131125b604e896c93ef102c74749f58b0611dc1ff8b9b0bcd27ce5e184a893d71db43b7820a8b9f2d0426f8c050b9d27a65a089a508c5279e109893093cb13ac1dd4539880e25e429c49e38c3a04aa4f0c041007e16da32dcb370266196a4efce97099a3a624eecea50a423a5c74c89051cee23ec44c89d9858637646f749d79d2e27563028e9893a7232c7a249d190162322424c359069e0cea3c7c53704ed11460b284ac8603187402788e480bb0f0402e83c885db19e4180884908a21e3c1768f06858719e416142fd8cf20bf217dc67905f50bae33c82ea8c7719e431d428d8cf20a32149c6790525188633c8620857319e415c478b966e21cc3c545398a7208324e7c0bb027204a24e6c2e5058d125e7a88b430a623d6c16e868b1e8a1c9c7a084971ed9034e069804d0b4927264e286ca840700e410188968b0316042e643a986120ea2325cb3b10761af4325876a8cb72cdc01c868c849b0fcc02c83e8821b39dc74885210c863ae432d8ecd0cbe3b843338ef70d0224bc1268726820300fc080410b821a042c30d8940936b271433989a5132d211e7648ee30cca199c340862b0772211c1f1856b0a6a3db47ad8891125e3bdc34889b18aba3b523d3cddd0aaa15843d349af80aa04224d6c273087a220a303cb3f06de13cc30385989357123c4fe833d0959243e309890e9333186c41984d0920b3a5c4828e989313376c6d1859c930f18644704985968630342ec4983934a2672314cf691ed6125c7a0862893033d8c7b28a4f040125f60b484ac8e6f184c3a2873692f711344d286e092e71d0c3a3836892e31dc436a406996760a6411b8069046101b603684b492df1854435496d853208c2387c09111a116d635387d50e8216d2271c4e30e1d25ae1378b3692b3027422f83e892a72cec57f87d90bc519e66fe828b1bf5094633c825112a235c2128c2511b1125466bd8d7d172e35a21c9ceaf1d5a0e4c4918b4084033d8c1008f648303056c0c0820a929f10cc2208437169d1e0e59f84fb05a20cda0d0c1a10f0519be449820e8cd719ac337820a929b07cc0f78b4e929717240d4827a92930adc481815e928f355c2ab8d851b0e1efc6b48532887b10f41394945907a270c4a1cb0f0011250611d8732927f186c435492b9de63bd42ae8ed50c4923761c9891f168121ae41d82628d833da42744639925627044c942779d420dcc2de427184e22df413b46358c7218d46e78dd11b8e36ec5cf8db88d6b1714240856c8d27240c2c185708cd3084442a44e596761b041ba836f0d261ad42f28a21143e2382170c4e505c10bce272866885870b0c17942b5856a362233cc2511b150b8617086788a630b847a542ff86023bbc78342fd85fe11443c788490a610bde17b845105fa3a0241fc2f71cf9102e17b8e7a8603102c43540db9e160c0206cc0d901b51d461fe8b41092a1d543a8854e85170a2c59b4809871620fa391c2130e451e0e05c88088ee71e0c5a046eb8de21baa0f3c5c703cd1b8e3b88b450ee61d8c37146978ede190434b41ab863a06aa1ebc9ed168a27cc1eb420f801a083a36dc04d11b9028e0518b3e8c5f24b4317460591f61334482853888f3181436d4201898a08021c6c479071a0b4c273485f90be2d02413c0c5104d16662cc8b3e86730ce459f4087810a021a2abc62d0aad24f60488128914f1d9c453493985420a643b5c76b167504960958b7d024924d60598b4e92670b1c0fc4931968a1714162492f9e120c02493c61b0e65249619e89ed0589014e02985a4923714342e64805900a2d1248ac2a1053a2a8411d86190d95201648b8ae70ed2201206dc0db03f124464f68b44921f1d1439c459f95e6167a486c87b0f12087a485c8fd0415240e23e847f03f1229e32088a69203118421948fd821603dc23a48eb819a03440fc40bf817e2cda473c12916ce04aa333c6670cd1237605c8191100d236624b8b4291ab0dfc1c18b4e91a7092443684730f7e35a2468c12916d204b2466cef31197)))) (q (q (ReplayFast.packedGroup 6 0xe7421f80c90865022e04e888a805b11a44de8129066200b404583ea856722d44ca425b8c16180a104c9a5133d081e5798aed16a106ce3288696823b1884149862306e639b2051c6f717ae0d2a028cb3709b2159459b81b305022ad45598b4309aa132c26d84dd09b22abc4bd80510b1615d41088b3b16721af45798af515da0e4c25a8167016202ec1be82a101ea09f408e87850146147c29282b3040e201c019861d112e1cd43ac8753070d081e25a8b430aea084459d86bd1672086410982b706120b1c2f380eb07620b9458a8301098d014626d8b3705022acc5a184dd0f2a1af405d837d0542081c403805114ad081e6f382c10366251c52287950c5a09445238db315661f741088db91b8e1e9c6f982eb1672368c6d688a91bde0b0c41f856107ba339c59b880f04d216742ff82fb1cf2148452084db09aa04747418e8b0b7a29647678ab509b2137405d827d05020df405185530c6218d414682f71d22190c32e82a10432084c5a186bd12f63e8466b84cb155e0adc18482c707620b94103828109ba02ec1be80f50542136413e880f167215846d182111b7235a46ab8fa11bce3d4426a84cb09b60d9422f8809086639b475f825b086e110430f8ec91daa188c7718edd0cca1a4449580db05c2106c22e80d70d0235ec0e581c905da00e40b38531041a3d6c3dd82fd07c5081e10387d7024226b458a8430840f1c2c10383891d7e0f4c2c18b15096a179410485d88713081c7a08b4308563bfc0008e790a4229047418e8b0b7a29647678f5109b23b2477186650cce1a0452b89f1132a26743988141137a082c76a8157126a087424a438789122672180c70b0bca0826526871e840f2d0c4ed41218fae1e7a08ec21907f227ea051c0f50176086410d82811686135426584db09ba13645578b3f0a921b843cc803f0166111c229851f112e21cc056852b0a4a00c42c683890412081c270874f073e0c24275889d070e0c04090811d0146022c46343dd95661f7459c82110426136c59b81b312f60a0455a8b4309ba1364557897706fa266c1ee85ed0996137426a84d909b6143c07a8b3705020e7427382b70066225c037841a9337136c15c85ec8f3308643cc8037061125de06480bf13351f7659b828109ba13641384795966e2acc59d8211140d1e1e30f862284b72d0c59d8b39155e1c8c52b814b134a0d2a0d9cb3709b206cc14e80bb0f2906ce59b84d90fba2abc26d84cb09aa2cdc5a18ab309b22ad40d986dd0f0e084459d82a10d7a1cec3a18b3915da1d1c5798abd0b162bd425a80b104b603d41488785091226723eec0bb0fe11e1e2c5857483672cdc26c856503651e161ce845f01d6253a1b2c39d087e1a720d9cb3709b20d9405d87f0834b06cc0d284628bab25dc2eb445588f625dc2ea43659686294c5308b3b0d7a115436e8ab515662cdc26a84db09b22abc15082a50e62052c39d8b390fba087c3a187470f0e2afc5878b1515fe0d941e98995037605043c24abf96862cec15086bd155e24e42f287d9157a26540ab814108e92af64a283648f0f0e74404869d088610fc3c34abb8c2a11d4320884494c32acc59b84dd09b2084414c826e88ab1b745a18b3709ba1364109826f054211543988b390ece186423a445589ba2cdc26c821304de0a6459d441b873a13844a7841b08aa29845a74ab98eca1d9c1054ab7967e10fc19b4ab5968627b2559cb43168a27b2558c2a10e6528766e78a1d1ba12aa607b8a6c95272d0c43d8a928c5320d400443e39ea23d1c3148f5707c52a764b68b3a8dd33a5c3748e98952b0e7421f86cc87c73dbc1f14a93949a1762548c82d10292a2e425810893f727ec15b4a7d9ad229f24cdc9c51335029e04580a695130adc2b64a7d90e229f2542c61904792a0e30c89408d831a0444886c095031eec1068a7f9dd2101c7754a7d88e620dc3ef49359d0639e42908e8b148216f4766893494f712244cf46c19eb63d147b68f570d822132443cee91dd61eec4438494814f029c1f547578e9e1d5c10f49359dc2296477b8ec9126929e66e78dd882f306ec0bc821e947f28fc10f4a718c42188a537c71f080529b65a1847494cf05a40e44a658fae1f5437b43dd96761af44e283dd0c362384373837510fe0dbc4a08a638c9e0f52530c57f0b99297e4728bd311d1296e30e81249437293410f48f991f6087a3ccc03709ce0ada13ec27d0f3100de59f80370b4a0d3419d47ab87fa3afa2b5c7d70faa1ddc47c821e87c713a41de856b07720f8c3d5414f829e1cd24fdc30909cd18a65a18f511eae18a249acedd125e3bcc44888cb1eb63d147b68f57077a3da41dc84e90f56234e2b583e2815b0cdc19d80ad1269121e2bd857f169d0e4e2c58af509590b064fd82c0821b0e4c243810c908f121c4234497890e125a3efca1b13f6234a176c393143627ec17642fd872627ec50d82fc85bb121c16e4727890e1f7a19ac393090e0cd2134c9fb143609a233cc4870e4d188e1c98622800f286c4fd8679000d14a64fd8a1b0a5119761c9865c882f0e4c20b419f93f6067a310c9fb143618822e5c9fb1436172a28ac9fb14361452438c9fb10e114be4fd8a1b0a5d21be4fd8a1b10dd21b64fd8a1b10d908fe4fd823e88e7286c23942f1943627ec1784633943618ca005ca1b0016367c6db43b9890e0ee21f1c48707c5) (q (ReplayFast.packedGroup 6 0x14240388e830f22265405d854719ce297424980dd089a127440787df0152270c2d1855b1d7e02cc6ec8df505d6102c13581e5021a0b0c2fe859d1b7208441978595074224124e8c03716721d8c54886f1006d246e22d830f05d924161cf88ae83cb3d8c7b28a4b03ca2d42135cb37026e04d414080ef04d616bc243884b0f1623fe25e84b480e32cfc2848b37007e0cdc4d48994806f2d0c4f68b3f168a00dc1ce85c70a122cdc064843f007e0a0445585a714520c6c18a80b3015e0adc4f986fb01e61634038848712362d3a47dce9711fe3a6201bc0371f422d146d18b390ac22cfc76a8aaf0a122cdc1a78e8300f1211e47d837b0f270bec113878f8e5617fa03cc2811dfe39bc6ab825304a218c45238db10c6a379c146863f1ea22d0c7ba8977092602ec66b82c11e8227bc4f8894713a229146738dad091a203c5118d6904d237cc2ad82eb1bb2102c6f78e8f0586190c4ee8e7714823a2c32e80a91d7e3b3477086650cce01e452c88471d921a447b18f651dba24bc2628a4f1122221c4e9872680f33a8474b8b3f1aae1e3c75082fb1d3217fc47d837b00f102a659f803f0a12196c225853b013628a402d8167015208321aec21b04320adc48189fa80f3089c28a406f8532165c03c82af009e0d741848874806f2d140378b3f0a1200dc10c821b10b222ac59b4037967e14247378de7167215846ab825304a2291c6d18db1168a01bc1088db91b8e37746f982eb08162e7437c8fa10c6218d4146863f16863b547ba8eff006e3a0c747864314ae339c11f8947148a36b44548dc31bde27741618a411cee197459b8cd7007e0a04246880f14fa21cc6b4859d0bfe0bec3c7861f14b23b3c77086650d2224bc1708497119603d431182930f26216a47cce971d32241447c4a578f2a271443fc23b10fe102201bcb3f0a12086410d83a7006e0e7c23e8400806f086415b88eb006d27ee184840091831ea4239478f9cde1e3c59f427780020af2037c6f9168a01bc2e389d5166d01be37c8fa1168a39bc6ab825304a218c45238da31b6218d46f3828d0c7e2ce42b08b3f1ea23dd477f88c119ce08fc4a38a451b5a288c6f982eb08162cdc66b803f0502203c05d83f50fbe072c13c80ef0b5e156c03782991bb236e46f7859d058617fc73b82fb0a423a4429b82771482190c52c865d13f62cdc01f85091ec63d9422e84c3088e1e2a4fdc5791e822d0c4ed49e382ce03b2460cb3f0a121be45578b37007e0a0443985ed089a0cdc05d80fb116d070e14081c28b7b296446085bc93ab03241fa49ab80662cda4cdce8b10a11ade4d2899482171adc08545e19d06154c2f041c3807e070a4bdc32507f114e66f982ea881b103429c48ab967e00fc55b4031806222aa1a1cd8514890cde1a1833692ef297460741fb83f6122a49ac995017e0a641be48c7899235f23cac6410f2921467508a58908b00fc44b481f817e21421a1c3430b45202659d893f08be20b435e854d0da202f4425809f13c517e632485f88fbb1ed419881aa8f5726944478994869f0d3c1ac8548806f2cfc18980368f3f027c14d47958ece2112185c36b061505c60b88568866b0a547b2410d9d1e190c20b8e6f1daa39dc0868e8b1dd23bac19a897f0f2a3a5a3ccca3102191e567478643082e39bc59f8ed51cee043474587bb13aa0cd23c2c4731b5d0ac604a83e907620ac23a7c9ab14b91cae239859c8e4b3ba477587bb0a711bde2e389ed16891b1e30f89d70c451a8673c8e8a8a7325fc29c438184760e02328c59d072118867508a591d9101e62cb88eb013a0e7c200807907d1089e6bd8d7d10ee089c3ab45e19d160cd22bcced51d9e133a297cf450a4b3b74466451f9bde0b0a287c4731b5e370a126c3f3049a1f82273c2e907d1137604e8068899f3b8433286910cce24bc34088911eb63db429a884c828b05145a7440185d20b1a047c401011e0fc206cc0d904f5131e29782fa819f033c04c812287c71cac33c42b3961e1c9214ac4c3098a0832143c88f055503d67658edd12561eac7794051966e135426584db09ba13645a18ab300a203d4288851707c626941438b4301ea0f8c4f789a500a2145c2888ab3166e135426584db09b21b944f689db116a27c4159820908d2271405e8785052a04d442e8109013e1874363820b0be62ce2143c2b30836276c4f6839d0d9a110421b845f017a1b6c0758785129a212c14a82870392239c2d486ad0f6a059404c89cd03f1106e33989c504110f8e0288ab316862cdc26d84d9167e2a544bd82b287bb15ec2438393929a0e2614381c48357024c47340b9809a02e40d543878bc2177c1458a6686ef0a5409342fd842a1a82133c4cf06ed03d60288b4301ea22d2116c09903f103d65a18ab300a20bf44d28aaf09b2132c26a8b390de22cdc26d84dd04122654234839d0dc603d41168b3716862acc02882fd167203d4108422d967620b435e873115221cec30e825d04ce0e2421981230b52042404f80f10806207c3eb84c881eb135426c89a5132a0e74371820908d20e1c37884db09ba2abc2bc8a07167620b435e873115220a0439d861d102e2074065843304f603d41c48291129e08b410280f114f604ac04f895287132cec55d43878de2135426c881b13da22d4159839d0dc62a441978b3a85fb01445a18b3709b60ae44bd82b285db) (ReplayFast.packedGroup 6 0xb4557850b14ba29a4539848f1676074c211802d006e2cdc1608b43017a117c0c78b390c820cf43b189a5116a17cc4cf89b91386027c3bb87790102075c40b8247070d142e37882c0893b0fa437783b104520dbc47243018a0e15fc1804441853a09ea180c441051217320e9c42316762d0c59c89ed005a0fe459b8037073a2abc16089f10ec620bc18086e7067a27bc23a84e10cd60984110818f0502297405e850b091e088459d839d08b6146c2898b6b093a0ac413d81d3051e225c0e4894f0082059418f823d03f2182403e82f5000a289a285c6170c06159c52f8a3f14421aea211cb3b16862ce44f6802d07f22cdc01b8aaf0582276c378882d14ba117c05e82630f12123c5398a690c3a108c2858b4316761bc4557882d04c618743c4845f067a2cec35e882d0ec60e740a2892504f20ac42bf80f30a9a14b404f871f024a00141af450b8c3211d428582b10be6027c12e81228a172cec35e882d0ec6153429687a50c921f4c3ec84890d89108e4f786bd060228e423a43f9806e2d0c4f68b450b8d0d7e09a813713c60cc2100cb391ec63d9425d8a4f0982130c262884b0fba239c1458b630126080434f87d7110217a2180c64f0d2d0b0659b803716862ce455780c905020cf44f68b45073a171c1978b3b0582084c3b389d50df617ac23a86f90542186413142c19bce355c1298251148e368c6d882c1128e29146d68a231be60bac59c8b4313da0cf401b8b450b8e0e7419788a91bde0b0c41f802d166e18c431a828d05ee3b545578565168627b419e8b450b8e0e741978b3b0ac236e44ed8f411f4203246f38f511eea142c673845f101e09a42ce85ff05f639e42908e911482190c32e830105421bec10d8219028a0d7c7418e6d0aa63a2c30f8ea10c46296407a8ecb1d9e3b747708ef90cca0bcc06d88911eb61a2c33c8f6d1ec63d9421184c50986149a180cb4313da0cf45a285c7073a0cbc59d86bd13b63d047d08f511eea0fe410d8219028a0d7c7418e6d0aa63a2c30f8ea10c46296407a8ecb1d9e3b747708ef90cca0bcc06d88911eb61a2c33c8f6d1ec63d945098a1506010fe65a189ed168a171c1ce833d134a0cbc59d892514320fe4158858b0bca1c7c43487730a46118a293c09f066204a2291c1cf0bb1142e35e89ef10761e5455d8940893b1c74357835c88472cec35e8f631eca284c50a8a4d0bc61c2c38f43f9850203244ea85eb0df2052a1eec86911da16da1afc85906c9051638e897b06b9050e67d814302890cde105814112810bf61d988e285eb1b9c35d821e85632c545848279968a0e744f9424b813e0fba123caed14f500de0168b43006e1adc45a41818ac236ea0bac61908e9051e3c782fa81db3d8c7b2842b098a130c285404586b2100201bc02d134a2d0c55786b70bda26744ed80bf08d200dc04e8299116201144d286f9048d01162498a5d13da123c59b8b45050204d409b85970cd224d407785af032e066c076830902ce1bba01bcd5704a609443188a471b4636c431a8de7051a00b44d285ed19ce08fc4a38a451b5a288c6f982eb05ee2abc5a189db1e82267423486b7017e3bfc7a88b391eea2cec6dc88a90ac227b46f78b451f420b0c41f8b37101e123435e855313de270c4dc864702ea355c12982510c62291c6d886351bce0a3411f8947148a36b45118df305d60bdc4548def058620fc2a986471676123435e8d69101e0a042b08db9155e276c7a080bf1dfe3dd437c8147030208ec1be81570542335c13489390806167458a87d70bfe0bec73c8521148219745098f650af229647508e8b0a6e001c7368d7b0a1200fc741828106fa0a84246835f06b2237c1fc835d0e6a0fd42648037008905d62498a5d14e609a42ce85ff05f639e42908a410cba05d47418e8b1d4229642bc8f631eca079450984c5098620a43b5833104c6027c52d4247966e0a0449a891082eb1234140846906b20d9c46f83f906ba1b44150806784f2222c04c8388806f157c2a28451061100b65a189ed006e2cec59f8aaf168a165c016839d166e00fc21f8509145222ac19b80b306360c5403380ef0846148c29582f5013a0ac20b9c18d05f901e6151812280cf2d141ce8a110d52085c033406f968a08442e389f2805b01bc01b8b45168600b2034c09d0546222a016cb3f1676165c59b803f04221e4405d809d053201a445a899501ba11340168a2880df2d1401b8b3b042201bc2e38a1080df2cdc140824b168a00dc59d82110b2e3e846d18b391daa2abc0378e83017601e46e78dd1048e25b42468669053203bc13c851d032e149c0ba817280df0a0459f803f0a12165c19b89a9126a17b4397819703360c24037835310e90e260cb819b13f622ba135cdbb1bb22624460889884971be45a280371676084459b828101760a6413c410d898612d2057cdcf1ba2226412582470ab100de5a189ed006d02a60f7838880e314c47ad4037967e2cdc01f8b45167200dc3b18b43155e0a04038839d087e1bdc06485a70a1228a445580b3015e0c6c18a82b713e62844079858d162a1bc41ce89250afe20240c783dc80e300dc5a188b513a200dc77f8b37050239bc6ab825304a218c45238da31b6218d41608947148a36b4511863b0c7e2cfc01f8cd71f422d1459c85611ea22d0c5578f750ff21fdc40b881d00e22abc4bb40719e82))) (q (ReplayFast.packedGroup 6 0xc2444a47978b360f4a2edc36f0eb6184c3cb44a9938e250a201cbd9080505f60be81770bb6100c2cd8213095108560a9873883b7165c44441c583b60a040e241719676165c10a81708f1f156c1ab46cf8d9e082c30c882d04c50be605b878e85732cfc18c82b885ab0b5417c46b38d6617623fbce6f167e21442918e971d32211c30f426b84d629e23a6c40317b210823a5c74b0e9a2d423fac61d0e711fce322864d0ba51106140818f08811f9e11f85328f9b3a3c3e5cea50d25150e15b85428f333afc3cc46519672368c2b086508f2b136401645559aae094c1288db113fe155c6b485330cd636b46e48555001618d429c82f70cae20fc7478ea50cba39dc74588510d2e133c7708f631eca199434884c3149a199c49782271122145439383911e8a187c4658623010d1e4e4de89828f1f026409544cf8d2e133a3b9cee31ded1d7636d89328e5f35ec0ff8d7c8ba326944f483d797ae1742135cdbb167609ac1eb89888e5b231c6bd46f78f26187a35ac8af06f91aa600b8013129119be00980150cdd18ee008800f11450bde31d82f6851b0a3417b463f8c7618fa1dcc28d0c7d0bbe1dc82ee85ab0ee416a465d9482197234bca411d9d1a4e5208ecc856b0ad4523425184a2291a175cdf505d519ae6c38a448b372d0c58a859b167504860908b3a86cb171c1b2438788de0e1a318c693168918a635a8b4481f71bf407d4127824e2d0216ec2dd16810ace41e82b28c17227c59f46098422281a301c9f5168917fe33989708bfb2ab44a245ad92421e520b9c47f02e50c062d6830081eb210c501408781ea1f32017c19b005d00b65a18087116a00b217dc039026607c4023807481f303e417d44bf897a12fc19840fb8c3220b4398402d81f600b42f5c9a510a50dde4258377169d178e1308a5c86bf04d409b884b06be121c25e81d286f7212c42e436d8fce29242eb434f8c16180a171c2e3058d03ee0438b43116a00b41b68b37167e14241a78b3f007e0aac21f8b43017a0a0407d89bd0e5103ee5148b3f06f6142402d80fb0d3e059c0e04579863615e22dfc191031a07e22cac86f05f515e60c8875c866b0cd47b1453196762c4c41685308acb20b43b188148ab32c34314436d96860db45a289ec86db021c5a188b51686021c3788b3f0a122cdc01f802d155e0db459f8b370a1200fc424436d855610fc55b85a3062a0c6c442803f05020db415b85470a8621cc0e589bd16760a8441589e48a533764518435786ae27e21b6c8af044626f423a861906d90b0e29482c28a8f084414c8542810f2d0c0438b37091a2d144f6452b92060b1228ec9bd0e51142e4428a3c87c714f44b043d58b0615d21ddc9c104110d3611d837d0ca624e20c5c18b0bb10b0634083e2857b11cc2ad41bf8b3a089c239415b9196142a0a2c29904221bea07ccda310dd021e5a1808713d902264d2899c810f021c5a1802d155e056c59b8b45073a171c19e832f16722cec35e8b13134a02241098145110a26f44c3872908ea13b407c415b810e00b44d289bd133903e632985e2811303545a285c7073a0cf41978b3b16262ce44f786fb011224e404286450c82256c44a847505822452044c0d5168a171c1ce833d065e2cec5898b39124a1bec50c858b127225542df4087968627b459c8b45167e2d0c0168aaf166e021c2e380c9095e22144de88e10c320d9418d8315057a22bc1118a6c810f2cdc1408b45168600b455780870cd22cec58986bd01122cdc59f8509069d022644289bd130e0eec47085d914da184c0df88a702ae056c38f85e2810f2cdc1ea80bb167e00fc1408b45168600b455780ef01120a641be81970336021c5a283090b2e1fd434940878a120d3428e8885137a261c295899d010d02265a280bb05022d0c0168aaf0ab2022459f8509069d022644289bd0a8d021e044844d08ea03e402d8223010d15665a18b3b0d7a2c4c55782230ece194c11a893906fa156444289bd12c2238430983488ab322bc0cb8b3f074e11f41c443d596860f522a3c98714d915165a189ee8a832cec5898655107614c635e876a8a5f1f2c06d4043808608320e3c1c916c6071a293c9471489148e7518a588a173d14298872689632cdc01f85a7050112be2e3891a893b0a040cb8a2e88471bc45484357830237621a6c2af069a0d5c19d4407938a1fea1fcc36f116d042e41d810a823f117c08f83e88583171c16043d788e6001439688768583275442b82c087ab2324336867108e90b76434897913d10b063cd8388849b3b54443885b1dee3a844978a5911223b2429782dc848f184c39c41d3896a2e14257402f81a200ba079c9a113722672016cb43005a2d144f64037813a022c30e849c805b00b45a183f9006e0e7407941278c8a25fc42f40f3867a27b419740b18c2e1392016c02d006e2cdc16083f9073a2abc5a189db060227c421181d313de117c28582470416297405e8281031e0a742a1818f0502123c35687dd14d229cc59d8b3913da269445a899f1372270c3bb80b10c3a075c291823c8163088415b82e5053a123c19e84e1024e1de409c809f049a03cc2a0884b016212d2126c8b5000a0074247833d16722cec3b183d70bce0fcc126858b080e158c25889e902d222cc2f4823d0fe618341ea45238082225a1eac3d5043d148605e851b0a262dac4258404848f) (q (ReplayFast.packedGroup 6 0x422262cb4313b5075e422829d0176075c08444c396761d8c4294497923e01421c4cb43143d092659b8cd704910d9e10986fa849b019c126848d166d0d7600d8019003a1ed21accea50cb909365a2891f005908961c88561167100b6028802c82872ce42e5814282bb154c73741438ac20e42043cb3f1cda154c73b8ea50cba1782033cb3b010e019c3b18b3880cf35a44608087044a247c0ae891d04760d747a08b450b8e3bfc2d78de709b203bc1098b4315562cec35e8f511aae094c6b88db91672368c2b08765023225bc673823f0a6619ac6d688a90a3e019c6f38d5704a609446d88dc71bba14e441f8d691ae2339c11f85330cd636b46e1800b0c6e0bdc5558a5d123e3e845a289131daa3dd430c873305420d64741824d1d1e39bc32189dd1cee197474587f706ce133c7b18f65098a293c260885b0286335c2aa40679bce2cec59c85611aae094c6d18d691ae22d0c55588c1010e057448e823b0eca04644b78ce7047e14cc3358dad1152147c112891f168a1364249835d1e82171c77f8fa11eea084c35e8f51167e39b41c48119123e2d1430c8ab100cd0d7626c8b43155625da112c087167608943b18b38844b2cec59c88c1010e057448e823b0eca04641098b3b16862aac35e86190e660a8437d80bb166d07de5a189ec810f23040438b43167603ec2b3415b93fa1682043c8c1122a021c2e38b43044a1bb42e285091dfe2e746f38aab1ea2355c1298d691ae236e459d825100162ce46d185611b6218dc6e38ddd0a720bdc1ae82a1107620a4673823f0a6619ac6d68dc31152147c41f83591676248459c89771e8215846d1891f1f42244c76a8f750d7a36e474181751d1e124c52e84750e72190c0f4824d1cde39dc4ee8e8b0cba1fdc34b84cf1dc23d8c7b28665149e28542628a4d1496199c4c388e510b6056c24481531d7e07dc38f893b01010d7659d8b431556230449086ed02ea098a1acc49300cd093645e88ad0b0e262c471408791822484112891512462d0c55588c9054203340438eff131a0354249821908ea2164110835d11da0ec44c34087919224541508de71146230411286ed16862aac4758b3b167215846dc8d5704a609446d18db11b8e377429c8d691ae220ec673823f0a6619ac6d688a90a3e20fc005863705ee3a0c74786431b863dd448f8fa112263b547a88b4312ee3d040438b3b167215846dc8d5704a609446d18db11b8e377429c8d71047e14cc3358dad1152147c41f800b0c6e0bdc7418e8f0c863b542a983591d4a2cdc66b865d007e203c05d886d0ca239e474585e110a23d8c7b28697098a130c5278ee106621994346824c810f39bc73b89dd1d1619743fb86971dc219943488667125e125c44888cb1eb6021c34586791eda3d8c7b28a4d098a130c527885b044e188c23988b091d700bc47586fb01762cda126c6671d7e0932464c8c116862aac37688c891d7086410d83a706b9232659d8b4304c6248430c84749147228c150891b166d228e46086ed16862aac59d82630c32159e4908474844b24543768de716862aac7a888c11aae094c6b48d7116762cfc73682250b8a171c5ce8f7515963bfc19e89db13e23e847a081191672368c2b08567054220ec673823f0a6619ac6d688a90a3e019c1c4456796762d0c30c826286cf0e0c25d88a286b30a0459b406788ca0d641b38b37050202ec033438992263b547418553166e335c4078554844b230448a856711920a840668359044a23ac1c448c991822cec3768b431556098c5a1892111910c7e18f840091d711f4457422586b20894110835d12d5089606689230232089449580d111d6240c022492b86fa0a0459b48c98c3211d22b3ce6d1bce2ce46d18d5704a635a46b88b4315562cec376893f19ce08fc299866b1b5a22a428f8e770ac236e41288db11b8e377429c840b1d063a3c59f85531d4a002c31b83b90c8e197446089131242247c76a8fa10ace23044908b4315562cec3768b3701761fc415082630c3211d22b3cf7513b63d044648eff131a264423a82210c32159c1ba48c9967e154c7528e831d16214434b8ee10cca1a441798e6d1ea22d0c49785e1092e3d8c7b288cb149a130c04382271192244248dc0bb0fe12456460891f16891bb646086f50dda0462066c21b019a1bea488ce830aa61e1a37bcb3b0d7a15342f286bb02da13b437b48f7899e16744288a310f9115ae47b856a920b0c6454a4901800a1c7a177c10f0929056e74588511d921a4476e892f02b60bbc779811b02261252476c21b04320adc42c82c681ab0a8406a86fa919311cc32848c79b5a22a2460c05100591d561a487550a7900264df8b11107a0022458c6510c3d228e42884ce8def1b1430983748ca336e43288b3a85df3bcc4958a7f0dee188a15fc2ef057d0856382861304290eee33983ba913f024c095489588d218742a54889856e1102217c329085e0adc4a542dd85ba049c10f480986de2022443c28b0cb522062c58ae7147521be59d882d0ec61d320a4c1490b6d076e1ce81da8287050c67e41819462060416141db88be076a42ec17b037a118a429c9c5105e1b9c42444718ce611c2424c36f0d8a18441ba48479de6036a220c0bb0881210e05e8900905720fc74745779dea036a10bc2170aed202630988e48ff70a242c0474d96761ac43ea874c8ff3) (ReplayFast.packedGroup 6 0x20c05a407d8742086c060807c85130a241eb44039676100c2f24325864a1d820d0c327034106ce48c81b283c7078c293466f803a006443b46658046007c43b41dd8472077439c46558232106a2e8c5d1168110a632a833d085a10a4197465593da2d0a277c59b09dd0b2616489cc893f11dc379449b893e059c24d83c300ba1f82328c61915422382285ca990a150eee48983ba8c4700ec2d145e18ce6271406e45d5982629722d0c07f1135165628188448063017401883c8842f01fc10b4587905e2a8c254406f968a0e74037456f88d2117c4cb45698686163c29345678b362c2c2b643ed876222141f64459826e11640944555966e00ec09985a68087025402187a08a973bd44654543912607e402681088a431874470451b810603fa17ac32105e9145e098889e8a27026433745118b2e21d21ebc44f07ad0ea652e8c12859f0b3c288427f8752241c13f4511874e1002283c4830df6086c26c405390ca014a1e2c997166e020c1e244db9b5a21846e487a689b30a0435a423184721af41184093803e0064049837907dd0d5e4de888511c102d61fd8093026202d2178c9ff0c5a35c41a18daf05e20d5c59c44d58a6a21320bbc43b108505860b0817710bd060628a8180835704c40d540979b76165203cc09700f1133e16c869e8997339c4078870898b39b448844bd96822484347444388862cda0b7cb3b02de15a225bc09d012900ae0e588730055125e1bc83c2886f0fbc23488e0880b0de43518a0487af141c3e743a98eee242413f439b8662027c4684393896e12f4425406d80da12b21c4c9130f250dde14e854286bf19cc516431f87360c7a1a9c4170cbd0bf621f836310850bd60d081f8820704e408142e595ce0d2a0b5cb450ee202c657380b082c7058c0b586a8858f271406e420f813e083a147c675114d09b64e08673132509361a5834907ad08b602a82a30391080632a834910f62c4c4b041e58b262d3a0f1c5570b1e0d0a0efc5970751075e098870e8393119404541c588b610ca077cda31b5a1e3c59c40b18ade3052033c131127901166ec82ea805b079401685c700ce09340e48923016224744908c0509262d0c45a89f102321464557826114ba123c4cb846904422dac0228a3711be08f459b8041038a077c0c6822d111502c60e4802d155e093426c80b1166e078c59f8509005a03bc21688aa81df078c03381e5167e142401681c9180a093424980ef168622d40c785af108a28dc0f9835f03ad078e59b8aaf049a072401684d903c6123c0cc808683c7079401685c7005a07942d78067005a07940e48c05155e093426c891d010e02c47a0892104c2244c76a8acb1f423dd4077818f04da3a0c2a98b3b167215846dc8d5704a609446d18db11b8e377400586370f7e27fc2ab83431b5a22a417582f70cae26d44078ce71dfe1d8c5a18f51116a11d44cb81e308d239b4100840b1d1e335c75287df0cba23da0f2c1c9123e2d120e4c795005903ae20587cc805b2abc12681c9005a123c3788a5c810f24841308a5c805b2cdc557824d039200b404380b1923a24841308976810f021c0338b3f007e063c0e2408f8d7e2cea043caaf049a00b449081c91676019c1c48b390ec6021c140891308be02f44c683010ac236e46ab825304a2124c6d18db11b8e37744918acb01d63b547d0880f001618dc7a08f750f7e2d0c7a8808f08ea339c290823f1d06155c2a983431b5a22a417582f70cae02c41108a95062a2222058ce6d08163a3c752865d016220b459d40b1831e0a7466b835d0d5a16a43ef8a81066a167432f8a311cee3a2c42886971dc23bdc17986810cf23db47ad889101b63bcc76e8ec91d7e0f4c58a86f6810f3bfc59d806707122ce42b08db91aae094c12881c9155e09340168921123a09842498da31b62371c6ee8a5d14d229cc4898ed515963e84407800b0c6e3d047ba87bf16863d4416388b519ce0374140823f08d2155c1a18dad11520bac17b8087155e09340168921039224741308b43116a11d40f18a5c810f39b4205808716d6144c28d818f01760a7466b835d0d5a101402587df15020cd41af859d0afe17342278798810f2cec2b08db91aae094c1288da31b62371c6ee82eb1cda102c005863705ee1d8c74185531372270c32b8e8f0eee335c3ef859d146202c404341e3917a161a058cf6503ca285c50988230bc9023e1c4802d12460724557824d16761d8c56582c7060220bc033891d124219cc254898d04c202f4140818f0926297423a86ad01d629cc1108a350162144c28d845b063e0adc158827b05ea078c147800502be253c3e381f906a6023a163cb3b105e24744908c050ce612a4130899714ba11d44dd8a7314d228d459c87770ec6205440b8b5115da2bfc2f282f5142e17520e4c4cb03920e2423b8067092e014449184e1167e145c2888b9109b62cdc370803f088e114c1c98b4e8393131426a84971672014449180eb058e2cdc033851909b61354557824d16761d8c1c4805112462d0c48e8921131a26441308281017a072441784a9098620544f886bb102e207408c8aff0c2e0bf20e4c3010a2e14445c8845f0d9a0d7c473894f086e02640f78377039218740b2854b07621d72163c067166e136c26a838900a2248c5c8824d136a1b6c1408889053a02ec35682c707620b9419887dd112a))))) (q (q (q (ReplayFast.packedGroup 6 0x9446d8462d84a236ca2eec2510015156e3ef855a8ba71f7c6d7455793fe155a2a6c9ff0c5908fe11f8556883f282c2a64039831e00e2167c7630f29005600a82ce86230c4442142f1874e1f3a0c0c2f10301036610d80d888030e2c20f430d861a10020afc47f02bd0c4e3598b4280a70c4c02944858b2e1212224c10f0bb90a0e32685d28347112414141638346058a321c9a5023211c22ffc5c3120915a622f80688a4f2a8445b44c58c6a131221ec281087914563218de70a2a36cc14685391b46136a286c53905191316286828c834f119437940d3834e18fc0698d5704a609446d18db109b627fc293431b8de221b20d3c0d31aae094c128800b0c6a368c6d840d381a609444ff862c81a7002c6d18db10c6a0ee431f8de709b613143514035806a069c18d80d2898b27fc31685690b02335c4ff862d098a2ce43dc85ff03ce2d12351cde716721ee44088b450422335c4ff862d0ad2160426286d9052e19cc140818f10a609ec2e286d510ea1dbc3b6879103321c5c35148119bce2ce44088de7167217fc6734811847e18b42b485ff19ae13123e8c23f0c591ee659d8db90ac22192082c131010604122a4c2d70a9114560058db30c6907b628481ec898b339c407819e812f145404b433b898a2cfa053cb3f05ae029c19d4225954e243a04bc225012d133e27e81c6831b05940c68451099e071a3c9c165038d0fde1fb8b408e6f1aa419846cf8c9a256c3ad43f787ee2232305caa70d9d107e21d860a881b2d04114801b043e103420f46f39676027414c84dd0ddd0e8e48f83a2892f2d041c784968d8b2a245a246558ec6205c3e845d38c8a1f5c4b485d28c8f2cec3b1882f0dcd16f62de88508c3f22ec46e8b448a4721442918a250c3d036600a80130b8e0362209c36f06ea2a9c30986c4881f104c207894c8c8709444ff862c8bdf1cdc5f1890e8253117c09445a19dd225d477540519682014416f8498887b067421e459d856e17142fd454d87e217bc04f859b0a9916066b4858f0f71143626d85388963368c26d4447888e12c2239c469138a222a204ca7d0b390c864428aa7130d0a0e14185af0a1a1602134c38f03f20adc2d040fd8c86191c5128e8e81df1e6c0bb400f9aae003c673823f0a4e03bc07e87bf049211ca12acda309b503f60078ce7047e149c0778b37101e09a207acaff0a59003e1088213166e27fc2938771001e086c07a833d16862e7413282550de22cec35e8833104603f419086f281fb2cec35e86f11066208c54d861b0e7e07d44f689f114ba27bc24781cb108a010459f8811102619543278793168103d659c89ff0a4e1dc44198b4304262a9c3788673138a1024108881514422cec40e852d01ea03f2451c59b0a59139e0fc830909cd227e553893e8a6727fc29943dd87ba2cfa007c00f002e0ada44dc05508c2222a135c26b0a3d1dc66f387710a3d22662038aa1036222da3dccd7106851ede08c89828def0bac3b840ef9672368c07786f70421041e5a081070785137626e8b3a8d9b1edc3dc87328c1710a4366431d967e0c7430545738b4e02842b948958b4e016c01548939686304c2ec487595422972436caa112ed21966e38ddc8b6b1ac42da40619d06154c4cd405780ae01841f748239542249a3e8c82310291afe59d85971539184630886be85c7087c38f864d0fa10b2e16582e290b7265c604899490a702ec59b43d587aa2d12426ca770f1d1a6e59f844b007e1a6a421c4fb0a3213c241cc2d3063d0b365a0838b0da50b0e16682e283c71f7c6d1859d13fe078c0778b3914620b0c50e8899000a21da3f6c2cd13990ebe6be8d7b1b9e374450e87ed099104362c18295021a0ebc406c1670419043616c810c90132d043fdc5830be100e6106869f0072225a142c28504f51fde1c8860f943a183a28dc0210a351fce05e80bf13251f3e48181f90612100616884008f5704643d5416d8bca05b42a647cd8b362c1c4f947b5843e1df40a687388c1f158444c8b3b0006282410643478c1e1d141a346b3949e1aca3d3c71f06921fcc10f479985420a743c447978c9a25a44b043038dce1aec1818a3e89872cec261882f0d751e5640d88b50845014e062803500a51e4e59d883b0d7a1e5c2a6478f8dca17522b9c05b0ae60ce225fc4bf10951dc61088b391b46231a2e6c2850b991d960c7884481170a640454761937a1d76489808884e70a844168272890b2cec2cd84850ed5057e10c815e8e1f1bfc1b746f7967636e42b08a328b9317245a283950ddb2d1415b83fe8dc322d45a146df808e042236dc32b0db513de19084f68d7f23cc1ba41ed83da059c0e645f58bea07e235ac74905511ab654d82a487eb22bc1fa460d891e13ec2ea46018c02183411e446785420a7436840e58716203206fc0df01ca0f02231c59b130905865a0846302c2119a0bbc39502ed146e59b83310a3608320f2c58d03c91aa60b381ed038d1a8e10586150dbd1a3e30e861b0532048a15ac2b51af609441298d57172a35f233ccb41166e2cfc22589b28bd7123c543418183022ce217ec30f05f909361268b40885f0cac21742c385860bc643682f080a7004402940878332021a2eec1111011077e0ef8b4485db171c1764559922617aa0b1c00f02c512a622787fa87af20e42544399954a156210bc5dd167503061cc8216816b) (q (ReplayFast.packedGroup 6 0x19dc3db42958de20f420ecc97f167e276c54c87d70ac61f0c3e0864911260cf44f7829504c2178c46888a5114212cc2c5858309be191459c40878c3e1e441cf83a1166e16fc39b8542806b021c3728b4315320b040ec8437168a00d459b42c189fe2cfa06dc6e514ea1752043c087086e2d1459d8b4303b2036c59f85830b8e0e743788875116a124c32a8a7314d2228c3ec87d50fae122420940db806a2cda043c529167e2d045a18a9916761d8c4f880db105e0f5c4e2841b0c86021c30b8a7309c9036e75f8e831b722cec2b08d5704a6177431b8cd70aae18b43dc85291cda18fc59f85530cae105c59b8b4313b6076421b8b451e82171c0648a991eea3b54673845f115211044fb800f0f9639dc7708e8b0cc6214434882f301b61bc446840db9daa3afc59f85531d0639b45a28441001e39dc74588511d923b740c7828106ba06ac19a8fa10d522a0477980db11223d44160452983b210dc5a28035166d13563a5875083df0c542de41d99686076459d82ce83b310dc5a281d9168607bc59f8583071e063c54c8b3705020d7426a86470bc2271446085f11091135674181ef167e154c6dc8b3b0ac2355c12985dd0c6e39b466b85570c5a1ee431f86571686276c0c78b3705020d740ec84371ea2214c7a083fd0f7e3bfc7d08f751daa339c124829d101e174c6e1804513ee0d6432f86671b46203c2ab8ce70ba6370c59f85531cda3bfc7418ed50e5614a473b8e8b10a21b647708ef7125e22447ad868b09aa3db419a80ed0b5223cc23487048be308a42f841ef83b207ba2fec18f050210120f7c509086e2d140d1838f166e112c1408765007e07cc0f788530b06169c09b81e50ae20cf20eccebf1d0636e459d85611aae094c2ee863716821784673823f0c5a1ee40ec8e6d0c7e2cfc2a98657082e2d0c4ed8f410f7e3bfc21b8fa11daa2cdc66b8249101e174c6e1804513ee1f2c77086630cce368c2f08ce7047e174c6e18b3f13b63d042a98e6d1dfe15847418f751daa1cac2948e771d16214476486911dba24bc44887271e8a1bc42fe8875119622d432a8a7314d2153c77941d996762d0c5a08a990a120a743b18b370eca07d4378882d0d7a076445a873f01ba05d43cf84728def3a0c41586f69013014c5a0844b071e0bc40b188088beb0c9441c81730d4a17d22dec03f0a120b4455b4437968627b21f6c3ed086d0dde378856486cb39e474585bc806b0a040c7803506ca0c541bb41ed850200fc0f6490982ba29c2482cb37007e10fc1688167018e15ca088cb37087e00fc2848a2f018e2252011c0230042229a087c10f022223e208bc117023623e200dc0190036229a1dfc3bf01be038607081ca8def1f2c0ae8844829b10c454c859b098505260a68148880b2d041c7844b007e14241e4835d0809095631682550ded033e06788588beb031c2fa48f7967e00fc22582db0d362eb4514476f8ede1caa476c6750fbd217e320891910bd223e447855891d7046410442bd857a147a408c5231d9116566b8859483172cec58986ba830b06140c547af8422214c34c45c3967e0c3c1b888108623064c188407982e601e40fc449f88d227143d744398fae192404742eb85d61584022401793da124c2fb4015871e005c23e801485d71e1417543238646170c24f440f968210e420740ab8156074a471c8510d2d0b965a0891705c9017e02f83c685d736ec6e188e305d5237616d858300b901fe5a0844b00fe2372349c82b0d25211673b8844881f2d0416d85830792017420748e78f0a0af241cc47d1071211636a884491c7368c39548df951a29ac52e447f919e265a228c47f08a113c618b84f087932d0416d8583079123765a082db0b060f02096c091026204b225ac903096923462478a5c909f11cc20946938f96213c34948c992260d2a463c2db06810b961728b40918713f4354435795320d5a25bc28701ba11a425b46018c02087a460c6730876113451b457d8b1a15f42b848bd8f72369426d47e390a61f8a359ce770d6522ee2c18a3a8efb18743be431188ee0c421f5c3eb17760fc245bc29d135d0a162d782848ff72d0427e86a90ff522c639182e28a6f39e429b48ad8b86264a455ca97128522a6407819f0b2a1bdc22048a793be230a451ca3b058a179c10988a28b03155c2c08d56902310fc40847959ad21e52422c7cb0d26210e5128e8a8c7319cc31c4549813a009a027c04f055d0dae59f836b0a9120fe5a2859700dd205e2e2847709e11aae0b486ab0b06091236fc1330dbd0c4e5a185d90626286a2abc557068619ac4a885328a3f368c59c89d90a3e15846dd872a881f103c34f481180760ce22cac7bf06850e2e3df872a867f2d041c585f080d71654035833e8fd300143f4477d80aa1cca3aac9670e961d522c2c5850ef90ab602a82ac8ad715ac38f47e1937a24b44b047df937a24b44c945db937a176a185c2d706151f3e04d806d0fc108fe11f83430cd625443f347958fa235c433585810edf355c3f3476d8ba61e142c78d56898b18cc262450d8bba18b431a87b90a191c5e2ee862d0c6a21842864447888e2cda0cfc7d1033d1a4e75386928d2f3a9c34b465d9d4e197236ccea50d2d03f641f80fc8dab20fc748440b881603f2359c40b1d210bae6ed82ea8a3f376c28f42b5856a36c2351c2b51b65002e15a800a84a3) (ReplayFast.packedGroup 6 0x13459f844b05b60174031404d968a07d45a08431002e160c02682d307b60f0a026c1f516862d0421886ed009a2cec3b18017137a22141f083e711160a8409a8a9911d1018e5a08583048a018c23b8b410b06112c27d82db079201fc18b87cf0e520e145064315847e0afa0facb41168a0e3c0888b411686213459f844b0dca2d1400b83c903ea0c6c18a848f0ba90c5659f82db0896160c18a431b967e0b6c2258583110a2a644de88e9067a183403687cf099a188a18ac33d0f9e00ec1b885a2821f3b74087862081c31efc07042ff84ae3db417f82d486071fa410642ff8a6a08fa17bcf510d0d0a8e7a282a285973a0c32b815d08150b0677982fe857735c433542b991221a0a151c8911eb90a5e7718ef885133b8433142859dc23be2005c00b0c6d096e005863484af3e8431542519f420ef211fcfa111a507464c981d11329075e04282ba80cf075c033400d801a1fe211ec9630ea907b60c781ec83eb23745a041f390be2d020f8c38f0af9079627e88d0809716cc02540698b5601a20ecc12d0ab5057e0cb815e83871a4c37b412d8aae174a033c067025a11a429041b38366142c23a41a98ca6242a0b8cb3f05b6160c34d850902e1067e055888c80c3272c3088b3b0ec62c4c030417188a22162070c19f0685037e1118173074a07e2061c0c3064a2d041ca843b02e6160c48180c70f360b2c16980df00ba0f0434f80e082df105c33041638a12231a0a6cb3f16820e5434d850900fe103c18a88590b7e1e4a09acb3b1626062c387411193b62d0a075c5c50f5d036e46a822f0dd102e61b4899e81532d141ca88ba810f2cfc16d831c802f0cf45a1801713b501864178302809713e42c4844f0b99005e00b89ed1685005e0258b450422005c2e288530d322cda029cb3f14ee02a2025c04b16762d0c167404b966e2cec3b18017168a17140d488c309fa014c59b804b0bc2005c27e82810352018400b8b450646271459d85ad105e1b8427e876303522694238891d010e2cec3b18017168a17142178b4304ba2a6415884c2810f205c5a1826101b6161c40a865515fe20744f883b30f02190a030cb3f0572070c24e83191209012e00b86e1166e0a040d488c3168a171442984410432086c08880dd08d21f74043801703522cdc461828110a62d142e286e10222037423487dd0882086c10c88b9009602e418b80ea80972d1400b86e1166e1714220821b09fa086427b88b91dfe3d040d488c305020d745408ed5167615846ab825319ce08fc12a800f1d0620ac6d182510f7218cc6dc863705ee03f442980dd08d206ac45383590cbe199c3b18e6d1cee0184025892f154220b419a8a811f422d147a08ed516863d4435e86c111963bcc76e8ec91d7e0f4c08683790b3604d42ec4087967e02e418b82b706121fb2029cb410bfa021c1ea838f167e01f45a1821904ba014c27b814c826b0ec420f4111850206a4461839d08be1f742e28441053a0a0436d842f01d71fb415b40a182e6030405040e79cda2cfc741855301d5036e5578519098502a659f89a50c0d028615180528103064c1ae87fa80d31404254405786f20faa029cb41071e064c27e88c30b060fdc39b854305a6125c1ae81f10dbe039c1df4037968a0e3c2184017886e005c01b8b3716862d140298b3b00ae08b2029c84d167e12bc429876306be22dc02a8465053a04cc445809f0132014c404890305e217cc0b1833101b61e3c00282d7091e29ac4f788b50d92037441889b916721d8c3728b390eee206c04085e90c8219143538601121500de01b8069168210dc5a2859707a60cf2043c28116820e3c2c183f70f8d01be4dd89a3132d012e76a804a80d300dc21b8b4500d22cdc0f385e080d3005c01b822d166d00de5a18037167610dc59b806900de2d02034c037166e2cec2d6806880df20bc5a280690926193c24283d280d3063c41786f115361af42ea89f113de11d424788130c2a010439f81f5112d012e3488ee10db2210c34b4047966e2cfc01f850902220c3c21f80a0806f2d0c01b801708ca0154429877901320a7402587e3086e01a459b8b4105020a240234069886e2d1401b801708ca0154429877901320a7402587e30b5e095c59b8047968a2d042c1838f031e04d409b83f70d3e1cdc0e58505006607943184037886e005c232805510a61de45a2818f01322cdc0238037167d011e140802f145e0bc201bc017167611943f1805510a61de404f8b370be6063c3b186f1105a0ea445a8475011e123c12d89010e6d00d625585a109a9005e21b80351686015c59b80bb006a027401b86e510362d0c21b8b4504220a5c2cb806f0f1e22d400b80db13e2237c4f78b4101ba11a44e189b908e6164430e80470ec61ddc51587bd0be611d411e87110bd1015e5a282110b2e01bc2f08017168100de59b8437168a00d42cb806f042200dc2f08b410bee0cf201bc437168a00d45a1821100ae00d404e818f05020c6c1ae8853086e2d141088699052e0a142cb806f168627c40b98a99006e214c22c8b450b76063c284803f0eca02a40f9894d090e01a428480870abe0b5c47f40698ae20cf201bcb3f058211a423985910356273c30e830907da1bbc37983e9006e059c1d881d911c9015e5a08016808f165c2f080dd08d202740b8816f00d208dc184804700ae12dc10642c181ba))) (q (ReplayFast.packedGroup 6 0x7b62918696823b148c76540eb90a23b2a070c11d01d5020e070808283171d8c0c5406180c22d1206ac82d01a9004e1c58408801b004c006404d94ea01320f5c1f116890386070876c83cf14e426282ca83c3171c06e41d9805e142422881f880132a7c00441d5833a13c20b1cd7b1afa1cbc26940318062058a0dfc7430e8e1612070c0e1018d06ce01a854f10521cea0d5ced507fa1dd20cfca430b69064e5a289ec825b04b46e14191890a09e2041c2bd0b1e0ebc6ab8082831f2a9c7b288c5142a11220c6cb3b0c9a1f5c10b418b96261af441682e2827f3b541fe852e827b0ff43b9401987220062052c505095a12cc05284b9041903467b18f6509760cd4260813d027d013e068804e808f1b74023412386b60d54091413f827e2d3a0b9c2a10ef905c611d896e82d71bc45348a8f14b903fe3dd80fe82b7008c0df414d823217e209ac3651d9104c655086dd0bdd044655386bd076903fe53f887681d73a0c484829281c728040ad40df919a152c3dd86c70c49036635e8aa70c3620ec1da40c78a9a160200bc017168a27b45a140c38fb6220a05fc2b50f71006619d8018817b339c40781d880df01bc3bb4029922600a205bca0f1eea0bfa00bc017091902864e08913040100a65898028812318f4237408d9082271c455408383b22762040c7870c4d01e6489824c80d33dd429a40639eda13a2030c5830a55017e338899280bb13bc2ef40598cda1f7a02ac43f10b210ca026c9a71042167a023ca77075100e630e888a805322144de879680433d44507401f8dba21b200cc6250581005e00c8017122600a400c801700422704339801f122622b40108017003200e400f802100322d0c18881b3002d00e61dd8b3e805305ac5a140218032008400b8b43055622d2010c01f0042005c5a184a706460d5c30e8568804300645a18021002e23f414389ee80432d0c00b8b3b00320a3c010801f168617fc2534021967e2aa4010401f8032007c2f080291686129c0f340298032005c00f83bb167e2cec1af818f050207bc02381b31685007e01c80170032007c05f82aa803f00a40d58465003d00e6014801f017a11840d5401f802e006402680170032244c4de87f3005204c400f8091084a18741ab8b42803f005c00c8913137a1fcc0148131003e2cec3b1880516860d5c4f8851d0c3a00840848039167e0a840c584ea809b0aac5a188b48053006400b8029122605ac5a14029802e00645a18029045a0d5c30e8569055623b433b847480532d0c0148055009a0174234805911160a7202ec01901ba22d202cc0171686027c298404d968600a40268b3f0b861424187836b041a07b2026c01716762c4c00c828f0ec627bc13085d514e629a402689b7137e263c3bb829d0caa226c103853d16a2027c2eb8953142d013600c801716760a3c48982090cee11d2014c01716762c4c00c8913137a22144f8851d0f2e008459f8605005200e600b801900422cfc01f81ef0af210fc19c842d111100a614389ee804327bc447401d8b0600a200cc33d1686129c00e801901d5007600b8021138219cc5a0806111ee2d0c2538583003a00e402e805900722d040108673002e270402680611686129c00e80190876030c02f405d87f60f1202cc019002e2d0c25380391682008433989c100c223dc00e858300b206440b98b410b0610ec02e82d30d4a031c04685be80b30fec1e24039822201345a080171686129c2c180210ce6270400e807900b209b4496892904c21754247818f0d5200e202ccb411686129c03085f50031008600c822d00c100665a180170a82006200ec395117d00665a189ed009a01840888b45003a13f40d080191682160c0108079031a0c1200ccb43116a01345a28061003a0c8c5a0801700d2160c42d844d0102006403180b7071e2d0404184fd0326015402e83c705a6016420a841105ea05940e3894d08d60a9c44540818326230c27e8038803b2d040308b450b060074026818f16861aa424786f10ba90076040801d05b2125a040c0551686005c1988531013e214c22b407996820b640cf40619686005c03c80810c72129c03081e681032d0c00b80790a160d5c30e8b4500c202045a28b431682005c054842d0d5e27bc23a89eb01be18ba040c8ed08e901e65a189ed009a2d0c00b8885137a2a6447483570c3a2d040888b45010202845a28b410182160c21d8395060202f40548171085a109c2dc88f50d5e106417d807905a6074c25f849b01c612b2050c0a1029902060268b43002e04440408b451686005c44289bd153223a407f80bd009a2d0421d8b3b0ec604442c1818f0502196c06c8171026a1ffc0f286a9067d02060a688b5168a22144de8a9911d20d5c23f88bf089a0a04040414d910a26f454c88e906ae07540a640619686005c54c804d00c20a040c78405167d075647686fd08e9053645a85d503c211fc0f581d5114a19e423685ea81ff01341808b3b0ec62d0c00b82a1054e04d40a6405f9682020c02f80fe80c7007c28d404d809a2d0c4f6404d83ea01340318b450b8a2d145a0838f0c05018e1af8b3a809b2d145a0838f053a07d45a285c5002e013402a81f5168210c423283e7111501365a08b45071e07d45a2804d1682160c23b8a3b0b8901365a28b41071e2d140fa85c5002e26f45a18b45022207d45a0858307fe) (q (ReplayFast.packedGroup 6 0x2d0c03187670ec601bc44f89c510fd018e59f805700a62d0c00b89ed1676064c1598d691542031c35188bd0ac236e4031806f0de220b407d816b14ba22d419e847514e60f4c2cd84850a5a05640e8877680df35a459f89ed13b63d447a080bb0aa63a0c736800b0c7e195c14083fd1daa3bfc6f3853913ee08043338ce7167e276c7a0880f0756355c2a98e831cda35a466b865b06fe27643e488e3035624bc15e8a0f01d61a1c19d824502860afc3d4831480c72cec41d806f113d014e02b8b3f1676005c5a186bd00a6084c3b48b45071e17141ff405380a61bc4416873103ee18745a2858308ee0e3c1e989310b36121412e842102da027c4274053968627b459f80570aa63a0c73680171ad22cec2b08db90016379c1dc8657168602ec7a886bd07fa3b5477f8b45071e17140298b4313b5014e7a0843107fe166c0cc8da319ce1f443ca835d04aa1acc0ae87c90cce238c0d5892f141e1a1c140819d04e626b4210816d0fb6063c05a82510e5a0afc11f80631ed21ec44668edd0c4203ac760833b00a61dbc1c8406f95421b9c4e2887f05fe0fe202bcb3f1676005c02b86f1105a1d8c4298b4315361af40a587310e761874037801700ae1bc459d882d16861cc430e885303ee2d141c785c507fe0d0c132832713561692037c9ed03261c6c0b585d5067a22d42478a7307a60a042cd84850a5a05b404f87db0e3e0014052808d00dd029623280b50cb6222c264820d04be059c0e3405780ae2d0c4f64057870a11941c5833d002e35a41c68ce7167e2d0c38d8d570fce0a047368b3b0ac236e40058de707720a1c3ca88bd0a72102c5a285831e8202ec40783fd1daa3bfc02b82a10b520df437c819703361754134848f05a612b40368da3036a229c38c8d7b13b21cac3598391040214dc33381ed03560af408e8cd70525015e5a283d30b26166c0f58017071a2cfc5a1871b1aae39b459d8de70d7a3d442c1838f1e8202ec242809f072a084c3b382c50b5e27bc5a18a9b0b06250411d861d0baa04ac28b848f0266212c08680a50bb2059c1d88056872b35a467387e7167615846dc800b07720a1c3ca88bd0a72102c35e880f07fa3b5477f86bb018605b447c872d1302143c4ec86b30402199c3408245057e08fc1308a0f125e06ac471853719ae050a1c6cb3b002e2d140cc83d30679066641d8b430d7a2a6c242864f0cfa1a1434489410332264a1c5cb45071e17140d08342870b2d0c4ed437f99ce1e546b484cb025b04b441b850e81872cec05a80c30b510de60248a8a86d72d14108843d018a18a21b4cb4313b50d9e59d883b0e020fe21aec79506b9024610f871f01210d96140819d0bf609cc391435f934a23221aec7710bf502fe6f385391b4602fa152c04908390a3e36e8a9b0549091e0ab87e083db238c14781ec829f2cfc1b784f30b32184c0a74035806a091c24a41738a2e05cc2d4434d8df20d321adcde713b2368c38c41b98d7a2cfc53b88fd03710d6659d8b130d7a19340c6893906cd0d562d6896f08e90d263f782a1123506e659f89a506aa21a40dc811906910d5610f87b50e110d2659f81bd0ba1067e0cf81b286870e34376433f90520f3a107c2350691018605d8b450df60184107893886733b541fe8524858f188414782d8848706bc0d6826881632d1448f80b08417202c163415d9d0620ac0ae41f590ee0a4a0adcda31b761c647418b3b167209ac3e4862106fe0e0c08b8243026a18840ad839081c3368c0708b38829b1dec0a6820a828f1af40fa40ff828e04d2070c8cd01fe038212dc2b504b50a1e14386a2864b239c28f4171953605c2191ced507fa05741b9820080e324bc03842e1937e0e62054c33d13da02a2038c2e100e10c764de8320809f0a6402741f58fae1c7c43c831282bb3a0c0fa820102ba1f22144ce830d420a2218dc42b04c10c3e3ba830d8d0224bc507824504c208fc15f42bd9e820ff476a813f05790ae619e89ed168a08442fb407180e20ae216cc53710210ae67a082a2845b11f41cf830c83e307c44d8822c855f15dc50782d90d0e0c3c16040e19daa23342a58ee91dd629fc31289790c1e0382156c09d055a1fd415740219e82211c15c824505aa08fc0108260862b08fc076826085df1f24177431184222cec58986bd04260a843cc88b0857b3b7415e42f78432086c17842ef8c421dd476e892f057b233415140df9d7e04d476e8285125e0a8c177811501bd0a8e15182f7048a0af415f430f9dd23bac3dd824512fe0b54089c981022504d67418134860b3d0416c42b393860aca177cebf1682233417780df9d06037a17fcb3b0ece298a17dc21d090a27ca17acb3b10761b9c325821305610b6615182f7048a0b5415ec23f00d23d443d842a589ea2f44152428f8046045c3fb428991c605740f6413d91c61884147813d05110a9e1fe81f0853b001c310426d9ed209b2147c3fd02dd02de76e8681108e02da144c667125e0a220c0c13d030101c60388687048a0afc11f88d904c106064978181057d0a2650782b904a2098418a4181941e044e130823e800f060404b8e79000d0286089811b01410a1e3ca87d10b2901a67b7806884db3dbc27442519eda0942130cf6d00d1095e73c86d4848b3dd412b422d8cba0a22104c417051108061ac865e83eb197432f41f18cba19820f7c7851445) (ReplayFast.packedGroup 6 0x1d4c3ac844d040e014203ccb450c121b745a18b3b033a008c01f828109f6009c5a285c5017609f448d8271053e119c10c821b0c3a13c418b863b113a0c24168878309c2114c056404b80f22d02013c04b0046140c0ce803f112e0a040358027168a11dc5a08b450b060b6c0d1844b071e0f4c24b83c90b2607f2025c0271682012c5a285c50b2e0e3c03d836a8097009c5a0804b168a160c01182db08ee13ec5a1819d004600fc14086dd16762d0422585c50176246c13e827108ce0a7c10c821b0c3a0c5c44e84f106820e5c059810680db057c0b28239039a1d2439d4027968a11dc4d285c5004e08441d180cb076e06bc0d6832c804f008c01380bb168a08b40484027802e008c5a280270176014c1198b3b12422474036898b1242247423c890b168501b606e8b4315421b5c35e82b312160cfc0a0865106ea1ce450a81b1144223bc4788267076606fc10385d680a7248448e8b3b08ee13ec2e2849d050200fc0ce85fb154209cc10d831709e200b416882b7113a088430e83811685009e011805305b626944ce8469019617b45a2847709f617141ea8219043602c45a284770b8a0f5410983d30b362cec00b858316861af4061821b0046086418b8aa7071e0b6c27d86dd0d5608944ed809b00da051c10b85e50bd2027c150828b004e0df410682c9048502c601681d4814b0b440164091805e1672029c9a501962d142e28053042617ea029cb43134a032c5a28477004613ec2e28053134a032c4ce89c301e626545a285c501220a843f8409184662cec00b86bd01222bb41e686dd0551024600b8b3b0222186430989a513de242c36e86ad02aa06ec0484053893a0a0401f819d0bf6086c278802d06660b5c3c54023804627b45a14023968a0294108805310a62cfc0118b41002e165c5a1808d8bc20e244d288b5011a22e42b786f2814b005c011805316822cec59f8b43011b03ec4f889ef0f55022648e801712422cec30589f081072cfc0a8824c80a7014c5a18b4513d9014e02989ed1685015e05d81a680a7014c02b85970422022430f808d002e008c5a0891d1bce3afc05d8083014a069c10589f11685029600b802316823afc6f3805700a6023404485970422187c4f985bb0b5e020c48e8b431cda379c00b8d691b46096c1dc8b3f0aa63a0c32b8dbb056a0eac6ab80231682015c76a8ebf1dfe27c466b820b018e132c05e8ce709b6056c135880f0a723b74422829701c208247a88070810724744908da31daa020c5a18aa1123a248411d861f06aa05d439882a10a220d840e440839cda35a415a8b3f04763a0c06384db0a72039c5a1886d1e823bfc6b4825b0772154c32b82090cce21d45398a690756355c55083550d7a0acc6738cd7049206cc407808305dd022659f805300ae008c5a089a5011217b4234809d0532022c065859704220a040a2837d032e066c19e81df0612162c29f86ef07de0ec41b081270e161032046c05300462d0459f85c5011a207c21e408d8422165c2e289f3073e0e84431829904dd014e0118b411676014c5a2876901622d0a029c05313da2d0a029c0531e82276c5a14053802e008c6f38057011a014c5a08921123a038c6ab8e6d1daa3afc6d1823b16862cec2b0889f014a335c05e89d8814b2a8477f8d69167615846dc800b07720ad43dc853908162114104866706aa335c673880f0149038e1d58b3e816b3afc42287c91d7e2d043ba8285021e1252029ce6d1bce005c6b48b3b0ac236e400583b9167e008c5a089a5011a17b467382870f2a22f429c840b101e1adc0298f4100ae3b5475f8eff0756355c1ad88450412199c6d18cd7014b35a4204839105b23b7414b892f054623342a587bb14fe07d4312408d9676005c5a186bd033a0a042e2802316822a6c046891d124202ec1398a8308e902365a1801715362cfc59d86bd033a0a042e280231682269435b80cb0bf609cc046821d02ae27bc19b80f708e9023659f802316821adc5a18a530b8a2cfc5a089a5019617ec1098b3b002e0a040ce827315361af44f7814f0fae023c324833713e1015e59f802300c62d02029cb3f1682269425e80e30276061a011c023168627b2011c057002e014c59d8b43004621bc41686f10f12062c298864d121a2a6c59f8b130ec614b43e986bd05c21b84211885b0bb220744d1847a8047008c5a18b45011a2a6c4ed82810b0602ec14c80c10cd20df426c85bb0b5e1be419e82d303a61d3c0b381b70d1a0e4c198408d8c122d12011cb4300a62cec5898b3f014a2d0c00b8b3f1cda379c6b48b3b0ac236e400583b900a6150467382870f2a22f429c840b0176203c58986bd168a3bfc140808d13b61c6c7a08d571ea2151466b865b069a0dfc2ea833d13b2123c5348a73004639b429b83911b461022011c46500462cec004854101762c4c35e89b712b6255c3bb824f112616a408640238eba3b0401180ed066a1e642d440a58a3a13b405286530ece085a052c31d08e9008e3598d69108a04f41538023022e199c11386810b9609141638180811b0a0400b8a9b01762cec58986bd0b0617140d0891b09fa17ec1b289db0a8a1674150821304360d34169878905c62a4c25a406f818e35a4438812c80c726f44d289131339014e5a1805313da015e5a28211067a17da029c0171ad22cec6dc856100ae014c06386a3117a)))) (q (q (ReplayFast.packedGroup 6 0x13c1848056804f1be413b823a800300045a189da80032d0400085ad002e2d0c44f86f508e900465a282110b2e0fd41d089f2801b227c4e2887e800f0d7c5a040018002355c2b08de71b46001c4ec8cd70179001e5a28027173a005c6b48ce7050e1e546f380230002368c26284db0a7203f400380bb0a1212747a0803f0502355c5a0801d1686151454d86bd16260d340088373005e119418482f102e6026400680850052005c35e8a9b017611940b98281168a0a642cb82ad0116273c30e877d05061b343d684c9038205a42ef833d12f900a6014872d0c9a0a0c49c89ce80533d446b48ce7050e1e5426284db0a7203f45a0855d0fce203c2b08ebf1b721cac1c882570f9605bc66b805080232d0c54d8f511682157405d8ebf00463a0c37b801f06ae018c44280290532184c737806708561f244eb86210021009e0008b41000e2d1414086690176008c284849d007e005c5a1854515361af45898359069a007c0178465045a0bdc18482f102e6141c4f982a112721e641f283db0e761df44af831309920be418581c10266203200fcb431626151418e8357110a11d455c86130ca6083c3f0400780462d140008da31daa005c6738795101e142424e803f1aae158400e8de716863d4435e801f004e0dcc017846506120bc403e8099007636e438c804713b221dc003402799ce203c01689d919ae02f200fc01716861af400e8a9b1ea23b546b480011aae339c3f382870f2a02ec4078023093a3d0414085611d7e2d046f38b451dfe19a428a8db90f720d6c29c80fd1b46007c1b9802f08ca08b417b82f10a0e1bac04c82a10f321df4095813301da1c9466b83530026199c1c882570f960044013829c808f0c2416b82e7012a14fc1f88551015500ee54d80bb05020a642cb808b06fa1bbc30e86f902ce1ce40fd8a5c800f35a41438795098a136c29c80fd0fce3d0475f872b0722095c3e5803b0c42335c003402d8f2a35a414384db03ce3d445a185391daa3d0475f8eff0dee082401d8667026a009c66b8096803f3b547a08ebf16823bfc37b82090cce007c07f80279ea22d0c76a8f411dfe19bc33287a901da2a04187401f9ea22d0c7a08eff1dba0a5c497802d0609004677f816f0ee60042000c001003a007a000cb43002e2d0401380531536011c0048001009a1b74024405395361b7441d80a1051e21ac1a3867b0f4d012600b86bd067e2c4c14c8913017611940e4809d055a1df44e787450e8208f43de87a710f60d444b98960808f36e47a08b41004e1574407801d002e163c2b08ebf1bce35a45a18f510a82011c0248ce71cde1a8c66b806f10e2034c3dc89d905d603f4422816f00a60e446d1840880a73bfc3338e6f1682157475f82d90ee624bc5078687048a0afc0988029063608fa028cb410aba3afc77f80070c421dcc03888cd0c4e0a4c0318e6e80932a6c36e879519ce0d5201dcedd1d7e2d0477f8209052e199c4978071005b283c46686871dd23bac3dd824512fe044c15f40278046007400b83ab1cde034c00f8f410dba2a8446f8875026200042328ed50176203c5a0804d0b1e158475f8de71dfe35a45a18f510d7a227c15980270366339c0768795050e335c26581ef0a72102c1a986670d02091415f823f04c2283c4978775108a27641bf8db90e1a0a64156402780760dc4024813300ea107435a4001802e007436e8b410002237c0284001802e031c2b08b411bce00044ec8027005900065a1801d002e00041d58e6f01a61b745a285af0b7635a406386a30b1e379c44f8cd7099607bc29c82cb00a5014648989bd00122a8402686dd1686151435e8b1306422214485833f0ca60f8a016c0170b1e35a46d188e719ae132a013caa10216101c0ca820a8003000405d8145168900060008b428023199c18640019bce007400b86dd113e339c3e887950a1a35a414387b90a720b2c55086bd067e0acc6dc880f168201342b08b45000216ec2d7804711be39bc66b837f13b2014c58989bd06422214155853d048e11d2000cde7003a005c15980bb101e04c45a0804d168a009c4de83210e5200b42b586fb00a2004400040278dba227c67387d10f2a14346b482870f7214e41658aa10d7a276c7a082b31b723a0c5a0804d0ac23afc77f8ed5004e368c1a987190cce27640e18775125e0c144668edd026a0e4466b840880a7005c36e8aa10d7a0cfc159889f1d062d040268ed5004e005c55086dd13b63d0477f8ebf06a6199c46f887501762d0402681c30f921dd449782a3119a3b74310838311f61ba406d8207045e0a44545861d09ea1ce447c87030e0e1faa028c0cd09b100765a28477003900f6673880f0b9500d630e861b026e0492016c6bd162624e4329847480032c4c10982b7042e00040d44027833e00d200ec027168a008c016803d005a009c00e403d850200fc281819d00d6225c0ce8503007e0a0422585c5017609c4082821904360c5c01e401d802e2a845a285c5071e0cbc59d8023089613ec2c183d307aa021c5a189e70b36086410d82b701b21af418b86b901760ec41ef846301860072016cb450b8a008c03c849d005a084421e80c5065900b603c8b431676008c5a2849d09f6067401f88970202059c2e2801715420a045a086bd056602ec138805304e6086c079831709e200b416882d7113a0d1430e8735112a) (q (ReplayFast.packedGroup 6 0xdea028ce83009a39b401a803b002e011c59d883b19ce1e543b887c9167e154c75f86211ad215846dc800b1bce0ee432b8da3056a219429c89f711c62d040f882a10002032440787f103ee01447a080531daa3b7414b82f316863d44157862506760e4466b840880ab2d043eb81270c8a20644c889210bbe21d40bf88b31509014e5a0801f167501465508976809f12e41984035802e35a40238b3b0ac236e40058de7009a39b41dc8e83167e154c32b8001019207dc01d828101aa17ec4ea827513e6066c2cd84850b26027c5a18f510d7a276c22f889f0e621e247a08ce70c3a00d4180806105221e54143812508ba2d0475f88650266368c29c87250e32039c4ec816f0f9218843b982f30d02091416a823f04c2283c4238edd003e3b52026c04700922cec00b80010192035442b8b4308be1cc402a8619044611d2024c0010076086410d88591529011e01d80010192051201ec43f06321a7201dcb4513da2d0a01bc16703f500c629b88110eea0bcc05b40258f662d044d282e480471f5c0b68819011e166c125401d8426200c4ea401b8c3a186c3d1400180022d0c4f6401384060832000cb4300260ae45a28013071e000401180170de22d0c30680bb08962cec00e8b43002e000459d882d0de21b4430e8789168a004c00d80230c1a171431d848113b62cec3b18b43154e2d1404d8025006d007600e886d116a0cf404d853b0aca221c24d40258b36051c2964013804600c400b8b430002004c5a08b45007e2a6c37882110176178445a803b0c1a037414c8469093e12742cb809d0a9216a430e808d04621ccc41684dd0de608341848025014d00ee45a82aa806300045a280130422005c05d82990062004c3048b4480632d045a18a9b0de22d1414a88b501ba127c2cb809d0c3a08c43868738805f20b43b186c30cea19dc23a402d832e01b2009cb41002600b200ecaa10de22cec41686bd003a1cea016c01700021bc459d882d16861af454d873b003b1bc459d8763116a0acc14a83770caa03740f4881d137212243bb80f480272d045a18b4508ee0004429819d0046140c2e2803f0502005c59d882d0d7a1bc454d87310e76187431d82cf094a127410281ff06121384009827b0aea0a7c2bf84871096111a009c4770b8a086c15b80a509e10006000801300762cea00dc21b0a25005655084e317c60852009c01313b62d0a009c02300022d14009801d0036142401f8281093a160c16d844b071e005403f88af074e072c43980308037005c00d80d91685007600d8001001b005c293861b1542226441d8b430d7a003439a87670c9e054c01d8a6e8037006c00980010046112c5a2838f07920f6c1e9833c8037005c6b48ce7050e1e540098ec100022d142c18f410ac2008c225801d1bce3bfc76a838f07fa1f143698da300fe21dc26284db0a7200b400080131d82005c6b48ce7050e1e546f380231b46131426d853908962d141c787c5003a158403f801a805b355c01d802d0fce36e474182cb064a1cac0e18353072206ac33381350579006e7a88b4307fa3b547a08de7168a3bfc01d8db90e32276407e83530cce006c016c58305b600b200dceff1d061bdc0d5892f141e1a1c12282bf047e098403483350f62006c19c86210f921c6c73740138026008c1408001017600bc3b088f6805f112c01f810505b6018c3468a2902720a0c302851d1685004e0008b430ac2005c00985ad001a23dc4d285ed123a05c423a4013968a008c28480010b060b6c2288de7002e339c3ca8da3007636e438c89d900260054017826880273bfc000801719ce1e546b4828709b6379c0f3853900460074009403b81762d141c782110fca0a642fb847d09b1004e225803f050202ec082880f19ce3d445a2858305b63d0466b865b060e132c19a8da300260e4412b83230cce1a0412282bf047e0984507892f03560a24016c01503b100065a28001005a007459d829901760a041be86f910d900b60008dbb1bce005c6b4803b1aae094c29982bb005a09ac6d18718805b2d04016803d1382244c02f805908ea2d0a01ec0bb003a00ec1408b4500022cec1088855168200b4011803f122626f44ce844d0b4e04dc00b829906fa0cf4031819b0b5e16ec6f38d5704a635a429982bb0e2e1a8c430853901fa142424e8f411b763afc2cb809d03be13742bd857302c6048c4078ce70aba3bfc6b48e830dee2a84031816f1cde335c33387c9007a03e41638773168624bc44282a300ce2334453808080770a045a280011676165c01682111682007405d86bf0532027426e823906fa08dc0cb819b061202ec011803f05022d142cb80170dba244c55089bd10ea243c19e899d0e2a1c4c2b8844d0b16016c3bf85550606135a008cb450b2e08444f9839f09060042016c281017600b400b8001168a2cec1088b410d7e0a6442a823906fa1be44e288230cfe0782016c01719ce1e5440780011b76379c6b48cd7099601bc13582811bce005c673800119ae2d1459d82110d7e08e404e82990176203c2cb8ed51b7600741be86f900ca00a4550819b06121bcc6d18469081208540168f411dfe3afc6f3801719ce1e5400087d10e2e35a414388610a7203f437b82090cce1be400e8875154202ec59d802307561c3473781dd01be18741c88435026602ba016cd57005900a659d85970422) (ReplayFast.packedGroup 6 0x1cec398861d168227b44d289d50336215c22d83f50f36240c174831f038a15d41f582df0942128c2c5881906aa05cc09584c901e2122c2ea401d800203244ea819b10ae004c006883904d1004600080c910ae00444f68b428033005c00080c900261bac14082750542007400c8b41167600342578b3f073a244c4d28b43153627b43e687890d7a1cec0c8892512aa257c2c5818502c1006600c81f6803b000406481450025006e76e82ae80132cec58980010026003438e8177134a244c10980c9002e17444b1896712ca0c440048229073608d2004c0090106012c5348a730f1220a45a8401994320cf200acda30569004e5a289ed16850036000803b073a00040648017001a1bc401d8aa108be004c00a82291332007c59d8763105a009421040158002003400b86f11542117c01d82810032151c59d882d002a006c52e833d02d629cc0fb801d16822d0c07d88b504c61e2415989f113de05344758655119e235c10f89b9091221a422a40258b36015200fc09d0b2e0a64377401d802e003459d882d0ec61bc401d8aa107aa0f4c12e859b090a2d0c1b3809f0072098a00dc00d002e1bc400080c915420a0401d80190a8e00542a98d691676031c35184b119ae15846dc800b105a1d8c0098ed508be203c741803d1cda18fc32b81f700362d0475f89a516863d4435e889f13b6098c3c482cf0552339c1bf8f410c3a12540f284771aae080c022851706a602246d181e3066a1f2405a862105e63b743408847141e094416a823f04da1ec416086250676131c396812109de05b200dc0c901ca0ca419585c8802b005c0068b3b105a00043788aa108be00ec1408b3f007e0bb418c8a5d091e0054016849c8033003400b86f1032e099419e86e30032003400080c915420cf4132819b032e004c22f803b08020274214859712b2076c196868f05da0ec45658ac111ca2cfc093836e80332cec416801503ee15d44f983d51686162c2cd8b4101f622d4296878913e2269408c85650f1a05e200ac017001a2cec41680010de22a8422f803b167e0bb442c82231686098c0ba4013801a000401d8015045221bc3048012802b26f400680170de20004550803b050200642a38b3b002a006c00b800d0de2000406489bd15420a0401d80190a8e2cec00a876308be10fc01f804905da0c6452e833d091e159c0c6821f000a1e2c0178b4280372cfc3678531168500664de8001001a005c3788aa108be00ec0cb819b04be099419e86e30032000422f803b080210a419682ed004a2cfa00ccb3b105a159c00a818d0eb6014c3658b3f0c3a033c176401381921bc4550828114ba123c009801901522d0a00ccb410ab222d45a14013967e10fc01f84290ae5003601d8001073a00ec00080c9002e004c375821b008e2cec14086f904e6007436e8aa1001a045408d82290faa1ac43a68421043a166c04f801b03061cd43ab81cb00660adc0138903074a0172006ce8300760004064801700261bac36e800f006a39b43e48b3f0aa6003475f86211bce35a40238b3b0ac236e400586f9017e0a34165882b11c62d040f883691e820a04139801d03ee2a8400f89a51daa02d476e82f308be00645a186bd056627bc209814f0476263c4dc8a5514d229cc14d8777013e17942cd83e907621c2c24a88c5004100665a189ef009a08ea006c0471676005c1b481f716861af401d85831d06000406480130dd61b7400780351cda1f246b486f9017e20ac59f855311c6379c2b08db900160a3416582a708763d046d1821b04320a04139837d1aae0074550800d00820acc67381ab0d3a1f9c1798695003226944f7823b009a104c0a7898f1372123c5348a7305361ddc04f85e50b36010c318803310e5006676a83fd08762cfc2a98ec10f8a0b3431088771dba04fc39580190609013621c8b3a808710ec064845f0d3a013404983e9008601dc15b404d880e0ec408f40419676176c4de87d70dfe100c4ae872111c100d600080c90076004c375821b0432216454a4013807600041ce833d009a379c0238db91676158400b8d69007600d46d182b510ca14e40288ebf01ce2d040278e6d1d0627dc00583b9167e154c32b81f71542031c3b887c903e218841b48f41003e3b5476e829705e6203c009804100a6339c5a18f51055e189419d839119ae102202ac22909a2062430e809f0f41014e30d89c88083004c00080471676013459f804f00a2117c5a0803b006a007c4d282130fae2d0c35e808f02da027c2cd84ef00aa0fba009c001002e011c59d80c9009a2cfc027805108be07dc2708b41134a00ec01a821b0432084c5508281033a1fc434a84fd102e09f414f894f01ae2d0c35e889f0e621e24154861d100e145c15b87ed00262cec3eb864502da13bc1c34013808206741148349002501060dc821f040a01041ee401f9682007c59d4051809e00d410981f7008e2cec01d801715420004064805113b62d0a028c00d07a62d0c2cd84850d7a117c39887890186027c2f2861d0e3e049443c81e5026604342ec404f80a200040238b3b1076117c01d803504320a8428380c90426013459f81f7154210ec0f580e500e6013c4ed8b42809f0c041e985831686166c2c981d3009e2cec1ed801f0785013e027809f07b208d410b83cb0fae051c209898d131e075c1a78474809f117c0948241009e))) (q (ReplayFast.packedGroup 6 0x248432a8015000e2d0400b80030de22d0c54d8001001e2cec1aa401582e625ec00a80190b361214296816d0b821c7c264865910d21ff422287a50ebd00665e180c90ada1b1438e825d04ca1fb418f81c502121284078802a80232d0c0038b41002e000400680030de20024005800f167627b400287890ec6116c54d8013019200444bd80150b16006401286ba80332d0459d89ed0d7a116c4d282dd0242107c10f83b105d221a415b85d103220ac41d68892802b1bc459d87310c3a1af422d89250436097415b890311160ba42f383d9083d00463788b3b15360d52007c9ed107d002e0038b41001226945a18005002e000c3788913001600045a189ed107d002e59d886f0a621e2432680a28013004c000800d095e2cfa003c013001a00045a1858310fa1c744f6833d058900160018013001a0a04000882d10662cec2a38197005200145a08913002600040068003106625ec4168b3b0502151c0cb82fd167e0d8c37888010c120844014800516862d0419e8881106a1754534882514e614f40f98475069e1f344d280b906da001a002c0c101dd000e009800d0002032400b84af073a2cfc00282130422086c38e8b3b10fa07145a0844316862a6c35e800300162bcc004800b0002004c002839d1686000c10882130d7613bc19e400980122634490891d126e22ac4a0861d104e240c27785e504fe11d409785b68013002c2c58003002600141088b3b0002003438e887d01922d0c4f686bd073a071422184af167e002400c85d102fa06f452840098016005c00080c90026003422d84af167e001438e887d073a07142218b43000600241088b3b0d7a2d0410d82130e621e2430e8827056e240c174831f09de0b7c3b5816d0ba2027c10f897907d5002e00b80010192004c006845b095e2cfc002871d10fa0e740e284431686000c004821116762d044f686bd1536086c10c8213002a248448e89410c3a209c0088013000a084459d801700020324006845b095e2cfc38e887d073a07142218b430006002435e821304362d0400a8921153624744a0861d104e240c15b831f05be008c16182e90476276c7a0873b0f123b547a889ed1cda379c6b485611b72002c1dc8da3056a1ee429c840b1d7e0a040dc821f092a355c0078353108a1dd4179801b001a004c00280010e3a21f45a0892104222cec00b8b43123a08ec44f401b99ce05cc407841f0fce1cb426489790e56173c66b8391010a0a4c16c88670c4a3b7410682af02ce06742674015802600145a18001019200341ce871d038a110c43e8b41002a1bd400c84990c8211d200cc001001a004c002821b003225ec48140198002003400980050436086416f831f12f607e200ac013000a084459d801716861af40018001019200341ce871d038a110c43e82130242116c2578b3f001227b454d821b04321cc43c4861d104e0adc48182e9063e0b7c2e88011043e0b740d281cf07e6166c2ec401185f61aec04f859b09cd00261088b3b0d7a2d041098913162627bc20180190e7a2f5c5324003802600141088b3b001a000438e821b073a116c06482a1107613642d4847d05860054000800d0026001438e887d1d7e12bc7368de7002e35a41088b3b0ac236e400583b91b460ad43dc85390816086c06482a109b211f41ce82c316822cfc41d8b43050209cc37c831f05be002476a8ce70f2a1dc442282090fe2276c7a0845b0b5221dc4f684e1105220f435e8a9b038a110c18080110b162bcc57685e70b26006c16f8b3f00061e740a48259041a123c39c89e1006d006e24a877505e61c6c6ab87e70e560072008c001001a004c002871d10fa3afc2578e6d1bce005c6b48211167615846dc800b0772368c15a87b90a72102c10d80c90542136423e839d05862d0459f883b16860a0413986f9063e0b7c0048ed519ce1e543b8884504121fc44ed8f4108b616a443b89ed09c2203c1748829107a3d440e2844304260c0400f85930022264449085d50e3611d45348a731aae0d3c2a787e70eea1cac179801c8023276c7a082df168227b435e8a9b1d7e15847368d6902f600440dc8cd71dd2355c26382930eea0b6431282f30035007e59d80170d7a2a6c5a08b3f0502000406483f307d22064008809f131a264449089530baa11d45348a73069e2d4410f8975120e173c11589e1010a040a00ec39105b23b7401084bb06f203b200ccb4104222cec1098913162627bc391873d069500561148331054a0832008cb41167e0b7442e85d1029229a453984910e7100160088b3b0002032414082750542005c375800d16862a6c15887310d7a1cec00288db03090016009800100222cec00e8b41002e0034257839d01921bac140827505422d0c4f682790b26163415886bd0ed6027c54d873b0e6218743c4830108b6007c03e85b1000a0004064828104ea0a8400b86eb00222cec0068013095e17ec00c801d16861e245a084951daa3afc7368de71ad215846dc800b0772007c00a87b90a72102c1a982b10d7a1dac04f8da300fa27b413c85930e6218744ed8f411ea20c0422d880f05ea339c095879501a21c6466b89d9081221141c88030800b06e410f84c906aa00140958331109603a40b385050381007e00080111676005c0068013095e2cfc1ce80c90dd617ec14082750542006400e8b4305621af43b5809f1536) (q (ReplayFast.packedGroup 1 0x4c1ce80071682001400b80030de2004c0068281000203245a18a9b0012269400584af08b6003c59d87630e621e2435e89ed059e187439d80111322) (ReplayFast.packedGroup 0 0xb39166e000400185c7168a2d0c4f640038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080808008400000080001000000000000060008000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080808008400000080001000000000000060008000000810200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080808008400000080001000000000000060008000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 87, 101, 102, 156, 175, 202, 207, 219, 227, 235, 250] 0x400080808008400000080001000000000000060008000000810200080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
