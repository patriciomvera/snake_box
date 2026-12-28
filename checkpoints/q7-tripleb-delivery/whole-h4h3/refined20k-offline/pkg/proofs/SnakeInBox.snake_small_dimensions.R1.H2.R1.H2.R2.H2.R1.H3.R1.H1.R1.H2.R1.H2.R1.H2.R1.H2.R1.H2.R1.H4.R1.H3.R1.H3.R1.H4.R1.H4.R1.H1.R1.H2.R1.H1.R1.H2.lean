import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21642a849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xd219c32849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda19426845)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xce19431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a444809) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb6565234)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10317b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd219c32863)) (.fork (leaf 0x1d22c454889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234467851)) (.fork (leaf 0xea19431825) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c434831) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21d432855) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1b61742d84b) (leaf 0x12581a))) (.fork (.fork (leaf 0x102139) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1161a7) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2444688b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10416f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba56d236)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0xc217c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ba354668c5)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235469895)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xca58d240)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023fc4087f)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469853)) (.fork (leaf 0xea1a432825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xea1cc29833) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14624c41803) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c2b847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619431843) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f4768bd)) (.fork (leaf 0x15623c45883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb8569236)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x10d1c7)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec578ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x19222424809)) (.fork (leaf 0x13225c4a889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc8589310)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d61b43584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1b434865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc157b2f4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x20220438841) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738e3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631c61883)) (.fork (leaf 0xf617c2d84b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c678af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66891)) (.fork (leaf 0xe619c31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x131832))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121812)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3545a895)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469853)) (.fork (leaf 0xea1b432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1161f7)) (.fork (leaf 0x15224444809) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3384f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd45a1246)) (leaf 0x3783f0600bd1742b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21642a819) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1c619c32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x110a1f)) (.fork (leaf 0x13623445883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11b806)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ba1742a81d) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10817b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61ac2582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622bc568ab)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc758730c)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4688b1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61b43584b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234467851)) (.fork (leaf 0x1ca19431845) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc05792f0)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3446688d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c861) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2984b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0xf21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2444788b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x1378be))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ea3946a8c5)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x420740c815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219422825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842c851) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x18628c41803) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae34c63857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x123816)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61742d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac738af)) (.fork (leaf 0x106a0b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639c718a3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb956b236)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10e1dd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c69853)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x120890)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2a84d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x79072)) (.fork (leaf 0x16224446889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61d439833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346284d)) (.fork (leaf 0x1021842f85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14622c41803) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce19c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1c629451883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd159b244)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722a452889) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7)) (.fork (leaf 0x15e27c4788b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c437831) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11d80a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043f879) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1a433847) (leaf 0x105603262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcd593242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac3182b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1be36c4f89b)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635469893)) (.fork (leaf 0xea19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15226444809) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd55a3246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b21642a849) (leaf 0x124818))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x10f1a5) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xce19431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x11e23445883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x104a07) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de39c578a7)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1ca19422825) (leaf 0x130830))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023c4768b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234467891)) (.fork (leaf 0xca18c22825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5a034)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1021c428831) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x2022043e879) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3ac728e3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21c434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x10716f) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232462889)) (.fork (leaf 0xc217c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43582d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da394668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1bc34867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf61cc3585b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17e2bc4f88f)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x12e25449883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x18624c41803) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10314b) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61742d853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619431823) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15626c45883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb8d6a236)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1151c7)) (.fork (leaf 0x10615d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43d83d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac578ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c69893)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120810)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x13583a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61d439853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e80c)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0xfa1b42682d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb0d5a2b2)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee19c1b827)) (.fork (leaf 0x14e29451883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1c61cc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x85)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c71867)) (.fork (leaf 0x1021c437851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da344668c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f87d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c23827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121892)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11620c05803)) (.fork (leaf 0x16a25449815) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f80e)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19224444809) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac728e3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb4d62234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1ed)) (.fork (leaf 0xee1cc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd4da2246)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf617c2e85b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe61ac32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f4768dd)) (.fork (leaf 0x13623c45883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb7d68236)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1742681d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021f43d875) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da3ac568ab)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15222414809)) (.fork (leaf 0x115197) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc7d8830e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2022043c841) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de3ac738e3)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c23827) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e42c839) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678cd)) (.fork (leaf 0xe619c31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e470881)) (.fork (leaf 0x15e2444788b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da39452865)) (.fork (leaf 0x1021c43786d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b234464889)) (.fork (leaf 0xbe16c2b84f) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x104151) (leaf 0x1be35c678c7)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0xde1a433827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c69873)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de33c5788f)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1a432825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842c821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101f7)) (.fork (leaf 0x13224444809) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11a804)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xf61742d84b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10d1a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619431823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2444688b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10116f) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb9d6c236)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0xc217c2d81f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0xe21b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1722644a889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc9d8c240)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xfa1742d855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f44087d)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae35469893)) (.fork (leaf 0xea1a432845) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x16228448889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f851) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0xe21bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc33837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf616c2984b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61bc3686b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234467891)) (.fork (leaf 0xe61ac31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x105145) (leaf 0x87)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c434851) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2781f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043f861) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e31c61847)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x102a03) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d4568a5)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61ec39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc658523e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x19226444809) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171a324c95112b22ae21bdc9050c910de61bc837b08950f461e888e10c932424237464785b2112a31dcaa50bf6025c0f8462d8e16263437946298ef62d0c3ba462781ee03e423646218bfa171a30dc5c70c2f0dd41b9844a8c2b2a940fd8aeb03ed0f4655588dd07a22382309c36706c6112a308caa1087e183e04180c88c1b2a8421f8089019114e6454853887530cdc19e846c870f11cc1d4838700f917de78e8f2c8a5b14b46bd45f38a5a35e22f3c52d1aed175e2968d748b8714b46b944bd897a323a2e0c4bd191916fe25e8c8a8b7712f464445b3897a321a26ec4dd190116c626e8c7e8b5b137463e45a389ba31ea2d0c4dd18f113a62748c628b3f13a4630459d89d2317a2cdc4e918b916662748c5a8a4b149460645978a4a302a2bfc525181115f62928c0689cb13945f745138a262f7a2b5c51317b9146628c8bd089b714645e744c39782130c26d8bb28abb130c5d74553953e211a2a4ca9b105d151654f870c80ab2a7402a4541813a14fe23280ea8a7b230429cc957125914ce36f87ea8a630dc4225452f88e61ae445b86b48a5b35bc0008d70805703ac01580ee8a3f11cc45a88cd1556020c03e44eb931e2644230406195520bfc030830689d3315c23a8c5889bb31d463b813d827a2a9226ccc6515ca319a25fcc9102ce324a25ecc8308f23212005cc11001614842928c41097a2ffc6068c1d0016310c6118c2c897b30cc5fa8add17ed002e296852f0a4a303c2908c010a3e2fcc2898be509d612fc26c84dd09d212f40058f2b1e522dd2005c00b170512f625e8b9089d313a45cd44dd89ba2ea226cc4d9177112fe25f8bc889d713ac5eb452f98223082296cc231861130e2618b9d08e22e7a261c4c317411496601847718091486272851f17e11396290852509ca136c2618bc3178a2ef45d88bb3175a2e8415d8b9e8a4b14645e945218a262f8228fc51f0a3213ac5ea451f8a262f8a28ccbcb00062f32289cbd908e62f6a275c4bf09ca2f1a25fc4d9097e2eda26cc4dd09b22e9a26ec4e909ba2e62274c4e909d63ca47938b7289d7002c5c044e9897a2e3a272c4bf09b62ed225fc4d9097e2e9226cc4dd09b22e5a26ec4dd09ca3c9c7928b7089cb002c5bf44dd897a2e3226dc4bf09862e8a25fc4d9097e2e5226cc4d909b63c947918b6e89b7002c5be44d9897a2e2a261c4bf1726130c26c8f211e3e2daa26cc00b16f1130e25e8b86897f12fc2618f231e422db2261c00b16f512fe5c484bd953a2e12005ca9916ed00260048b31001512960048b2f0015127e0048b2d001512760048b2b001511ee0048b1f0015001e0048afd001500160028ac9000d11e60028ac7000d11de0028ac5000d000e0028ac3000d00060008ac1000511d60008abf000511ce0008abd000511c60008abb000511be54f8a9b156911b654e8a991565118654d8a9f1561112e54c8a9d155d1126546800a882b2a1c005440794f6002a200ca2100150ffe50f800a87ab25bc00543d190aa001a1e7c853000d0f364288006877b213c00343bb9036000a1d3c81900050e9640b8002873f2054001439b901e002a1ccc80d00150e5e390800687231c7c003437d8e3a001a1b4c719000d0d3e38b800686971c5400343458e26001a1a0c6f100050ca6377800286331bb400143158dd6000a189c6d3000d0c3e368800685f71b3c00342f98d9a001a17bc6c9000d0b2e359800285931ac400342c78d5a001a162c6ab000d0b0e345800285831a2400142bf8d0e000a15ec68500050aee34180028573001c3408004853f001c33f8004853b001c33e80048503001c33d800484ff001c33c800484fb001c33b800484f7000c33a800084f3000c339800084ef000c338800084eb000c337800084e3000c336800084df000c335800084db0024332800a84d70024331800a84d30024330800a84cf002432f800a84c7002432e800a84c3002432d800a84bf195c004424b8ca6002210bc6510011084e32680088423192c004420f8c9200220fec6470011079630a80088347184c004419f8c2200220cdc60f001106662d18008830b167400441838b3600220c0c599001105462cb8008829f11d4004414d88de00220a5c2cb000905261648004828f0b1c0024145858a00120a1c2c3000905061608004827f0afc002411d857a001208dc2bb0009046615c8004822f0a04000411584fe0002089c27d0001043613d8000820f09e4000410584ee0002081c26f00110406135800881c3054400240df829e0012062c14d000903060a580048177052400240b9828e0012059c145000902c60a18004815f050400240ad827e0012055c11d000102a608c8000814f045400040a581660012051c0b1000902860578004811702b400240858156001203dc0a9000901e6053800480ef0294002407581460012039c0a1000901be03d800080db01e4000406b80ee0002034c0750001019e037800480cb01b4002406380d60012030c0690009017e033800480bb0194002405780c60012027c061000900ae02f8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a8a35aca411559196651e8aac8b3b28ec556457f88e61ad2285c0090cb1141e283850b156d14662ce8519189e311c62280ff154114662bf8c23184e304428c494784a608d23b0ce330ec238d2491c2e305d2112a490c6050276148248ec25d009603aa48bccc30f0a3312489c48b08952446004862f0cb11a0e03380570d051a3623886a10d19243e032846c921b28344e7485190a22efa2efc5df1de124162ef8eee8aff15fc61e4847908e2faa41cc83917f12406554803b00ce0c0247dc2db1426273a47bcaa5013a09740f848f58b0a15cc55b48e59bc20cfc6f148dd9c66242c71a48db805611b20a0caa905fe050418048d98f26072423788d7800a11b246acd5504b6354a469cd251a023422468cde11136378a2d3c6170b4e0f5a181c3031551233e0648aa0919b04ec27b48b1955222ae1838acd0605229614a8aaa91432a940fc81f109ee01dc3d7489f8c6e08d2442c1391549220e5258a4915711aee35c86bb15562a8421880c890ff284c4e7487d920e240c55c464b8c962ab243dc2910a02132a43ccaa101a22b34066485d954a0274399c60503e1160e2c1815b0a991cb6396873308c1215e11d822c90ab08ec116885383be077422544038806242c55547e78e861d1423045218b121f9a274c4710d19139639f873708c1045e5518a4f0df61eca055c0ab022e112a26ec8b71166118226cc0ed15b603ca1f4c3e907ca2ada25ec93116ba24b2005c4d910a612f426e851318e613a40058c1109ca30646118c2a8017308c2908c2d187e002c62a4853897e327226cccaf195a214c26c8c9e90a7144c63785b10b82167e25f8c9a8a27167c429857f187e144c2908c2e90a7314c2bf8c3b186631446238ae1188915fe2898c23185514662618c148a27130c2728c1a898715fc42988550a26146442884c290ab211c5f6485390722fea428cbbb0d4a2ef2427cd61000e358a426cd9d000a367a425ce6508d2398a362cec30ad23b122efc6c51dda177c77546c58d8a2ab22cbcf0d094a3c3a292cf1500123c5a290c4e5183e149441c852117fd13962cb884b108e1392425c83917f9211e5f38aa317d2022455048459b220adc6c741f183e22a9241fcaa3149e1bfc3d9483997ea027c5fb48359bb637bc6f88de11bc637545888dcc905f11bc23b846c90570ab417182828e131c243bb482780020b5c1458282903f1ee4551481b913e11ba388c71112d6212a40cc9e513a90d461a8881791362aa240aca13110e20f43358460868b2a8c1a783450f69204e3ba834b059211ba3dfc7c30f7e1a22408c8db15551ec63d88aa28f8f072c55b434b8ee20d2c3ba47c38f861f1c328480f86a60d24236480d840a07fc55b4809812a11b2298c36d0a6107ee0fd8aa4900f27445a589d88b9b173455647f5955a29bc4c28a388fd30f5c08e83dc8fcf0ad427747e582ca157c0c647e392fa25fc23047d595520c1c03084cf098e05243ea47e18c4e00e406547d5818211b23e8c11b08d9156e2a8855b156d1f3609c81f08f7b156424484c68f5f1404281846c8f5b0ea418047ab91ba2aaa3d4c5dd090e174a3d0c37b07b21e6648a891b08dd121624289ce8f1b1e3455c45698ad227bc5544797824e1a123cac503024e132a3c8c503024e13323c7c25702ae199a3c4c2ab0a021e1e27c8ae909e51e0e5528133040e07ca368c35d0da11dee4a9895d15711dce15583f707b11da646586e11259083668a820d1a2d19f6465867c805f00bc55046c59dd63bb43628a5315551d9e77986071de91d963bc8b330eed1d86487890d08dd1d5e4c789d08d57282c35547539312261c230471d92c21c723a7ccc919bd1d1e4af89368e7b239455547219086286444346d588fe1b5238fc25701e51c764058a9285f33b5424e8ed685ef0bdc17c86e88e372bdc116471984a603ca1f6ce3307da38d238bc25d01e51c56237871390522392387cad901d91c367028e1a8e0b1ca450989d28e0739bc23d8e708e03284c4ed46ef9dee1bba37ec25701d91bde58a85ce8b93121c2e446f1907211ba359c6b31e011bbe3598efe8d9f1b3c55546ed8e461c2c33946eb94d6299455c46d58bba1742369ca6b10122a4a368c5dd0b951b3e1d98b0307691b3650989d28d971c943fe877f0ef11b263bf878315711b1e24e86c68a0b3a9c2828ea88d8f153c27e856d0b491b1677585e51dd91afe4478b3711191ace77d849f1df91aae4f686aa8d6327b439889d28d5f217c44446ad8f521e9c23046a7918e1a9a355c98513b11aa639489da8d4f2314230468b92be24c2344c895112e2ae2343ca6714da2ae2342c4cb16061332101cd150406345a341c13b0af606ba1e8c3d115551a0627a8b0909ed19fe4608957126919f646484608cf718e433cc9ed0e52284c4e94619893e186233bc25704650b562e58aac859f0b54167844a8113022435f8aaa8ceb131c26780c10a0211b2323c2df0c8d19ce23a87a30df21bca338c13b09dd19be55687a30cdb294451d466b8e161dc2334c1270cc9199e1198afb045d19961f583e708d9198e3318ab7038a06cc3b94663836e072c3b94661949627dc545465f955a292453286548cbb2a8c44a88970f661eec5258a4915721efc32dc7bd0ca1195e4448b591119195651f8aac8ca7262c4c684608ca32264449846e8c9b11fc2e9464b8bf6) (ReplayFast.packedGroup 6 0x157c01e830085330a644168aa894d338fc72083ed1c4e38247094a25955624f43d5466189fe17b427c44a5928612943fb8660942f2a840688ad712fd16ee302813909dd166e4228a251a4221442968d350b3621345158d0d0b76370c46c8a331a46213c6f689030e1a34e47008e150b4616fc6e28dd91bde380c70b8a3d1c5a291471f8a4b1c9e29542f98a1b1d061acc747859f1d3e149475786ef10962412503c087019925ae7448e9c8bcf39fc72d85e6929f38dc724494d9c1e38a2483ce0f1c45240e6f38dfc8afb15f46e848d99b7a3742427cdbd1bad16ee42785ba909b213c42648519a3634c2423cd1b1a6d1f463e88d04908b33c4682483999e2342a2d9c5b319bd12fe25f8cba9063328c65d482f897e32d240ecca31969170e2d68a171bd116b62be8a071ba515f640e857d0b5a170c6c2481d908a36fa2bec81d0afa241c6a4481d8ff6240c69947fb8fc2214468e47e18fa2211c68347d18fa220e467947d18b661f4467046c5800220f4447885b103916ce2d085b31995168625f85a1196d12fe2cc84bf1949190e00e801b0fc22a82016c00f001a11c402682cf005901f6239808303a601f231fc353113a229c1a4882e8bef1e2c0e088d88bbf25ac418459592d6253a2c9ca830ff50996541894c80b7099402d45918b2a164a02cc59500b11576321859086af190c1ab41cf8c7e073a261c4c3186e15743628c4c8b33130c2cc85f718710be617c85de9437286c2ef4a619d4a3ad252dcea31d69295e7528eb294ab3a8c7594a539d0a3a52525ce851d2529167298710948338c47224a3f9c5e391251ece311c8528ee7178e429473381470e4a359c0e386a519cddd1be528c66ef8df2945f377c6fa4a2b8bae3722296cd3d0a59289e69f852c944b34446934a239a2634a2510cce919f917066758cfe8017002c66b45b180163352261c5b10986305a2d8cc131851149678285248b3f3c1478445138a2632fa2b5c5131979002e289800b198114662b58ca68a2728842cf85c10b6214642898c70944315ac6554a1f8ad632a2292cf070a491ace77c86b28bbf3b9c2ef49059dc6241217ccec105f1286e75f82f88f1b3af43c6484b9d761e32388ce610e2117ce72f85f28e073974381884b1cd11c0e3818e74942f373c503c8451b75175e6c685d68b7f362c2df45bb9b1216ea4d7cd870b7521366c185ac908b170c4d7884d1b0221146c9484d909a36824d7cdab1b5914b66a8852c8b47353c2d1459b9a9a166a46acd4b0b35213e6a3857c8b87241c2e1884f1a8a23546ab484f909e3592483cd2f12073464428cd03108f33bc41cccdd0fa3331c2d9ccb30b4312fc65045999896157225fc6c5097e16cc2d08c691892166225fc4bf19291b1661a85f79826309226dcbad09b5165e5d584da8a4b17dc29285971e2514962928f1a8bef17dc36285971e211b162928f1885f30be476986c51d950be617c8edc8f1b1e3476886c51d911e3617c8eda8e231c444258e6c8e231c0c73c45f38be6212c73545f38e0639da2f3c5e71096399a2f3c7031ce5175e2eb85e7108a366a2f3c84d1b51175e6d58db48b7f16fc2eb88451b31175e4268da68b7f36ac6d945bb8b7616fc4228d968b7f21346d245bb9b5636c22d6c5ad0b7621146ca45bb909a368a2d6cdab1b5d14b629685ad11aa357a2d6c84f1ad9168e2f985a311aa35722d1c84f1ad5166e2f3859b11aa356a2cdc84f1ad115f62eb857d11aa35622bec84f1acd15ae2b585bf0a3231b42d6456b897e32622aec55d0b76168c2cd8c6a8abb12fc64b44db8afa20e4423856b09b615744284307807e2a8217ec9830df61e8c13942839cb2395c1418e5708823962141c9411555032e0008aa9060e01843e8828281932aa4550803d0196032417e8ad5101d186e48389030f1a0dea2a2c13d135e0adc2a287110aa505b655685fd0c35047e23a816d026a047a4fdc001107a20724fbc16510ad1c263be870893e327b44e948a5949e295452888a5099d20ae000882a93df11d42418125023d1b46239809700f91746556835d0bba1b4457d85d093c71b4455649dd88e6026c03e47978a061e5a4eac47301060d7c03e49c788ea05ac09b811e80130024549471d80121c72369c0090da5270616d853c86ef2ab41bb8620937f2ab45278981147518b623a862c937b0f7458483de9377018c02780f29373022c03983da936f01d405183da931b0f8456d83da8f7724bc59e89348f732a8c3dd8b390f71054e23c8503026206c409381528b972ab42e88afb0b951c3e38780f08ddb263437640b588ee02d22e7c5cf1559171e2e38aac936b174455647b78f6e2a8a3dac7b515450ebe1d78aaa9367000440e449f893e2a02327c4a50c9d03360668aa091c7238c55548df91be2aaa4d8c001050523864708aaa92e311ec4b849a188ea047a1d6c3ad15550ec61d88aaa87670ecc55543b7876e2aaa1dac3b515552666239807c818f031c55040d181a22a824cbc0c9154125fe0658aa0819f033c55042ff85fe2aa24bec471005925e617e8aa8859b001416646f388f2054a2d2c49d0b4901c6001807084e711d437941f583ea2a920fbc1f7154907ce0f98aa4800f001c13941f983f22a924b7c30715510c161828aa886030c04554487790ee2aa24b6c4a51515256651f8aac92a328e455647b38f66))) (q (ReplayFast.packedGroup 6 0x112c29882b107ad017e0c5805f032130960b5816f08953086295856913a5307e0ba8177089530763a0887e9837234c6768cf48f8b1f243e2846e81db119407780ed013201342254c19847605940c54c1790061cec3f540cf819e2b2c0664b6d907a2db25a8c8df16a2238260ac8bb117a1182609c3f9028611b2607caab06b219943674c0d9bc218fc6f14c0b955200cc5594c098d46286444343f987e20fe455b4c0795520cf401c8304980b02245514c0385ae0b742254c0182be215a5c7caab1c160fb45c74bff84a608c25fec97b0d692fee11d816504652fe619c833b156d2fde4ab89368d2b24f4497468f8d2a1a3c2744b9b8f3e2a940eb8251046529865aa8ea11736298417c884b17eb1acc48286ef17d92cbe4f68b2e97e727944ec4a9b8fe22a8a2d8c5af1535002e5f785b1001606e4658400b8ad6002a5f8ce7b093639f25f7cc650252319a5aaca131d992d3626d8aa096972d2c5aa8aaa85072a841418b4d15512fb6785852496b3095c5ac4beb89de13cc12f8b2a97d3058c5df4be782ca2f962bc854c97c710c453e4be18dba1a743494bdf954208ec018899697bb245c64f4bdb8f161de25ecc1631771204655586bd123620421c6c38d0706265a021c043005e25f25ebcaad0bf21b522c5c58b0af6274a5eac43908862ada548c1b115212f4e22084310f752f4615b82b51633226458c4bcf97062b0423649b991160d2c32849b7937226dc0684bcd88c213945e5c6dd0d3a13a25e4c58b0af627625e3c2ab07ce26325e2cc4701fe31125e1c431084d2f0636c86dd08c12efe0268bb8856726c45d782b3177b284c4434bbb87420eac0664bb9806225f25dbc57b0a992ed64f686a883db13d40f684f897670a345d74bb194261a8c443437d8f660df43db4baf855e26c25d6c03512f92eae04d807c97531ebc340408f811e01fa2e9c5d50ba52e9e11d8165045d2e962fd85d29747025c03e408d811a01fa5d0c0830da12e7e52887b6941f29b45074b9d8efa11ba3bfc77f0ee92e6e2828eae93fb0b7416b8b5c8b2b16544fe4b999d363ab25cbc1310a061a025cacb2b1727178430c4b918bc6193a5c7ce131c4e38ea59fcaa30f6a2cfc3db44c39846130a5c6c7af16752e2e25b84f68b2f00fc4cb44db8b2e00fc26d4b899b8237525c3c15716fd2e16066805d132d2e0e555808707d61b3a0dcccc3037233125c0ce3307fa38d25bfc46d14fe2df601b8192963b226458d49718c0a0ad41eb8b1d07c5186e30d89711571182630485fb0cb12dee2798b0709ed2de604e80ea96ef330c3c98cc496eb181c2fc865896e7263c5b647999c661e6471a4b7190b61eaa507ca0f00110c3e39e830f0f552dbe15884ee96db20844d945ed8492096459544ff8bda13fc2794b6b83e613dc27f87af09fa080455b4b6585ce0b842254b5d83a2074c2254b5b812202d25abc88916ae222a34cc69911112d6611d8157045d1c164f6870496ab35f414d8d7e96a70a342254b4d9cae252472c4b4b9afa0a646bf4b2b89fe2caa5a4cd150f8a345a5a2c23f04722ada5a1c62712fd2d060448996967b09cc2304b3b85621e1a59bc575156d2cce7158e3e80ff01fc4cc4813850209f416288129663014454a418183022ada41bc65108de20dc4474b2f8e5a2742596c8431416223a201c40308d92cae27e8ab68f1f08ec3c74b2985ce0b844294b2793da1ca450689d28e471c8c3938460963f33d46844b1b962a2d5c58cc69b1426222a58ac69b14262222587c6b90afd2c2611d86ba91cf1af44734aef89fa15d427b471584562bbc11846918d2213a21e8caab07a20dec35e87148b0715642c14aff8d8615fa2b7c56f0a992bf63a0885695f71ae43da4ae78472091c1184a63954a181409d88f69147094c07545e594c6179455542fb8f660bec40f488d8cae223240dc7f115761faa3e0c7c10f8a1f2445147c18f821f243e587c510362ae2451c8a308dd2b96552809503e6028404280ce95c32aa42af803d05fd2b760fa8ae703ed2b6e2308abf09d12b562fc860712a12b3e4c784eb0fce13a2566c1d514e92b2615b88fd07ad0ffe1ff840113a52b1e50089df13b12b163f887250fd52b0e2ee8a9a83270634571819295832aac14983e7076d2afe39c873508c12af622d842695771cbc39584608d271a4c274499389061204225449b9326126c5564ab58e76284c4e7488d82761814490888d11120adc2c584ee95670c0458083049047208c4d94ab18fe21cc43f5431395561af43db831311c12abe2f285dd0cb12a9e2fe860b12a1047e0e8811e953f293c2ce4a9d954a07e456f81fa953717942ce4a998e62279c4ed49138912244a2efcaab150a29fc04386ce8a9300dc3d7429795562aa414b89f90a92177c4fe4a97851226c254ac03102b225f2549c2b113611b5636a8aac9523049c0c84a8f83aa2a92546caad0bfa171c545c1db03b2112a544caa9006a29ea543c28d13612a160d881b50cc92a0e09a89a08933126424b844a95030624576818a94ff06c40da846c94fb116c2134a7b95520a542b382fe94f31cc44f689d094ef17742e94a7584a208ec0ab823494e72ab4526897b0b3905ce019817312f929c636b857e929311144a48aaa93030bac176844a928b26044c18460888325144a08441155525164a28aa8905b250449e8aa91542) (q (ReplayFast.packedGroup 6 0x1eca6aac5f31921354e64f8831199a333c0dc8cb11039354611d871b8e3608ba6a7caab128223826a6c82109ba26ca6a5c00116ba2a926a4ca130d51351e1b088b515553516460895b125934fe6f588e518b534f650686a89447288c6808d0c9a6f340c2ee85ca99a70d841ac892c96d724f445a8936969707545ff49af8dae1b6c27548db96d62a92388c53108b61fa446d429b8e220a6a46ac8d5135d15ae2b58cd094a7144c669429b8536294a2ebc29b1d2116fe2df8b4b0bae372a699c5bf1b8d344e2df8dc4848b09145504ca19912095c1174c93802a344a412c279104931f613a826f196920be4c7882e96b700845ad4c579246112c4898ca086270c4c5514bb391521ae462b4a1185c20d8c5d94009942200225f0c5e518f904b62f28c928243048409647278e4e2f825fecbfd1559036e01280db142d2bf639d8afc9593181c5644acd8c6e2b32538c79d0d7229c20b9c2df02e534c624082b1150d34be2fd88cc99e7012c67948ab91562aa2620c2d909263102695c8c318ad34a644e880f114e2912244c48906b60a344154b5196a22aaa507c1d306e227724b1c963141d209e240836d0562209a395c79b0df21cac1394ab38f3a1b0435b8a708fb72acc554416783ae059c3ed822a9063287c4184a07940e2a82693c09101dd34166828aa49a4b29bc35a4d1d94a2196268dc79f0b3917ce72785f28cdf2ab44c8866e9a331a8c3b8405180a225f2689c499175d34464c98bb30895342e37d82729a0f1e043bb4d0584a618524b6ca5f12d92e960ea8ba49a071234247844a8e3f012c38f4cfd88be109a568c25308be03ba525c0ef15a203c2141c283149533ce0ac8bb899e316845aa874f037232c2569c0ef15a603ca615ce3b0e0730ac72587028dfb014c37e4add95ba2a925cec781173933be4af892c99ab335c497893d19a933ae1968dcc86a337841a88de2904b1f8c41289b299c3378c6f0834d19bf23445544b119bc22c446f1494f9d1629822f3c94f0bcd0f261e48e1e99af22e466b4cdd897a335e1ae8aaa99ab0d745554ccb92be33263518888998f1b8c370875299831d0c4c489ce997f15a44ec45e58bca2a8a65ec50302662dea65dc25301dd32de0af81630895033e0678aa0996b2834659c4e5139d0446595810b02221eba657c14708d932b66848d1e8b332a846118598841b13ac4d9400990160022101c20d04062ada5adc62716b504fe277813f09ed32ae45f88c308c132a60bb800d05be00cc64e4ca780660bfa283c0fb01fa141c3134ca58dbe328a3d4c35d0bfa1ea2651c8c112b624b2650c2ad06b62a1a34ac8b50d292a4e2498a9285130a241844c9d92fa112a64dc46912be00aa3e6caa50c0a1f3264ccd150f8a345a64bc23b03191eb655485570f59070e0e181c7156d325604c89989927294463e4901828224042364c9185363a3a647c09d160927ce3f989f312d932166028c84991b15ec2774c8b8af613da644c6e30dc21182643caab052632021d9c441127a0eca642c09f0afd320e15b898c960b0f7458283da99032aac1db8ad7076131fe149846c98fb2aac14a8aab087e0eda63dc441125d31e604e83dc9233246424f4c77808e1c3a638cc7108d930166028aa098eb157c63a4a438f3e29445214c75807a062a3d6caa905a61eb2639c09d154931c6001846e98df0304279434f869e1dda455c143028e22aa636caa9052a1f52420c841136507d655281f915b207d2635caa9087e2b82634ca0d1769319e4f689da98cb096c552809d03e105860b08aa298c703e455041618f3e20fa096c12d02c22682268c1270a061342630c6e30cf9317e62a802b18bb1fa42364c5b9b9a37ac6f688d11b72236262cc0ef0e1e024402387ae98af1b6457f41d783ae2a9262ac0f7012603ba3bfc99700f625fa2b7c8010efd153e2a7856e8c432ab40ea862098a70d6422b8bc28383330c66281c1039211b2628c465189f02741eb4c4d95520a542ab82fe9897062c05c818c9893037406a89bc988f2aa4147896e988b03ec07e8ab6988704b44d04c4186b60ac454b4c3f829611b261ec803158930ee04d89d48b932ab42ee85c8987318d42ce4bed9d2e295450d86b31d3e3abc42589050dde2fb261bc035186b058c0c544458862111449a4599978a1662397c6db0e5e1a7c3494b0d8c6e29ca182caa912f22c341824bf195560eb458983ae97df257c36f892c969b110423484091269291623c846e905f0a644d945b39dea182c77944db97de32c455084db184620bc3a78bdd0b650a0e1418a448bcf2fc414185e68e070a0c3814a1f97de287a426cb4b109926be5a589ae8ff72fbc5a687fb1a6d16fe5a585be94572d2c515456b97de15aa28ccbef0a3112fe5a68bef097d144e5f785129863002c6758cfc8b5b2fbc5a58b4d0b5915f65a68bef169615f23e8cbef169a1f423f0cbef169a1f822e1cb4d17de2d2c2e18dfc985f2d345f7882e985b2d345f787fb1a612d565f78b4d0b6516865f78b4d0b4116665f78b4d0b31130e5f78b4d0985166e5f88b4b16aa0a0c2cd4a21801628822e0c00b0b81286e5aa8a1a85f32d5417c478d96aa1e32425cb551095294e5f88a5294972fc452545f3850617ca388c2831caa1c42615cbf11d010a6e5f88e8285330a6414d8aaa8a5714ac2b489d298531b64465892c984f) (ReplayFast.packedGroup 6 0x19b4555842d14f528965528253013a038c0b349299252108c55182b7079e35045524929954624a45558dd315fa2a82494c3cf056e0d646a08aa4923f0494263406f931e2ad44038a13168e307403789ce92031a94026888a91ab0ebc04583b6909b04e44f7482f94a623522e1ca531099168e52985a28b5b294c513452d94a614b22cdca530b5915f6529857c845f294c2e140e994a6166a073c45b06b202744de802b0cc9035e2ee847f099d01be4f285691686255c494891f154208ec464898f000209d413d806f154208ec464898f00020adc06b8411082610c40748afd045e2aac0738bd91ba501be6a6882f155631ec5128d8b05562e0c3d58037006224046e2806f19292d0e550823b1192263c0008b430822104c2188afd045e2aac6e98b73006225f415b883b01ce03a25a1c9e50ad223244c7800104ea09e45a18869127a083455582b7107628925a1caa1047627942b488c9131e000413a827b142636c441d8d4d105e26cc6e48aab10b61a9435f8b850476020c480818b024a2d0a5c2c0cd17be2e1407b8dc500de08ec1198253154936c6464800104ea09ec06b8d4d13662aac42d8ad5144901be55581d7158601bc1d74b4396ca327256ac2b50d7d035e550823b1192000415b839f144a2aac56a8aa3061a30140668bdf1ba6215c11980d701c52b561e78aa2944b116c550823b06b228941e78aa2944b2a841eb8bc70f5600dc0188d8f01323712480c031006e021c0418dc48f572a846258b42879f2b545a783ce861b0c34555440d95563014186ca510f5503a65a68413081a0f5c57e81d715a9038e20e842307ad02de5a786b480db263c60e8a13139e2ad403680e312be23244c78441169a24d4209840d154208ec2198afd045e2aa40eb8b73056e20ec56a80e907ad01b64648aab00da2f4c550406d92be284c4c78b47183a201c464830d120201b46e58aa080db373c5558359100e15a4000806d1556201c5098aa1016e36c2036caa117be00dc01e8aa913ca3714607879708fe32540eb806d08b62b244a8490195561a8c4af85691192263c0008a130f762a8411d8037007a00c455489e510be21a4357889113f6240400f80210c4e281a480c2b7154208ec55587af1b8a0d7c04186cf0cca02b43cb847f192a075c036895115aa2b2419784f0861b2aac351895f131e201c2b48a13168e30744648001061a36cc555430d8f762a8411d8c97132e1dfc0c58c4b142e018c041846d1b7e1abc15481250f5e0a4c2258665059a0c6c186897c81c7263c403856914262d1c60e88c9154208ec6de8aa112be263c4038ab5183a23240008dcf01c600c46e98aa1047608b4119841d0c6e108c5518a510d6a2a9456481ef013627bc22540e39192263c403895f1b9e0e7c5508ab514262d1c11d8569183a36cc64b89970efe312c4bf8c051202075c551866d01c6199a480c22d084a24046eb8a249b7b35b4554803d192e1dfc625897f00c611b41488aa1155200f46de4dd383ae214c6e94dd794a22a8a6e9c66d1545373e3518569131e284c448882f1366216c6e74dd1955611b4332828f0769373e55486a314262ec444882d1067e25ba1e7c6070bf21ad214bc401079e0a5a6e5c01f00322aac0438c0e9b93224442d89b29b8f1f340e88aa49b8b112c0928dae9b7f2aa41478dbd92f2032419b8cca9b77181404a83da948b29142364db5884a27f41154db3931e201c2b48a13168e30745508db10476265c3bf8083154208ec351895f119209d413c8a1303160634625806308da36cc09287af052636d442d889b041a0adc1f382cc9b6b000466582a916ca327418d8665059936ce5548901051e0b4406488889b632a8411d80011b22033c4bf8a07010600f40188aa9089632fc4f281251b5f264c3d786849b5b30142bf87a5154536ae13b8991196536a607f80ee9b4f0d6c6d2c2a31361368e50984e513b5368622087bb154222d421f8aaa9b3f261450589d89b3b244c2ab854c9b370f741ed8469056e223a056c0af015a06426ccc2510455365e025897c839300dc0e48c969b2b185c16a4d93813a32ea6c8caa1006e285a659ca13196522e61b088b9155513ee09d84fa9b1f0f8403c83d69b1b17e430389589b170d641b0892e8cdb2ab445a866c9b132ab446089509b0f00f460c49958ad2265424d84c69b0b1104219843f125e22d45554d078d36341a6c1c7c5154536063518803069535fe6f088a71bc535f66908ced108935ee49e89349af32a8c35c87a50f6535de220893d15c135d6371853c9ae71e7c61e40b1954a094c0fb80b103e1030606084ce9ae3094c0f84c8d827632326b7c09115a531be0998c6e9adb24f43dd452f8f4a14ba6b5c7a30f4a118258dc7ed0ffa1faa409c813163535a62b489d09acf1b746a24d658b1219c26b1caad1a8e25426a1c5e50bba25626a0c09d08b60f5a668c1630059294e6a182451a81144e529851315ea32e2289c51319a12bd66618cc515ea32c26b0cdf91bee0d8445c8aaa9abf251459e4d5d8bca16a44ac4c7b886231ea08ec119023a0ed20a2c14b028a0ed2307caa10c1e112a152c2a5136119c62fd8670977f25cc50689e513b505a60b48bbe8db72a8421f803d119d1b5e36b86db08c1356e0db81b3156d2d1e4ec8b47139d356622d802a8a4314842c482b5164213c26abc7550eb2)))) (q (q (ReplayFast.packedGroup 6 0x25ec4e84dbf85620f6a6dec0a300ca32ba6dac3a90fb536ce231850a9b632aa42b389789b572ab445a8d1c9b1708ec2b48a91170d35c65888dcc9a1f3bcc3038ef48b83336467285c091a7343c46949ad827a181c4d68b7a9aab2ab44c289589a9b177455685e515862da432c4cdb84162a92541c1251505336666c81d719b5306e6808d0d183534fe556836f0bfa1d8a694c6a116ad1d8e55687630b8d25264a48aa899d7018c2364ce78c6e1ad2668cc911d3d32b655685fd13c5329e18382fe98ff10fc6534c5d8e76243256fc43f15bd314642885c2989f2aa423680390f5930c614a8c30986b026c1af807c98631774267482b890e0dcc145882a97db0a544b74adf80720c222f3c9070bcd0f7e1ef8adf07c12e3e332835d07712e1668a82071a2d2d0e0ab823b17352c961058ced1a2e33d46564b1384a61c5257ccaa1010e10fc0674a7d84a6059411d8635046929861298bfa94a7118465589b291ef17f447b4a459822166251accf71a1235f24a7c5fd06ba34da434c93d09ba1eea42ac09d1ae1211e6898dd88b93177424385c915f226d241ac44b0ecf026c1eb4763964a17323afcaab127a1cf2305c74304e5163e302809d07b20adc15582b50c4e163c44545c5806230d22d9c3f7122a29122d8c6051549163e35280f089c72a8407c8d9087931814627435780ca3642178cc7f0cca0bc42364355856a181462842f387d6024c4de42f18f5e0b3213ccaa905160ac417f811507ad08b66f0880f1bc5073e04e806e839b37bc41a8de11bc635fc6e0889d1932059e4178d1f1a69044e6f08d291bc500960128aa481d3211c428882f0b8634cc6e18a31106a059a073c5c50b7a08b2036c35b089500960128a13139e1cfc55a8741168e2a8c6b58cb3100e15a4465806d1556039c04e8aa708b601bc1ac87e907ba094c5518aa1047635442188667046616c43d5859d006e00c4527866516ba049c1468113098d039e55a80251966284c5a389cf0e82232c39f8253154635ac0368e0b155633b464f85190a26336c6728cf9154e02746088d2d100e15a43b38e1f1b563adc7238aa11846166411d8bc51aa61c6c333823319c63b7c2ce895119ea293c68788d31d0e34e42d1820d18660bc46788469049611945a68839126a37340738dcd0a32144c6188ce519f2288c29685bf15560fb47058d6111a21abc4388a330ec61d7c6db870d196233146898a3b0fc237641418d211bde34d4701882f1c2e37047158dd51c7e37ac2f98e0119222e3c13c8a6081cf2aa4073803d052a1afc444897f189606343d58979056e1d8c3af80f901f605241a381cd039e163c2c682f30bca2aa414a8a250a0a304461984c31aa6075c66d8ce319ea3a1c0ea8edf193e14642898ce719f2094c2d98db91c8e17046fc8eb703c204ec68a8d011a122a8411d8bc5192e10fc06484db13761dfc3d589791bc619d40a384e31c663a5c07442f3935613c2178c09d155601bc15b8c9f0a32144c6188ce519f2288c29685991aa6338c67a8d0f11a634e42d185bf15422f1461183ed1c16358470f8c3301d633c43528855065a20e444580e711a222644338893146632646db870d1a3e344c51d8d351bb20a0c4178def1b82380c6ea8e171bd638ac7008e3f171e17cc3818c91129d09e63818e8a841b2f0467740e795422aa421f803d052a312c064406f8c160f5a036c3cf15410096509898f1192201c55a8b47183a15a4036806f01ce0f245528253013a1814012898f11920f24302809d04a615a4000827504f2110442f886910e224f4550820d155608ec15b823316ba074c0e88031031a1dfc4bf87ab05e2018c50b42f18f5e03f41f3829307b20b3406e846503320d5464e835705e60bc2012c93508d200ac075802504762a82012c2531546027400086670466075c5ae866d004a2aac625866507b20adc4d9885b120124a63cb839e90ab02746e68ceb18a2182e58983d8879f094c11d866704662a8c0eb866c879320ec33f88691365039e552809d131e201c60e8ab514262d1c036806f154a36e46968c9f0a32144c6088c330986354c67385c119da33e4511852d14562a8c12985b31552391c2b488c91bf200041e781d716ba075466d89bf0cda00d46688edf0b3a338c7438aab1c1637342f28cf50a0a0a5468788d3144a34e42d18d131bb228bc3868aa915560a54705803519a23adc550823b087e03243d58a7b12f2378c01481471bde03ac7198be11c0611a41e48a3b1c2e1afc7158283107a039a05bc0b712a10f3e129823304762a821cfc665178e0f74049846c8637213c69f41679c0628d470b8a3b1c560a0c073ce3f1aaa2fb2037c06d131e201c5098ab5183a273c03780e700de2aa44c78ab5183a000431b836f02ce0b7453e84331541059e42a8aa081cf24a41cf898f00022a8c0738aa515462aa4129831b082610b40b3866d15550c6e55482531b6a255c14c856914260bfc4b7803506362d7438a841d013a228a18dc6a50636221a073c8c9131e116c073866d14a2075c35a8aa50c16094c04e8cbb016200ac0b381f70846294a073c2990ad223244c7800115560f3c554842d08b62a94129809d1b6a039c45182ff016200945ae4a5381423172513c06501e128960938503098924a655488c9131e000413a8279041a0adc41d8929006a0b7455183cf144a) (q (ReplayFast.packedGroup 6 0x3bac3134eed87520c2243dc87b08d92eb66018bac9dd70aac4c64ee99552159c11d8eab1bae300a773c2ab08d90c961928637154a07545894b4996923032772c95f17613b8e35089b8992733a47104325954a07541928c93127a17e450e82170c3e11fc3dd893508d2027465d8aa104763a643a0815f02c6274c5b186170ad21fa40f24c9384a61c523b3c79508d90c965548aa503aa17e450e8aa1047600f4771823b0bf20ad41928333065e2f643b38c9302be3a62771ced3013a094c119874102be058c2428b6313a6185c2b4879518be2d344bf8db101923b766de8d9a9da72aa4550803d0ace3b4c6258741090a2d8c3ca4b258e9e001459281c09db725ec5f94ed399961eec22080c89cf3119473c4a419d0e14145204829905224543af4e9f889a2ada710c4cf15c6132269fc09d1ca61a9469f4de3893631726bfc6bd12362d4269fc3d718be0adc23c865111152a0e2b285d91505323e12b8234950710d4121864e8657055454141e581f603f476986268303115c2fe836f013a350464787e906561c3c07d80fd0c4e049c0c08151188a33a40f284c8951b18dc2ce8a511559081e1038e208f8705543e140ab955a0dbc69f8a8d03b602aa5bbcaad03aa18dc3b148d7813a0974075489d9c9e36c2428cd011a3e35f45bb8c988417345468b8c990416081c46b406980d2265a2ebc5d71d3d0c6e6f58de11552327c18d8deb0b86378c428889d06920e443f049059bc2378c6bf89049db3139476bc83d18112dde5bb874e863736e418d8aa89dab0adc0374ed3824e060262dc23b1b9d2c467008b1118b53b460188aa09d9f37547484dfb87be363c6fd4ecd8ad2274a765cc890d293b2650e897b0e76273a763ca7f1ab611346c74ec593ca3b0c37086e30fc62762761c93d125d3b064af8bc116d50fee7198e3507e70fcc1fd8ab69b9f00f46e74ebf86b20fa41f04ebd821e04425f4c2e717d13aee2758eb989ca273a269c4d509a6140c5fa4249849208ca61bc567186d3ad669c85a29d67058c0af88349d631cec5b145b387fa16ca755caa9007a390a754cc4b07513a964bd80249d47363c657c067195d33366668ce29d133a2417f4b6393a62d8c4e74e9d82be213241ac53110693a6e12982329d33094c3334e7986ea39e274ac09307fa0f625d7c2b50a622ebc41a476786ea1d9a749c1bd17f1324e30b8c9308953a466f58e009d1f2ab452887a50b393a3601e8c969d130c2c4bc4e8596fe189c72d4e83988a292a740c93d191224ba73fc93d0f7539f67198e351c3a0fec1f981c29cf70cdc1664e7981320f5a28dc51b1d5139de3a78cf6932b26544e94e7590063462739c74f108939c67198e35170216ca481c8d90226240a737cdc31ba916ce48d85b29cdb37ac7008e128723330c66281c108ee0e42520ce1f1c322902404c3e107ba0a9c4044e6b9a6a20ba734c74f19ee34225fac3e11b1e30fa534c09d016129067158a4114d20a0c2f98a5519223a7c757884b17e9399e5568d6b0cd9399604e891c9cc70ab44d8451d92e62fca28dc51b0a3a11b2730cc890a71397e4538b149cbb1b7c4af8a589cb7024c5254173809605ca72cc6d708c21a7c2744e57930a395a3dbc7ed0f6d395e3988c668f870764541465b8f86196a72ac36f0866109a728c70f1ca203aa729c09d01d5394612f8c449c9f11a44ab80ef0c4e36f408d83d89c9b32244974e4b92ae24d252fc62715a5296649e893691cb297c52c8ab88d871b0c538457d8afa08bc48188e51b6d290e4c28a6f1485392646c89029c8b24245a84e43955210cc17f4d1b955a294468d4e399a2a336c68b4e3794ca1ad242ac8551549135e26b885c9c0f133c26585e51c0d2c3e04f8b0e9c6325cc54c478b99621e2a717c11b028d38a642985c68f1730bc3c54e258d4213a2711c78d17e9388666d846c9c3b2e042368e1b9c660fdc71a479393ca276a3c5c74f17ba33620a3c14707b10e463c5879308dd0d3e1c8834e9ac3345468f497d88b62de22f5c5eb0ba500be017897c9a1f15f44814cff824a3062678c12903212cd64458b35111d241644e846e8ddf24143774ce98baa176455b4c118d4a0152074cd0f1ac2141475b8839108a347c07445999822166266cccd9182233c226dcc1119b2136a481cd6112051fee6088cd90ff528e66b08a388e1b358438644bf982212fa2becc1119b215f23e8cc1119b21f423f0cc1119b21f82617cc11185d30b66088cd918592d566088cd916a9168660885a089873044261474f99b21d3a510ccd91441002e66c800b19d233fa359cd0f0d651bbe68786ee9c0335847004ce599b23392671ccd919c5380e6b08e029c2b1cec4f2897b0e0138463f389da9c1f19445ab47bf92ca1a7c44345e9955a17542f489b48cb71efc32d868892fb01044be40358bca1eca016c0350059268609289a09c1b00d46cb4e0782521eca2cdc965176104ae09589a08303132c0c084c70336132a117ccd91ac230442cd89031ae208ba5facd0f05f22fd2702cb5d14e922164428c649bff0d746b14dfd8cca2aaa6fdc3ef08d929ce55688b514e537e63028c8c9bef28742bd89ce9beb257c4984df3930a24326f4c13d0ee1375e01e8dd69bcf15a44e84de5955a293c68d4ddf961625e26eec46912b60f626ebc1251b9f159c0c54dcb917222d41da4dc993ca) (ReplayFast.packedGroup 6 0xdc25881888083060c02a80d7155a3b245518d1b0f3e294424d8b751542040c50e873b13a615a43ca81e5056e135415582b1056a132c0c0812508b6189c02081aa83cb015406b8aad15461e7c5288b750206350455241ab84a62a92020cc5518be136423680990082112a0c0c73b135e2cd46c086a310ca19445598ace82a3138c33240d783062a84081836f08fe17e45518a1d03fa157422d815114a2035c2c48aa51a82027412e84d5137a34fc71085dd1afd035e02a815115462944081855d08b62a840fe818306de11fc2fc8a1d0e76274c2b48795154a0d546a0809d056e135415589bd18be035c3138d7f04b6163c38741518aba040c55081fd06de11fc0a885750b0e06042c3857508b60dbc23f85f90c3a2a946a0809d09aa093c5254181950617a462281aa82a3040c2ae845b154207f402a818306de11fc2fc8aa3143a1cec10b8a830bd226d436a85e502a2040c55081fd042e2a0c2ae847f0b0a06045524151954a350404e82b7055626f46bf8d3f04b6097c4dc86a50e1e39440a881e4835706b40d584d8849f38842ea8c44829f1e242c38ae90aea116c4c684ff09e63b1c62284d3006e011403884d9029e093c5f5421780aa1cec081855d08b62a840fe818306de11fc2fc8aa3143a085c30e85910c3a085c23f8181154916464e985690f2a2a946a0809d056e135415589bd18be388406b81e504b617943878d7f0b1f1a944dc458d90be2dc20c7c1911596063a2aec1831cba0152273c45712e113866a98ce2849b37b470041fd80aa287439d8b6283072aa40818055154628742708aa90206015455185f906de07f408a85670f2a2a84219803d12f2060c126873b00a90936552824d154a2aa42b38433007a25e47448795143a2b346c0863f1995093604e845b1a82317c4de84d504be09340a78c9289c32ab468d8a510f3e2dd424d897b0ace1e545508433007a25e439d84e7155225ec2b38aa11d560b74219803d12f23a2424d8795104e261450e8aa509c22ba41288ae51de113866c086a30c7e067c445845b09c1139e22d8aa509ae03dc6de880f0b1d135e550803d09ad138615b883489af25fc11d43cf8c4e292a0fec055143a1cec5b141a1955a13ac68d41859656324a08ac49b08fe346a081caa50c0a015450e81031d8624f476286df0fbe1b843718935139e274c24284eb154211a404e82530ad21e54556823b18aa00ac62f81d50cea0dd41b985ab0649040e552860500aa2a8c50e8aa917de2a8411d803d013a094c0d08567033e07f40ea847f03e2185426b84e70e7638844e783cf04a60274550823b0c0a085c11485ab03260f244db81851376040c2298114879f251c0b1816d0c2e263c4c883c919120c6a0fecaa90ace2a8401e8bef155a346c337898f093632243ca81fc864b32dc4a3431b88d212f20fec4bd1b0a22720e6c16302d9068650e8eb0833f08ec0af8dd6822b11fc674867481d337047674055954628741928aa51542045402a80e9155a35443a0815f02c6273c24d8baf08b635443a089cf02be058c298815714a2067c15b82b1196e2d74239809b17561c5427589bd1afe096c771419f82be058c29883c881d328745518325022a01545f9866f15422a945568625042e181420e8423004a126c4c78ec1013a094c1e480ef137a1fa426a80fd01f607947108151033d0166219830880ab045464f85190a2617046728ced19f2288c696852d0b32354c6718cf511a634e42d185bf154208ec6118aa50c0a0c9476f8aad143a391c6b6893d1db630cc49a809d04a62f1423480eb19b203bc62a802b01fa03ec3d78055093612143a083ce80ab3884074821700aa15d40ab8677123a067c5ae82b107b10156352823b143a085c0fe863d0c8a01642c88055042e0ad42b9819f07b1015602a858d02c600c40c2819281d33b6c74386051a5a387c38d87150e82058c6108b5d139e1e5415889851c3a01bc1ec84f31c1236f40f08de11a023454074419f83fa067c55b411595422aa45528a1d022a068408a8aa104762aa401e84330efe25fc5528605064a2a8c50e81cd15522ab45b185671049073641385671b623aac032841f08322c3475984e105561d9a0d0cd510e82274c2b48eab13fa2c4a08acaa1155200f411d8aa50c0a0c945568a1d022a0c945568e471a5a327c28c851319ca33b467c85991aa6338c67a88d31a72168c6dc8d1315422aa401e85c1144614b42df823b18462a9476f8aa31d6e3a8c619809d04a62f1466c88390ace3bcc6e68ea5004a376424d8985145e07343ca8e971c0628e45208e010342330c0c6815719621f846908d35105e37046ea831b169237aa08ac11515422aa401e8aa51d46094c2b38ef2822b3a940128ed30e36126c3a081630a5602741298bff0f2a2d74158855d169a25fc17f8db10192045476e455d87ae0f6407781151156189a0d0c217143a06140d089bb0b1a1574320863d041e07f43bf86749de7150418b832306053a8e550823b143a3b4c554803d0f7611042b38e88975f181415a8457175e0b8441a4bf3955a25ec5f94b0d9552159c75589fd086600f46d8823b1dd2325c625809b011e32bc4de4553856e154a412c741155208ec01e84331d56325c6258979083e1064586873f104a0adc75183e0961b25ec58687a519653bc611d81571ddf1e245bf4eeb9b7a))) (q (q (ReplayFast.packedGroup 6 0x3a9e30283e2879314c41e4407b94fa01ec6494ea3948a287c65c8ccd06893a6615884931bf13a2615883c89d072ab445a859c9cbb10c467e4e5b868a168a72bc0f71cb52fce6198bc5185d16966db8bf286870d0c2d24437886e2a82411c83d10453946556867d0b3902ce07080b303e533ae0c98c4b19d51fd655688c10fe9393e029870f154936265568a6f1b1139166a383e7190138fe3328c80815f02bc06281f2972315945c84e1d8ad215646cf4e1984a62d7438a449f9106127a70bc55f17cd38462ac8be685ab17ec16a4e0d8f5e0aa427c4e03954a04ec399450f8a1e145462240c18182131a51ac8a91469380609d8aa498130db46044def8e1a28ea2a8c551067622c26f6c15b14fe06ba0b4c169089537ae52883d08ab72fe42ad896e9bc32ab43cf866c9b7b2ab43cf8db394a233d26d3cb2b09e9322e09d8c8a9b3705c431c854c9a3b2ab43cf8d1c9b2b27844ed4d8b83fe2fe26bfc95f097935f64ad86df12592e6674b85051731127e24f8ab88a2314442d24d6f954a097469f4d6180a6097469a41318262322a6a9c131035d1a3e34784608beb17d46d94d3f954a17ec09d81f09a7717f46ca4d3981ee35ba69bc1310a062dea69ac4651ca534c622b84269a3f27944b98e1096db1b7c6fa498b93162db267ac65916d21672672c0f71a4d338e68f85a2999f126c4e74591931e1642565cd13159532a63f389d2992700f4219897e991f28dc4e74c7f8036006400e8b7e98f337bc44e4c77955a11fc2fc82d4985b23446dc4995932a273a610c635116a2ab2604c2e11cc52fce6e688d11c912fae350868d10ca22225edc42b16552cd613e8798962b20ec2cd459f93b2274c39f84ea813302644de45258b3e149234dcb150d362cd25d5c6df042103c604980f0973f2a9455086d496fb387473e8b7c965b0dbc5964b7395222dfa5b8c031192d2d6e42189651811097e680825e9693168c2d64059807a0162596c45b16592cf635e8e448e8f1b7c3a340d79006035a484c1651aa11b466998dd883b7076c36848e79212239a59cc651106e1a6c5ab4abf957e2cf259ac2c90eed2cb62fe8c78914f1a6c4538b56964b312c236485190a23582120c241142d2c3e3528776961b08ec0ab8c8e95cb130c40e4acb9bb22ace6f7882e94830dbc5204a83812e266253ec03d0866265a520c5f90b8d28e60a582a707b126e615b89b8946b255c6bd4a2b988a033a508c83b0bd127567168e3e936f01143d749b1813a292a48eccc3038a3312471c6e10b311d7e49e875f1672238a485c241165521466808aa510a22c946be48f79d322a92455c5e50ebd16fe65b8666801f00440078ca88b5b16b42df452d8a5a16fa44fc5ad14551ace2968a2a8b3f1acc2cf489d9c0628e243ace031c3120be7018e168ad715ac67245138a2633922d1cd3b0b4520a66678ce281132a8c4cc89d501122e7c555482592be393a3fdcb051b351fe669b8aac8fc335fc55547c390522aaa3d0ca0b1cad1d9e47b8aa48e9f31fc55446d583aa29f22e4c5c915591a5e36f8d728d23007c5ad464588fa056c2ac8bb68c8309143fc463d891e1f0a30ec61d15050a161428da6892b12045084121892a04822f4c8bb16e5170e1ad8d30805b058c01645c1806e03e40da804500e1053e0a785c2864b07541924599927a2fda2c8c7e713a5163e62280ee8abb03e463b451b84760c9227fc6970d210a8615089b089a70b7426944d582b2055422544d382b238321fbc51b1d4d0f2e0f8807703f10d166808a34863f11e41bd425f8ff620ba127c1d504a6227a10bc957165908464ad8a58841f21d44e941fd8e160bf20d5c31f064603aa0d3c74f1071062e42283910e9d060e12981d50e29053e6768c2c820724f449a40d78d3a1dc202ac90b16a10106551805502062a8406b8aad1a363b24528879f16ea126c4c28041162e053c2ba85870f12062c0c18e5d00a9062e0c587950a06054c2b28e210f0e068c1e58e828317189c525809308da011426c81a716fe08ea0a7ca1d00aa060c55080d7155a2a8c68d8ec90206010458b835906e20db40a7873b0936062c15583cb13a615a43ca8627035603ba0c5c10300820db41b88cb7154208ec50e80550306035c5568aa31a362c5c1ac814f0e76261424d879f14a22dd40c58aa5013a32ec4a383d9114603dc07c8b5d1afe1a943d7803109e6064c09e85f70eed062e1b68371196e08ec1ac8b170f3e29445ba840b0442089c552885d013a32ec426813307b2189c29883f7006206065a08b50829f1cec4c2849b15461e7c5288b75100608ec65b814f0d7229c45a88aa5013e062c15b82b50302274a0c5c77307b20ff40c587af08da04cc279418b800600dc3d08193068a2f6a0a7c9af0e7613ac4e984710d3a15a42258acf024a00fc0c540418306015406b8aad1d922a8c68d8985131e126c3cf8a5116ea2a840818a1d008215d42c38789029e13547108e5d08b608ec0ab82571d0a31543ca81531b1615940d189d3188a1f9c3ef8b0f149507963f38e5910ca162a0a7c04101ae2ab455180551a36261424d81830f3e29445ba87891542040c3c381e50306015406b8aad00822a8c68d89850f3e29445ba849b0f0e140c3c48aa1020639740a7845b0c4e084410784d3006e25fa0f2ce5d029e116c2b284350486363c269864f14fe) (ReplayFast.packedGroup 6 0x290e69d8aac842322a410849778c6e39520b0ca9b02c1208e4bb88228aa30b4c2a8459991521662520cc931541282653e8aa093bb2cf4555498b94822ab24b0c8ad14851bde55686f70b8d0dae556895916c216720edc36b03b518b639a862c91ff021c758408f86ea077c047424384863b72173c2e7166123ee45d898a8d8722bc3614403880638ca455caa9085a2a22442ce9f1d7d1d7e6928aac8d5b18141ec41a5827a06943bb461592c2282436945918ad22d9a208cb3b08950c3e3028788858f282c68f42198c0e17f46d541ed8c0617c46ad41e98cca0f7a00bc425002e0bb41758b5d03d2251c11d8aa083d3005c0b240ff8ebe2aaa055c4790f2e1e4423785e5061d02263d781ed0d0201f615581330c4d005e00b8aa9084a10844fe81e9154202ac129841b013a228c00b8aa913fa109457e80ff002e2aa44fe842515fa02ac20d809d11461a9465d825300fa18144c8898f1426108410c8c89110a31943eb87cf14c602c430a8c03027a189c23980890eee001456782c71b05086600b8aa913fa1094129871481ff284c35280fe83d3188424d82531426273c3a0873b045503fe5318de910b902ae00b8aa900fa26444c789fd05a2106c2128421178202ac12d88030e2902ae5508ee5056e257c3518605013a0f5c47f80ff16262a840558aa10432324a055c23b128d01f64fe842511f62bf45504017884a02ac2088421084a02ac0f4801700fa263c4c88bc10646284c4af8ccb154235443a089d310be219449b88cb1799104650989cf0e823544550432385c20b9c5ae82e116ca32dc426430b93da1ca44e9424592f63c520f4caad0bfa2dda00bc0ab084a005c3a08d511541005e055841b013a228c014807d084a3864589801703ae07a43028957184d07a621280ab0836027445181e900521a941298d5908420c9c509848513a62d8c4438e19030615a4082879515463a9c56486651b562aaa0f4c029021a3862055c42508423ab4055862081db22a42cc40ab9d5a1cec03e841b082210846f9860501da0b8465e82b516ca07a423a8139143a0c2c1918b7b13a6273c2b489ed131e32240928245100602ac644873b11822eac4ad8aa1155624dc5c182f110de00dc5e58bcd0d5a2bfc5848aa281572fd4055879f154509162a0825283d32d94172873b05ce264c6f985ba81db1cec6e48ab51426263c4c889d3191203b44608957126e1abc35286a31ca62b6445140ed8ad2284c3028d41056e2f441558ee504a602744de86051ab203bc07589291d9e1a94555846d111622d42d9879110b622aa055c7eb048a32dc02f407d884a1084006801508e63d0439d80ab0c0a16447a084210c0a026c20d82b501da0f5c03e40ed88420054212800d0156106c39d8ead1be60ad43028cbd013603b475386df12be2dac6fe40ed81363a9c30280ed0356094a076ccbd002a004c3d384ef0116028c4ee81e901d9164655a8a13131e2644275859119121a343508865111634a415b8d409e83109400a800d1c313ab624d8ab480fb026c7568bab00fa2a82756c55d154101f603e8aaa9ab302746ac403b955200ec7564f3392f63792364c6c90ec93ab619e87da8ec311e43b04cf599ea2ab2711ca1318cd344627584711a212bae7568edf1c4513d627c8aeb09e9242e55085010c4e3ccc121890a921318e44844963900a258a79fc0310efd160e24385829e7b241c71e4085810a01cc0f94079814a01e40f94f3b85263882201ce351702100a79cc79f149e2562183c30706013cde60280870f5e381a79acb5d128d3af625a81270962320446a8c3e8223044475e81090f5d3cce6c88a070f5d3cc607b8a069c2311f431c82e51c21383e5098e0e828b051408e84f49e5f2aac2188083075d3cb61298b5d04553cae3508a13110d3ca614684c8975722a45d54f27807225e278cc9851e313c96313820518893c8e36f895f09793c865058cc7139d2d9e5b389d2992b00f455446e98106325207fc0ff0dd13c7e2af8e8c9d07235465783b6949b293474141db8106076a0b0cc0502c12fb6554855717d93c76556836f16ed3c6e1548d649e33282c5a34f1788d2116c4984f1593ca201a4ebcccd122e13824b9c97313ad3c4e39386ed08c1311e15b884307b5046e08d8c46887b2aac21e85e3052a0eda788c0fd08a603ba706ca0d130a2ed23d3ce0d08d918b63d3862c9e1f11b414886749e1b2a8401c80f912fd3c2e7518e6a9a9313ac4f68d489e1311a44ab83dc826311b43d781309c7b38f43814add954a027456e4f0784ba34e241fc83f15453c164aa8ab89e0722d455582931c893c06225804b09b13bee5508c4b1df53bfe35288869dfb1b8c37089fa8e872fbc3a187450cf93bee3138a1693f7194c230867d13f53be604380ce82d3248c0b44ef78ab2247a078c0f701e120fe3cf87f1107d3bd604180ce84832a840188ab7188a09023eac8d50fa91a46348820104122ada779c7fd100a21f2771c70b157d0b5616a8aac9dbb110c5c84b6796ce274267fc55919fd126655685f90932172a063caa1010e10e408580c69da72a8421f877e93af28344eb4ecf814601d41ee4051984a01421d9c9311542021c1d945bf847616fa764c13d03e13b1e4ab8843110d0ec6052808507613b162308bc10d253ace1ad82b113193ac61f5809301ee02d21dcc2950771)) (q (ReplayFast.packedGroup 6 0x13ac6c640279542189c2368a1705e6009c5a689a1889611d433e437f85260dfc4b4438d95422f7c06780f71b890bd63cb86650cba0eb45a68c5485df0e341c58027123e112a02dc79715422c0c14982950cba189c0498a1709b22b4c0138c1105de016c17a45c7954208ec37186e10fbe05942e389a10ce62aa24d2caa1186a2a924d0caa10db600f462082df0c220584225812518e9171e5568635092217e41ae85c703ba077c3238aa90ce7284c33942eb8bf20d745e3419b86ba167204cc45b06b20b6c554819b05da0bac492855908fa385417987971b8a199404c498b90a62f42492caa10476318c6c847e385da00ba383c9450df7293c1b546738fc61e4a334c43112d119763cb8d1e81130224552465588fa15ec5cb87890262189c28ac04509b10ec616d8d9a870b356c0c8419b83362ab218ac4671221045e2af864716c1022608b816504a20c540e881d30dbe2a841b0847d0af63a640448f00862b045c09d82510af6059436f8aa106c227bc1c28aa30dc61b8418a8aad09d637821c2caab0ebe3a6461a80f71e010d860da804501f200dc3418070862b18d453a8aa0822f045c31a8aa503aa29d455042fb8ae2160455b419b892218d417582ed10a6262a0cbc44b1226268208bcaa30ab21f743708aad0dc6194c6c486df032e2a84586823b04ae1f4c3ef81651bc22aac271819b0dc22ab437186531bc22aac3ee8aa104761b7c3e987df149e379432a89250cfa2a9468586fb1ac21c1c4d489a5022e0bec1b0419b84860e14550823b15562ab40b288b9124a19f41d8847515562a8411d825702ca181c5148aa5013a358461a8f1103361c1c18a89a9134a0bec1b087b2833709cc3398ad502522a442e28a8518be244c22584670d0a0a340cd8d5a8763350c781870b07610e164a88d4d154a02746b08c3503a23c443348f01089603dc7328173006211a42338aa9088a233c60287bd179e11b432e83850252065426285151ab5197653586530cba2864447883d13522afa3dec1b1024e0652334caab06b60a3429d8669190114ee14687bc87632aac139867302522a442e28b87154a2d7447f828d0761066e0cd8c8086c3223c60286510db62aa20cbc5590c721f7437086e30dbe089c110862f0c46086c3ef816519522a8c3708aad0dc6194c6f08aab15421b7c0cb84d901ee03f45d48a7f1ab62a1429d83610bc2321a29dcaab155a194c67a8de50bca2a9409b8c3b0526321c28a835b099e112c29d8cf297531b8455686e30ca637845558197027a2a8436f8ad518c232240008aa5026e30ec6b08e53089611a40b98a191dfa20f449a8ba9155132a65508aad0ca632a46108aab09c62a8c5558aad0cfa059467881b10e162b52678c665155a19f423a8aab06c21ba45568cf11e0632043138cfc99532ab43298ca912a133f61468f0099e3350c654c60710a92ea642c888e832f04f43708aad0dc6194c550804b032e2b546448001154a04dc5a7cc3b08952b56139867319e129be509877094bf17942d789588d33226434c4a15856e2b523afc47d17510cfe55685dd08fe0b52183c25314bd0b0e46f8c05132d0afe2fd847f197909d665b885681db15a42ab8b66817b23044ab80bd126e261405e80ed15521cfc13889c10882210c4ab8a0b13b615a4350810684e3261450589ce820f2aa4443889109d20cfc18340bd81da11c413a82710dc62f0415f82c3020e110405e472194de1d7c5a789508577287444340bd95422aa44218957130a282c76389cf13b62244169833f0ad20c04458829505162aac6e98aa5118202741298ad3154602f45288a1517fd041e138827517821b8c55082c3057e03b4554884312ae230423882bb0cfe0b6c2198639130a282c76389db112233f419f8569060222c408382951556374c552809d17fe02f4568470386661c0a076c0ed154909be0eb823b1bd103b613789571182282c65480ed15421c841298bfa9953261449682c3139d2fde61d8c56942b18d43af472183ae07543fa4703865e03aa160c70307da38ea137c8c112ae09bc15d8937057e282c4ab8843110e384215dc985141624dc16189ce84df210c4ab82bb12ae0b04172826e858318e4550893d1556255c3508c530e410aee6cf89851416217c4e782c1112109be350872081db26144608a6f0dc603b45fb8aab15461e7c6ba895112ae37f4550827504de21bc43082bb1952285432b4dfd8dc61d143464a158c660b9450a4de98fba08ca6a7c47f1a3d34ee49a844112d1349615a846507c5347e23687af1e7525ce3948972997711a47324ca9941632a241ac605106928561b28e5c8cd71a8c50c866a8da728543694ca792be2daa649c5590f2d25a655086271df211b2369c9690da531962fe8aa70cfa2ab25e8cde5154520262fe8808976f049c0d8818e8d832ab460a8d1a8d6f1adc360857e96ef0ad42dd4b6182b62eda5aac2b50d592cf600f80191a8e22d46fe8b04966315dc59542ff9a9e0a6417f4adb88c21a7456d4b0995520b4c6534af388d20cbc4434ad98d4a1a8c12980ea8ad715ac66185130a32327c5798cc492972aac5508aa9087e252a4fcc56913f1022607b80889217140c485455b85a6156a564c2711dc5238e45788e295371f9c72c41f596aa3a8a028c01100a10386552813303ea03845bd4a89916a391253ecb551e15) (ReplayFast.packedGroup 6 0x2ab46f08b691b55342e099850309e5340e5ae884d089527fe31c8c5293b727fc4ef89da99fb26444c78e4c81df116c0774cf18572360a17acd2701220bd2541cb5d1505336e55688ad1a3932a6148846c81eb03e402380f480a3112c491803100a121de14c887698d7087470c467782ae19da5e5c73f1795318e554803d0abe10cc16d8140981f0f9c0a18041155522e645c88b5181e0f7a624c1650e352546658891717ad16de60d8eb4872f181c2db895086d30e5c1b4877686671a941998886936f1404281862708b6136462a89b6988715b42bb8ab6987711f43ca4c1192be30a2422c46912be03aa35bc8cb0d6d1e2e3c58844981f0f9c5554077954a025403b81f698131f9c4e74bf58e7628344ed4a278c0e215219aca2706692fb65fa84f895f71cdc4ed476195461e7457d44038ec2100a26dcc3315422f1426d4be58552140427a4a31969a033a517ca2f146235c46ec4be392be20f4443481d948a20725edc4ab096a063a428c8511cd50ef67728a13077a332a08cc11902860f825ebccb919992f4655583e9190129a65348aa497731d4c4a24abd802e2af229dcaa905be1d3a161caab0e7a250416142fd88ea0bf4139844b025214ea5d4c021004600742ee8d4e85df25fc0a082ee82ef2ab431a81d502ea05dc2a1816c973b11fc5d24b5f930a317257fc24704aa2ada57cc43517b52a4664584f509e604f45484ad587ea3a9a569ca1d09e92afe22d8d92953b02ac3134a9392fe1dfc6754a91943a346253bc7d9125929be644853c94932aac454873c9453284c4e945d1955a17e423f85d092530b4c49441af9ab606ba50aca1316c527be6868d228def20044058ab8814b2ab40ea86f680ef01dc05283dc93b3284c68c43e588a20f941ef41e986b207a2499c43f1556110445a8932815b03140568a9c934b2a942fe8854855b27944ed406f855a01ba284c7ed0a11012602481b5035d031605d80c503211c863908aac8def2ab42fd86f68a47126c2918de6934324c45af892e8ebb1bfc3ae41a383462ab24c6c6071ab9262e5248a670cb1251639d8a0d139d0e3e4f6838e8997177426549298aae2f92091c12318851646554829512de2fb42c84925918e2bfa48fc5e50bba0daa487caa9087e00f453d44059556178420283ac8ca70a3460445338ca61c82150c287054114361438da48a131ffc299412b824604aa283c5070a121434622434991360d2455447c9998a330c68a8d171c721f242fb485388da29fc01b8c968e0f0a6460446fb9556179414a8bf08deb04cc27b46e987263142209c41308821eea1c9ce39072519ce16d8bee8c9f15b427e84f48c9b2f0449845f59542006400e803719d636422f6c7970cba171e01089688a53340c22586170516398a265c5f90c991266554856719d60a4419b8978858b11bc5ce82c50eed124e23f8b2b09990e8609b8680872b2ab44ba8de4872732645528003170a11b21c7c73116cd0e364c389d886ff01d417ac0a103e50bce460872084d3274461484ea84cf09a413388f50be90bbe3bf890f0fb50bae11f864e843b058c6a84213824a120c26541a392f61bea0cbcaa101ee2be2080c1010346084c55b412185560f9c1ed4099955610c4607407f84a6394a02dc9571152040a013c6e300b62ab401389250fba1b8446089571542111404c807f154502662ac847d0f2e25a4010865d09d62b0a03fc7071559016e55286d51541009e49287df004e1b84371805b00fe026400a80010022124c1588a9308c204843028aa482433acc332839309322a94129809d154604cc05981fd09e5026603f8027154208ec49281650242199404c8bb90062312450b4099924a048403f8aa10dc602645e3839f12d211a4222819715421b545524197955a26944d0412180fe016c090807f00b6009c550823b0dc61b843ef8165177200c450b80dd01aa26f40cb838f072a2f7a0cbc67318d5048604c81970dc61b844a289a5089611d40908c611315065e5568635092238a204cc605154901fe02d86e30dc222e41ae8aad128a3794551405b804e2a8411d89250fba1f4c2ac847d0b861e5c03f835f06fe3cdc1c683810cba247c07b805b089501fe0138aa100fe18e45f1407f804e170c2ac847d0f2e2a8436f807f01121b8c370823b124a1f743e987d90fbe059410e8221044e1ba404c802105262f1c6e2865d1e6e0bcc1d08bde81332a842ac847d0f2e170c3138a1709b200c43528099032d087601385c30ab211f43cb8aa100fe1b8c370823b124a19943ee87d302ca090c2a685770ada1bd458182930cba25a404384390d222a9204cc13d14dd01fe550823b08fa18d42fc82eb14ee189c429805b8062285a013c9250dc62a8411d85290b8e11f43cb866500b618d42fc835d05d629dc5eb8eb312d2077c013405b8b8e11f429480890dbe0264550823b0dc61b8449287dd0fa6151c121805b020a0d6c37a405b955a1e5c550823b00b61e5c550823b06be0dfc177835f11722a8479b838d08720e0471085ed05e9016e37a8b030526016c32e8969004e0874049807e8deb2ab45508f370db62a8c55486f5116a36ac49e89350c0e11a449446f595423cdc36d8aa915462ab43cb866519020ed42f282f312522f1c4c68469169a11b450a867d08ee23fc3288cdb0dea207a179c7970cca2a8464085e5155a))))) (q (q (q (ReplayFast.packedGroup 6 0x35a241fc2e513fd1f36552809d1a0905d646088b88247122c0ba81228d6f1b6435b47c186b22af23cecf3915591bee52886fa89970d742654785886624ca3aecf3115410c5612c83148dcf29744f9467783ae37a2321c8c1167916de3038adc8b5b3ccc55640b7816e2ab2199ca1d0665165e50e8af28aa31544554454f84fe33c2296c54f15fd138636f879f0cbe138430a8f0489c32ae426dc93b1261130e22d88d6894b179430443bb90e2201a1adccb71d510d165098cca851f288c25242898efe018c1478eec841f08ec6244117822e0eec6dc8705041d045e08b835b04360d1431c8289041e0eec6dc803d01121fc44bd86951b0a2aac270899686b70eec6dc820f0512045c31c8a45143e144c6968de70a5a3ad450f8513122e33b467c8c1b199a0d6c39384eb11961b644af892c86b7308c70c4345841e291450f8cb10ad60d6c658856b041e1a5c61984c3143e254471784db1c7e2d2434b8c330986287c4a8834486b734b46f3852d1d6a254467d8c1a822f0a2410783bb1b720d6c11d815716b22c345cd872502ae08ec24d8991131e27b46508ac50eda2a944e981d103a6045a1adccb10ad6083c1ad86971866130c50f89511c5e33ec60d85ad09b6396a1adc20f0b2e25445228a1e8513083c1ad8289077636e41df823b02ca1c6c55245979a3234b47178cfb0a5a306c75a4289841e0eec6dc83bf154a0594129820f0f3e0d6c1dd8db9077e0a2441f8c05047608d40ea8a4d1bca2aac6a3843f13ea1c943f8803d0b2e034c3ae855f01ee03e43c28dd1024e06521adc3bb1b72083c1df8289149e0d6c45a8aab087e16dc10d8161007a265a2dbcaa5041e0eec6dc83bf19da16dc1448a4f06b6027445a8aab186a094c62087cd08950d6e31a8c391bca075c552825317f50bce75a852c8513083c14483bb1b720efc17987251426319a179caa504a62e9a144c20f077636e417983bf0512075c552825317f50a261dd8db9041e0efc31a866d155610fc67682f315e216dc2ab8d2d148a287c2898de719f214b475a8aa51836094c4a8803d047619dc3de81d103a62d7432389130512226c62b8aab013a0d6c1428e9917062a1c2368a19056e326c44745b79a5a05cc6588a450ad6287c6f38cf912a212962db852c877f1ca413442f3877636e410786430e4a09a431a8de1155610fc34b822117061e7432186e70e4a09a431a8de115560a542ab82270f3e0bcc060898d14d10bce639872504d218d46f08aab052a10fc34b82210f3e0bcc4c68c81179e0efc01542f398e61c94134863505e63784555843f17061294113821b0f3e2ecc50c8f0d1ba22f3c2368665180a179452f80050ff62cfc53587c08f3b1e743028aa48f3b33b45108c330986287c2898cf9144619544a88c1b0b5a168c26d83448dcf1c9423e82688c871c9413486351bc22aac21f821b0fe21e7c6a38c390df6138614a843f0aae1e7c23e8f0d1e6d09a64f689d0841f083c52284e0841f083c6968c9f0a32144c7178cfb0a5a306c75a420f954a0eec6dc820f18662f14134439f88ca366a134cc9f0a32144c26184e11c5e308c66c83451c7e2d22107c79f04d21b9c11d8a4101ca282460284330c861a8c11d803d06b22af4114863914261cec2b389cf041e312c4d78acf124a18141cf46e7994e2aaa134c23b007a329436f809d0f3a110449e887310e2265c4bf8aab01ca09a40b2855f1896257c0a88cd3137909a636f88070e762f2c4c884eb04d219f43738dac8f3b1b7c34543bb8f3a227c1dd8c9f0a32144c6768cf918362914270479d8776327c28c85130016288c6768cf887770eec2898a45143d0eee0058ced19f2288c359889f1a5a306c3ce83ba82df00cc0b782dd1b2d1e765228a1f13ae25446118a45143e38645518aa50d2e2b3455643bb9a5a2a8c5528e4d155a07546118a45143e275c4a88e190e4a094436f823b02ae08d431a8c3d156a28a43ce879b17de0eec3ad8ada9c9b34b45518e4d1a5a2a8c34b8c329c9b130c50f89d70d2e308c70c4e458986287a71fccfb19ee234a290c13b0a4138ee07b808701a538e614888b09c5f002c67d8a229c53159c3de4e1998662f1425f4dfd8f3a2ee26f3c00b144633b467c4dd988fa2f926e9c98518f90fee73e81bd037e0fea4a4ca1d0af61dc239ac2dd129119ae39a88030cd516962d28aa8929310c416b803d0c1d21e6550887912920332591caa9052238bc181474f96461d3c4894a058d122ae4502888e8fab2aa4555829506ca1f523a7caa9052a1d3a1f3c3e7155536265db862687cf0f9c6434abd88622af25cfcd89173d1c4e5558479003611bc2d9871282870a9c0a183d89b372a9404e825314d2317a6c4c6e10dc62ee2695c80f12f12ece552825318e607da1bbc8b506ed1806550895b118226444c78bc10c0213ac5e68d67126e00fc21b823b0efd18063d28d2b180a2ecc4608991131e007c00c80990419142e300850a9b07094c69c4d65928624c2653c6df194d35765508021003e189c50b4b2595560d7471f428f851e157c5924d279dea2a82588caad09d619b2411cb111d211ea631a87a880cb2324411405780ae019438747cd83a21f3266bccd71a8e2ab246cc98f13a10936748824d1ae22362691c2af1ac9269e4d389ab111d34662898a45143d0b6e16d86330a993436431888896d3) (q (ReplayFast.packedGroup 6 0xb6a5acc67d125d2c3623f8b0c9693095c26c49d78402001a0d3c1a713ad09361268e1295b732e456d4b458bc2131259ec1d514e92cde12e8b788ca73404329443595520b4419e84348b4711a44af8b788b0739dc2d142e585ca18cc2c1414b8296388230cc2090c312c361b285dd174921d67488874909b2aac456884c95bb028c3674a9f8bc2133a54bc7311b29280669b87a693ff0b5c54b45a39a02342450085a292a30a542ee88d4866b370419a46539cee2542290c6050a4112362468652936b17e423f89b4866b27fc19a4a5f917a36f2500cced1ce5278650089e113a52206440893094a72ab42fc849113691e7655689750f390ede55582950bba0eda50fc50308fe04cc2fd84f281e7024407b80f28a87126c3a08543139d27ce2b489d2933315a42ac880692a334244eb43d191520f42491c2b70d7d21e622d8e52909f0a54184484d9bd62aaa1f1c66506b20f8a41fcb9f19e920be2ac8bb6905715ec3af47ed94163b1a3eac46912ae02743f447a988fe1e2238bc6df086211046fa46fb9b8227ca327c6a514bd185660288788c031ebc23682ab09e90f3e22d83ce8b9f2aa455585dd085a1f52296cdc3109d147e21f86fa80db0d7c0364511953e2ab20dfc1bf0a21145e301831489f715ec27d42a58896184c152405f8ab2017a116c22d19bd1386554846d075210d2209c503082511464188951193d10d62198adc882704cc27841cf856a181423281ce87e332c450f4335956620bc6b88dd4860f117c2ae4303812e014c3138716847f1b7c6a24177808e08fc31a8177155630846de8aa285c702740154177847e089c1108177009a0b8c5fb8aa085c708fc31a8af1044e05dc232809d05c6122c0958aad008e2a8418382a7060605d46a64303847e2bc4113848b025605dc04e8635155a2a8c55083070526011c78183951ded0b8e11f8635155a1e7c551417782ee08fc1138af1109a2fdc550417795460b8c0bb86df12be24b2171c047047e18d45568aa108e219f434b862d1da204a42ac8c18847f05dc0238aa30606075c0e88af703a607544918aad16d22aac62b804d0dbe2614171823e809b01342a0430382ca251c11d8aa085d304a42e242e38c2a1e7c39d8c1713b61fb43f984e0847f243c550423595520cdc71c417782ee20fc5504177810205dc55588b5008e2614551823503aa346a11ac04702ee2aac04088b51546261411a836f1a3508d6550823b02ca18e40bb823501020b9455588b5008e34c46de842b086a121c2f5852c82ef242455040f1840a145c5c940cd95520cdc148830281032ab42fe8f1c808f0ad42bc847d07ea02043d780cd008e05dc70880f082ef033415a847d07ea15e43028aad0c6a07542e784a9047d011e2328047013a0cd2078c2b508fa020430285791bb2342c0bb80f1154105de5548aa11b42313a078c0f1155622d46b640f1819a0ad423e83f501021ebc2bc8b77091230d460f804318ad033615a857908fa2ddc1fa80810f5e0b8c17282d31552248c04d82e916ba2c340668aa1186a147c6b68aaa819b1194129802a811f07543d440819c2202042bc80cd11522a840788d83154635b43008aa905a6155c04788a91ada2aa41698d6712b619bc74780b7126a23f452982991aed03c65508081019a2ab4454847d1b0605dc31a895b1252040c55440cd819a360c55040cd8c0a0ad423e83f50af22ddc20984510116028c1f8857908fa181404088b51ada2aa415a86610c9e2a8458080f101991146040809508fa15e415a86610c9e2d54228846315422d1455088b51ada2aa45a6803d0efd104e55681770c6a07540b685cf05d212a459b423f955a05dc59b40f1847e2d1457f84631221023e047882b183e2cda040c095003215e423e8b770c0a0ad46858aab091219940788aab08fa181424480950af22ddc040844b124617443218559183e15342098aa1010e2f7a078c4651a4a0d7c225804d01e22a82040c095155602041af81d313312cde31a84870a992c3655684910c6a16ec0b649cb83ae07543368aa29387272c4e489c30e012c064a084330f7521ce439865c95eb13ac55a451581f21452418c831199a20a457a881c95f71e4478749d799da275c6808e7295e7161c59b4add80721f6a56dc1b919992b3e4aa893b126d256644186eb12b12b260dc8e72957b2aac1ac8bce87eb15e427a40b99e3e02e463a43ef94fe0fbc1fa8d5a950f2a945458d6e950700143e24a5f80a61dc239cc5f9056a39e206bc73901ad29762898c1a814b2ab431a80a48a7f014c29f4a4d92ae230c4964a4588d2116c4964a41852239ea266c4cd16021322517cc31018230fa510c8b50205287e7228cb91052254464f8ae49173214c73b8917193d0a3e510828e85e722e42898a2318360bca17ec7a305f912fe72284be905f37c441748759be221d244ecdf1113928266998a2e93ff34cc6ed49f59a2628ba4f9cd131bb5168e69085a293af3484735456b8ad633e2499c56b19f5002e2b5800a8a27144c67d48b98a26002a41cccd91071214e66c8cf69063291441847ef948a287a2adc55b15511fae0ab88528deb32dc681400d801a2a0a299c53315591b5e4c88afa84cf2a9405986f484c309841334529859e14a212fc6d715b507d60fa825e84f709ec56447258e4a1ff43f787ea9083261c42048738ab2) (ReplayFast.packedGroup 6 0x33b42b544ab888210c434544a79b6e2aa46e688d1159512366dc8b888917191c4874485912620cc44544679a8e01b46a6848b1ded0f1e2208f168773362c1d442f5856a20d2173c955127624c216bc021003e00643348aa0857732fc5db40ef81de2a9455681d50bfa04ec42a42098e76284c5b141e58e761b32096c2d70259065e2b381970cb906a66e686d117ed066e04a83eb1609056628f819a82ab0b9c246863d15162d3a096c03d0ace0a2c72140ef81de1cec13840ef81de2a94490849b0049048631b8b0c81df03bc4c289448203195c44584691da903be0908aa90cf20484554810101de2a840d48359086204b46538b82825b2a940908aa90e7637240f28aa1047603bc0d48431025a05640aa8209143a150c295879708da00dc30780170b850826550873b04762a940f2812d02aa056407781a90862181409d8ab509362dbc27b85490c1d0796302813b17b60c3c50e849b139d06b62538b8a83532a8408080ef154a3c8c3a18bef0e2e08ec6a38b830352181409d8bdb061e126c6fb41a982ae04b661c8b7e8243040434b80ef025a06a40908aa4835310b4550803d04761dfa090c121154208ec550803d1892064a090ca7f15da181409d8bdb06b2181453f819d061e0484241809b175a264a096c101154a03bc59b8567052a257c6d08b6d1e462a8401e823b1502184409380c9111a126c2408cb70259032643180c8820306a43988aa50c0a04ec59b81e503521cc455280ef166e284c2428aa1020206b415d41e5955227b453c88d90b16126c4c88c8917b62e5c349867d148a2a8431389b082032a8421f825d013a3c4428a860502762bbc27b8b9705761ebc332804b0eba339447f808708ce079408083b883cb0d7c03683c7132616ea0d4c1e51192232c3f38aa501de351c59b81a909362ad20d4c605178e2a8409d8aef057606a412e8aa10a2a02742368c5f036a23fc100820908ce2f520f2c73b01de2a9459b81e509362ad20f2caa1013a097418782bb03ca06a661c81a9172d0b2e2b28587101907965508627036a292c56b8a30836b2a8428a896881df2aac45a80ef15562a940da81e50cf22aa20dacaa501de2aac08a830f15421cc404e81b513da29e446c89910b163a045cb83ce836b2a9455481b50986012c413825d02762d7442e41b5955604545508aa5166e0aec025884503690796550879f03ca26bc6b941e594f23c8c2198251022a181409d8d1b0ace2a341b781d5173a31cc50e84f7095e005c03088a0836b2a9412e8aa10a2a181409d84bd08d2298c17a8b8d16b9057650e8bda81df2aac0778aa5154206d404f809b012a22d40ae41b5955622d40da415d954a181409d811514e20c3c53f815d1322263c54d87e7007e08ec0c984d514262dbc59d89f3008212d4540415d822a3c8c5528d1b0c7a057422584d50062064c11d41b595422aac0778f2314a22a94302813b166e04541878ab5036a116458b81e508e2056401884eb14e20b2c11d8c0903260f6c53f81b3056e1dfc57c85970d0107960da846901de2ad44c78991154a2aac08a8aa11e46181409d8b3703ca2aac0778f23036a2c5c2348aa5022a2a845288605027611cc53882cb04762a1c41382b114262dbc59d8aa907b601045a88699095612d42d980371501079654d888d007e08ec1288e0303ca2a845558f23150e10240344a879556112c26a8dd7194e2aa20f2c82716de079455441b581de2a94555811515423c8c0da815904760c3c5558c3f194e2aa20dac0ef156a263c4c88aa50c0a2aac08a830f154206d45528aab01de3c8c1b8836d0de906d61eb82b1036a11cc54d803f04760944701806912821d1a0dacaab15423c8c26a8ca715522a1a0aec61d06de18141588a13036a05744e74c09832630fc53f8aa907fa2d42543c23b187d03be5528aab116a04540774845813a1e7c37086e3162213ac543800114263022077c1570c0a04ec577830f116a027412e8aa119b22aa442280ef136e0f3c6c4868102a615942c38f24908b08ec0ab869514421f7c2348c391d090aee12e8515061e027430280f3108a11b46858b97056e0aea1d0c483074133c65558d430476055c63f8d4f170e358c1f3419b99ae066a096c79f0ace33c40968cd717dd33c62b38aab06b2312409648239b8637544114cdf847600f47144cd99542316c11d803d0ace049c5498b4d1d0932866168d0e98eb2a8401e8433024e0bba2efc5df032531ce39889ce966f1a8c59b4c499542209c01e861109a92f6e155850109e106d609d8aef0f1219c468587870b0e01045ed81b5036629fc6098dba987f2a84219803d0ace2a4a284c79f0a11136e4aa84da825b2aac5508c7f176e199401e843f1b9e04b45498bcf1d7a363415584a10f0d2cde59b88c911961f9c3b789cf0d4213aa59bc6a5166e130c5524b37966e11a449687690dc62bd259bc6a5166e2a9261ccbb70ad2148c2c58b968a9f345c2a78d14920b008c010822c84fb09f413f8904853f0a7c15c89049693006400d822c8f5311fc3d48b489833196423e8607027d2fde5598c2d06691b3e22086ce976711f45c18eee974b2ab43cf81a28bcf2aac70583ed0bcd2d265cb862716911b9e4a186e69727298c55281d496172aa401e843f052a243c5858db096f31b845264b7799122daa457c6b9115e2d4216dc57b0aae))) (q (q (ReplayFast.packedGroup 6 0x18e4078801505d901e65558295155a1e7c48f834d079e159c30387af1e6e01e41d643cf955a1e7c1b5856711490d366b1834c874308ec5c3435386a6205a1a1c13b04ba130c4db88fd11f20cce19986808427178c2f08c451775051655582d70f5e0a542b384d30426184c1a184d315560b5c3d78567052a084c3098431032e1e5c2f185e112d20e840418d27028a03ec07e8af2878f339407984691dfd0d7e5568093115a0d7a1b3c36717450e8660182a4872b11a4672436189ee1294266435f8126336c08a860705f50d365558295123e159c46a86748687126c4c9891f1e5d0cae08489d68637027418783ce85f7162450042ed8ab226045b0414b8296321a0a6c13b0bf611fc2ee84310e76284c4f985ed0b82226c02b814d08d2242c35f82b709e50b9e25f8ccc858f1c3451e4243892e348a113c567109d086e34c883684332594443420781262e945c941ff8cae1dbc44741ed82b609741b041ad807e2f320c8c957107622420b0c635167905261d48bf9010e101209ac34d116104c609e817308ea2a942fc87670c2e145404e8a8b0f7207cc16c828b1b4a081a097c1d109060caa077c5610685024e049847d01dd047e55482950a75024e04980ef02e22a8408f857b154a1594302813b035a25ec0978aa50aca3854049412f9552270c54c8c5a823f04bc5508aa50262047c5558aa50aca23ec0978aa1012629d40ea8a5f058d04c62b2879f026104be08f8aab012603bc31a8c210b59047e550809301de05c45528c35011e2ab40978605023e03bc552808f155a1e7c097809312ea2a8427d8130823f322c2bd84ad096e153408f86471c2a2aa2097c09301de2a945508c350436089c31786230c0a04d40778aa5044e2a8461a866901de2a940478093072a1814311862f044e086c550812f01de18e40478aad072a232c4648abb02c21bfc0bb86e71a8e089c3ce8a6b14ca1e7c5b486050436022440d819112be1ffc173872f029228120c8cd9b013a02c40a886cf1e2d04be0478aad1a8e30d40b8882f18fe1564044832b0cca04bc23682931e0612cc26085e10b8a06442258d5b054637ec0a682cc826b3a64645857b022204d450b8ed1089505264d48d5e825f04bc1e34135874212dc4e340f18c7219141768e048127024c0778088812703bc552817701e2257c0498df90d460adc4e18886825f257c5b58aab0956334c5c140938b2e1e7c5528aa1012604bc098c0ef14ea07540e98b69155629d40e8848a825f165c3d08aa10b2e03bc55280f112be2dac55584ab19a62e0c04780930da61e7c0b8882f0ab21fac56085e11a9a232c464812f14ea156418a81710a92005c22c844d0a1a356c5b88b5c825f35940974093954203bc078895f0b2e18d410d8131012604c4077857b172e2a94302821b0c722a84078895f0b2e05c45b5892d0d16351c22086971765024e55487850d2e2aa4077857b172e2a94302817101262ecc0cf8aab06be122a098caa1154a03bc2cb86350f3e2da45558c3501e21b4c31c822712be19a44968d6518222324097c73b130a142425a40f18b2e2a94128879f01de2a840788aab043204bc07785970f3e2a940788aab15421b545b4412f8caa322c672851f063503c60778aa503fe094404e8aa11e2214540a4813101de2a840a48315154a1f040478c3504a2027478885150b2e1e7c5b481ed04862aa421f829502e603c4672808707d611a46e5892c81e304bc0788581026903c655080ef0292165c55281ed062a090c5548173087e155c047879f16d230d4128809d1e2214540b8812f128e08e409a857105f60fa42f880f10bc211b4781863c82630c5409841ff8b02145a09ac557011e30d40b8854d130a191c09a812b144e19946aa8dff17c104be55482950aae09440b881d116ba191c03689851b3a31b406585e1025e07fc17d43158aaa178c22182ea84871e842cb41ed81de023c3cf8b6902e230d4128809d1e221454417855914ea08ec121866503a20f1c5c384671e06351c2f0852703da06cc6ad82fb0629149e64b803108960a8c30283da8293165c29388c90c1e232c55d8d470fe22a840778aa504a2145404e8f110c5e188c098808f0f3e2da4113821b0292165c3078aa101de2a941288515013a3c4431786230f4204c20a4caa90aae10fc14a875d0b7617940a4808f025e289c6aa414988da37446028e070a8e05242c846698656122a293caa501de165c3cf8aa104a2145404e8f110c5e188c0988227186a05c46a6863d0a4e03ba31eca451cca26c431e8627018204ac5a9463d8526143c267460f954203bc55282510a2a0274788862f0c4604c404785970f3e2da4113821b186a05c4417855906560f1c5c3829308ce351c54485e11ab6325c018844b0a8e1432233c2931a9a29141f38e6508cd04c61878605027604c4577808707d61a42245c48b155107fe06081ff131a07ca2ddc0c1179d16ce2ff8910878f395c1e3875c812703bc2cb879f16d236ac303809315421e2445a817104761564044892f088224f464a8a92812703bc2bd8b970f12165c45a85b3155224f45508747079e095c04986548b67155c1d84597954a159655681d501de18d453a8aa08a930d6400b8bc286ff0dfc503451f84ba26da27dca0b0e760ab226dc47d0c0a0aac28084fa896b1e7c3f384db13b62562257c00b1446) (ReplayFast.packedGroup 6 0x2ab43cf87f480c30d9466e404595560a4c0a540218036024c5ad801b01261fb43528aab040e00843cf8e1d0fea1e5c5d4862709b2097455240218036024c3f686a51556081c5568ba9004215ec552813b04ba03cc6f640218036024c42189571416223c3f68039040e00845568aab154a0482010c02116f2282c660884312ae223c3a287e719561d4c1c68841126a15a43628415052d00867908b6707fe220420a83d510be252c00ec59513f1006e00d847d09362ad200dc01b12422a9200dc0390042006400d801d074100860498021008a23045528bef12b62aac222812f00c21ebc3028787056e166a030caab010e014c5ef861280a7014c5554045808a00842e08353068901160228aab040e324c55580210e2e081c5568ba912d1014e0438add019d01165558aad0bba2aac0108717040e02f2010c021093611f455a40218042011423280f91c9d01165558045012623040298c7b0dc61b842758093008a2304103879f15562b0c01080611e0e2a92030c73b10e5014e01080450f3e024c4608aab040e01c417d8607155e01840294071803e171a029c0530b12347c011807904ad01862f68ae302fa05fc3ae88cf0f5e020c79484d48043011455580710042022403040219556018402280710041022604988c112ae081c55584450f3e324c2ac857b0bda25a42f28e01096d018607c8d910475008604988c112ae2aac222879f040e00843d7808915d201841038aab0126255c460844500421ebc3cf8089143a15d42c380c101261e7c0448a1d0bda1cec2334061955205141e78d7500c103062f285e30bc2247c5578c45131e26443038a6d14ce033c6448787180a24dc15b8943111e1a2432d87b6811323044ab80210f5e022405e4021803e008416b8d3a817b17b42b4873b145102265578aa50c0e2332038c09312ae2aac02288c1088a01c401c820715562ea4044801900360e82044c093040e01140448587143a23044ab8aab0bba11142f681970ad2119c5548bc90e8a01840a68aa4811323044ab8aab175211145cb896880f329fc6a9846c80e301c40f68aa480e3081c55585590bba17b2022c5d1155500e60828697020a024c103808900722304555879f1a9a2aa414a843f1e3202f423e855704d22704636808717e100e60448aab155201142bd8093020a1e7c23e85570762255c6ba803900c2247a01cc10501122aa4022857b012611f42ab83b11aea255c5558295087e095c0b88aa5007201840498aa5027601140448aa9040e155c23e825715560a5421f87f1063601e2030c76909d500e601c8aa8808b011424d8ab4808b2a9412b8aab01122aa414a843f008a34e4030858917ca006c03840618c0a0bea022caa502761cc40448aa9020a1e7c04988c10fe22aac10389570182179448f8609063a263c4c88c8915620cfc554816f15560d9c557813b052a10fc022825715520a540b58225184a184c60185b70796018406580bb1b5d011608d80f90089046e554816f15560d9c09d8257052a10fc79b813703a2271c09583cb096211b4279811b0842047209bcaab1552112c1b182b7026d03060828731154a095c10380890f3e1fc418e80c10ad228a219fc569097212a42c58360863b04140498b791aea2bd2060caab15520a5426785010182189c21f804515563cdc33a83af082e3392022c04500c2106c387431b81822c92038c30300e109a646086e106350226049810504d223044ab8aa5011202f418e86390f822aaa18ecb79125a0c6e5cf8532811309a408280931182255c23e8aa506360224496431b8af60c6a134c1050f3e1cc44f6826913a61d5c4c88c890eda2ac2082c105154a2ab431a8aad15560d742e441b983722f5a01cc0390d060c120ddc4bf0a4904de3b58bbc820b2aac24b8105154a2ab436f8a8f0126256c66e833e820b1cc424b8aab155a024c082838f155210fc0dd8137095506ee0828731092e2ab40498137154a2ab45558105071e2aa421f8731040e024c1db8d6115520a5421f85dd1086282c4ab888f199e03b40608a2f101e3c9a09bc9571e423372038caa900a6162419e8039180e03e40388979059e1bf40dd8563026e11ac22a831d1b4d04165558aad06ba04145548aad155610fc25583b7012611fc2fc83c3078a0f043c38a4b01f21eba173ce2704fa39b20ecc1b905cd041639889ed0b162ab423f8aab03b227b4398858b155a11fc55585dd172e17e463b87a900960114592810515162a920eccaa5027617ec19f81db03b20974697813f0a06189c2e18f00892f2ab455583650bba125c3198a52892f1cc4556820708fe125c21286790b9e15a45144497955a2aac1b285dd092d15c6541846c8acb141429d45279d16149a2aacdcd146630b44fa431b972e0c6a2a4ccb9105114ee6488a568a4f3244750451f9c5a390228bce2b147d14367158e408017002c51144fb9dbe286a17ccedf05f1134e76f86ee899b3b8450d44c19dc20be225fcee10ddd098e1318b94896f33d460c43c79a720f1a080cb57020112d639a8aa0896715dc2d944ad82ae337a255c951155512964578aaa892f26d455644678ab227ca22cc7291c4509ee23e892884c3098c130427784ee09ea18ac62306290d8e1b189fe837f15840df43e9869a20e21d6c7a50d6d0d36418885285db10c41bf8d1f0756265a078c12f08fa)) (q (ReplayFast.packedGroup 6 0x2660b78099033a2aac2188160813304fc5568b4302de26143368098833b04fc5568b43130a19b204cc13f155a05bc70e8a0b130a006c55282510476055c11981d31aa218c4312890916862aac2188d9f168e31fc5db87eb01322af41498c050bca178448f8d431dd22b1c4f4819d16ba0a8c0d881e9094211341c241b185460a1420c81e8833b08ec0ab813f155a00c42e281930252356c3d987b508f60e6c375416f954a1484552801b04a208ec0ab8233057606c4552801b04a208ec0ab823303a607446a8819d036605bc24d82970a62102c018877e82df006c552813f155a05bc55581571aa224245a18a8d117a22ec65942bb955200f44fe8433095a159c17741b383660caa14bc60502762bbc04a86310c4a0fe46dd83dd056e0ac4234844d08321bd459583331529067609f8aad02de2aac5288aa50c0a006c128823b02ae08cc484829702de2aac0d88aa50c0a04ec00d82510476055c11981d31aa218c43128909027e2ab45a18a8d1a8e22f445d8b2f0576264c018819314fe0fbc1558bdb07be067420c8bd882df06c4552860506b20b6c04a816f07d60f6c1ee82b708d22ec216dcaa50c0a006c128823b02ae08cc484813f155a0b6c528829705b604fc5568b430cd90a5e24d898f061e284c53f82e5052e27c2172cc7f05ca064a16dc43106b206c455286050036094411d81570466074c4848d5105b6126c18782eb154a006c0ab867b1aa10bae63f85df05cb1ebc0188b3b16b90b6e21883590c0a18c4312823b02ae19ec15d89930062177c0c982ab07ce06cc0db85e111090aee50982bb1de106c600d8aa504a208ec0ab823305ca04fc5568b43036205bc4b282db12ca2ab41ac843117062944456865911fa2ec216dcaab14a222b432c88fd176106c6552813f155a2d0c175813f155a2d0c0d18aa50c0a006c128823b02ae08cc0e981b1154a006c0ab867b1aa106c663f87af05da29441b5849b16760b6c0d842ed82ae08ec63f87af08620d6430282ed09360c3c59d82db0bbd0bb60ab823b18fe10c448f8abd13322eda175caab14a222b41b5865909360d0c47988fd14261efc25284ea85cb2aa401e89fd086612b42b382ee85b700c437a41b182ae08ec63f8aa5027609440c981b105d90a5e3a587491af21cb2134caab010e2f4c5c18bdf00d9099629d8aea84bb395c07b8469169a25fc5108c94812730440494257833e300a0b8caad0cda22d40b84093931e264404984ea8487128455e421b9556021c1f583b4842f259410d421588ba18c4285421188e2283c4c942078e5a319a102c33d15bd056e323854702b507b636e84ea82ff08545ae8b3f00662d020acc15903ae380a0bece8b1d5e2e6417c878d09a614920b9c3450a2905c64c78991041905be22d8e5682d70aac178416195560d645c1415582aa2ab2004ca6d0011056e0e88d9882ab230405b414d955a23044c28720817702ec342414b978208420a4cbc11a8905162698524827f006c3c741378bb20baa098c6d90a5d04764f3897282370fa40b341078c3e176c2e641059c922532078c2651295032e75b884a818308141dc40bd8dba24b2049c72d0d3e3b12048cd6709d5022636c8a4c810b2f0434740798bba2e3a030c93f0fee25b2029caab052a10fc0a440218b4a3cf200dc01b01260184361895b0dbe008445480790042018400d86df00a63c8a03ccaad1bc2329c24d8aa51b7a336c55486070aae19cc3c28c8d056e06844e689c90d3e041a029c48700a6024a030c085154a097403080210126006c45488431416016c72583c7155225042b380890042006c042809300b62aa40b980610a72331c552825d00f2121c3f880910f361be4098872a8123024c12e80791cc20004545809d1a7d02260ad803d176e1eb410b880f0b8232a46d8408580422a94049806100f20b943f686a509850186010857b0036024c454811500c214e45bc86e303422a9409d8d2f0bf619c409f85030c4e0f4c4d8406180422a94078405382b6166416d8aa88043006c0108f230036024c0108bab155204b401e8567154a10cc36188a904762b3425681a108e20bbc2128e0480932ab45338cda8043008407b8093003622a4024802101ee2a94048825d14961024067813b0c0a0212024c5391c962de437189410342033c552825d027617ec04240218126006c4548021155a37846de866f131e2a94024835f060e3982024c01b012600844548de1155a263c3378c8912ae166449b8aa912820124786823a8093006c04980211bc22ab44c788a90cde32244ab85390936336c3038dbd154a04ec3d784f70f0e287415b88870d4a130a010c093003600845528d610fda1a94261853916f21b8c5dc40218126006c4548115154a097409d85fb0042162412182bf1e361e9c18184d500910086049801b154a255c4548115004101162b38afa807333a4787402184ba0c3c28a846d143e2e5c15b83d3143a3bfc46b401b804211f400d802109363172010c01b012601e40108aa502c10086049808912b61b7c55580211616006c03c85dd00c200e402280391556022436f809312b6006c03c80610862014a022c3eb076500e610380391556024c00d80790bba022436f895b00c2011405e8d7d118622fc3f38b670ad2055c5db87ea817b2aac049801b00f200840aa8aa481132a946b0802080f3) (ReplayFast.packedGroup 6 0x32a0ddccd10a760d0c06581ba84d72aa425d8c7484c709b41358262842b161412a821483731fbc0dc8098869b0fc47228ada86873abc26040cb9d5e032a19fce8b12d50cf675b84cc866f3adc27d43338e1a145a198cc7914750cbe44e8a3c864f0d34469431b9cee234a14bc045052d02fe2be80be82370c9c08d42eb96a20baa0bec17d189d0926315824882df18d418d410782de2ab2038c1071559006600c807086572b243c542db85b62aa20d3c625034d04b60e88e9c8013259c004406193d6018200ac12d1551003600a800c864f076445c43219d6a0a3c2aa42618c6e12f2124c25904c108de11b8248863b3b9c1f1431b892202ea187c739005a14a2181ccc3198a24743e342ff91d223b435f42fb8752089a17cc8e911da221a17acdc708950bc64c58aac85db21f4343849e85d70bfc46f42e5853234aa16dc2dd115503a67098a7d01d10b3645e8e8e83b3076404c42cb856a115c41a40bb85a6385a059caa5026602cc05d81f28583159c3cb42bb970a059a153ced71e25018e65b804280bb018c02e42978cba1ebc2b488771c410a4e2ac847d17cd0a1670f83ed166509a64bd8f1484cb387c2f3425d8c0a02541f58dbb1bba334a128ce890de9092e5598335120a0a7c1c8865282b71fbc4188513069a234c75a83351566056c53e423d869a3422117c3170125086e3298b88825f3a5c2828a55025d07f639b81fc840f1cdc35341ff993e053a0f1cc510f92053a0d3c42f047a2e4208dc1a7122e1f2464f811a836b16940da41b782ee37ca0dac94d058106ce1f689d48363184c216842680bb01740c94171889e05c20d7ce27169239b20c5c18b002604ea0c5c457104e0bd20becaa90aae0b4c148833712dd05ce3a9890c82e310a421340eb864e0c84075416f948e38da0b5c73b13be280c4e941539702054a0b0c9050315057637a80131069056e482829f072105666e68eb5108e2fdc55981670a9e30320abc8231c25054e70d81c082931d444e9413f84a6356209dc8270de904be743850502f903ce7578264818f284c4bd89e70d5102fe6e68ca1045d02d66158e3d1702240c48340998fde1142049c16b08d9014655688c9137d012e4998c1a80372a9409f8aad0096006c4c28520803704fc556801b0476055c5cd866c803702640258aab1616006c55282510476055c09f8aad012626145058d611822014404a808707d608cc0e882691a8e23243218b83040e180c2f881e30872110c6ad80b5017e064a028c13f155a02640258aab16162a94049814d1ac2304470e8a0b130a006c128823b02ae2e6c38d823300a2351c464820718fe2edc5bf8665054e3c0c0ba80c7160a0f942f085e308c60cbc19881eb035d014600d8aa50476055c128823303a204fc5568b9b1556024c0a68c35130a012c6a680f30022014401240f3954a074409f8aad0132012c5558b0b012635846088e1d1416261411d815700da352c1f3820716e5024e02585211549012e11d8157027e2ab4049898500962e6c336404b827e024c0a68aa500362ab44c2823b02ae1c6c02580f30a8e33ca079c0251559012e00d8aa50476055c128823303a204fc5568b9b1556024c02583eb012a282c4c28b5d00da0a34640898d188e3c245d883c6809704fc556804b1552006c5558093029a243c5528c35130a055c0ad8024818f0e5c4c68f0280972aac09f8093155a38745058985154a094411d81571736031c01887bd00962614634404b98fe2dfc33287af09b60aac14982cd0a3a226c67889a70096168a063c01b02ae2a9411d871b027e2ab45cd80930c0a04bc5558c351c3a282c4c2844b00da0ac42e185470d56147463f8bb719e211b417889ab0faa226c0ff4093813208ec0ab813f155a024c45a8b9b02e209745528099027e2ab400d823b02ae2e6c336849b061e094428a8605046611b43d784ad16762aa45ae8cbb1441024e552812f0132094409f8aad1556181461a80931552243c14a843f018e263c4c881490276025404383eb1b960674106802901e504ee55280c709360c3c5558093155210fc01e82951b6212b4128880f02e611b2063caab01262aa421f8295154a094409f8aad018e025404381590435031e5558093155210fc01e82951b622a940978c35091612b409f8aad0c0a04ec40780250476255c0aa835711fa11b40ae888e81272a945558c350c0a04bc11d8093012a0fac0638149033a00c46ae40c795560fac00d823b154a09440d98095186a1814097813b0132055c09f8aad02a611640ce80310e36064c0db80c701ee1c7a049caa5155630d4302812f0476055c0b0849b061e29fc0b78aa504a218145098099027e2ab40498655061505be63f81930f5e00c42084161827e2ab4552813b0476055c0d88aa50c0a2aac09d823b02ae04fc4ab815502c2116447e803118fe064c3d78a8514fe0a4c1558bdb059a28740b741b188b231fc4158024818f2aac1f5823b04d21dfc0638a171a8e110c05089bd04c6092c5ea419d889601b46df4153955a19fc220837e82932a94302813b09362bbc187813f155a26444c7897b0132094433f8149088206d404e879702a62e5c78882ca82df226c44741618132006c11d8157154a094409f8aad0a7a19dc460871b072e04ec555867f08820dfc561823303a6068c5ae8993051a388422c8c7f0f5d)))) (q (q (ReplayFast.packedGroup 6 0x198c363412f89c634ea052c16504762a9469680110ba236dc5548e47003632c46198bc504a61b541f8834d041e08cc676862f0c46075c0e981d118360a3c23e8eb513ea0294129835107ea04442328c58814b37344688383108e382c61184e315662fcc08d81611a022e240d9832b065e17cc14d8e971552068c58e8e870416334462881b5025d01c607c80f70cb90196506851d0476177412981db1696199c2df862b0c3e1d042a1828d1c4226540938179142e143c313405f813232c461783c0805f255c49e88a91269004600d802f00222aa4552806500e22d7c0bb80a502ca3874013823b04a6027450c879f186a0dfc706873b17ea0404079847504ee1c2c094805f0b8a063c48982fd00da1a144c680df0cca317c3fd885f1e2d040661a84710d1a00fc4378cff1df624bc78b844b054605d2079c09d1432319433e8b59148a217c08040a594321b7c351866b0d1630446658be310c2097a038caad03aa023c6f18cac8023006c6588071186600bc5548aa500ca094c05280111c1a327c57283651d0e34b45e283f1011e33b41078e47069a306c75a8bfb03ae0e8c70584a7050a17cc31783ed1c3e23446db838d0d663734519884706620a0c18a8d0102c2389c61580f304ca1694611807999620edc0f14011986a2ab403c80110b7d02960e78aa480df30d403c8465013a094c1bf823b014a37cc6e987410e6e19f411980b716ba181c03740a584a630d4244816880f3253c556407180e22ab40178aa51552006c1bf819b033a2a94017837f155201c45568e0d133230d403c823b08ea1cdc3d1870b04e60ba462b4079805e2aa40388aad1c1a2a9461a80a50cfa1eec60880790419067677283450d46257c608883d112e22546d189e910ca2f2c1c7419b86ca2ab203cca0d00f1029623883b9179501e6351895f13f620f41d04071805e2a94554808f06fe2434403873700f20d74552808f155200bc1bf890d0e6e31f44348b27100e15a43a085fd03360d941ae85dd07ce08ec2fe81d5186a1fe44f1876300e2004401885c50c5616fc0c98c4b0946091c23681c717a101e67728345107a217c5e08df480cb00bc5548bbf0e7e0194554802f141a14740478aa4805f3a5c55283ed1c3e36dc5548e47003632c468084af005e01e40e78aa480f337344688a130cf2327c2e8826903720094418881d1d0e263c4c88c1b0a0a308c44f8a3300f21a8c4af8c110c9a1abc2cf407998662f1403c823d03b2211c1988283028a17cc14284a710ea382c5c48ecb1a5a214202ec05d1b2100be5528605186a2aa4052823b011e00bc00d8aa9154a02941e7808f02ca08ec65881b911a237342578d010c0a3a5c1f68e1f1b6e391c1de8ee5068a0ebc1e282b71132226c7058c9f193220c440e89ef113e28cc6f7847d0ab2342c0ce812d18220f1411d89e512f6368c4648bd30bea0d0c049419d9d0e0a0c6768b1f19c6129c14285f319a204bc6158e271cda2e244288d2d0e761b7c40184e304ba1ebc548402f84a602747888dc707a211f4649802f004e138c0a8819d0062357450b80931dd62094669402f88fa0c5404e825302ca181461a8ba717f618bc2a385350b861bd401788db03c223fc30043d1942627944bd8a4f1c2a1b5c3c98bfb0e7e075c72843cf808e2a9203cc0250936094c1348679047630d45d48a3709c60f3c2ee835d0c0a3a24158828d1d662d346858079073a2c921e7c6f5196e16fc0188efb0ad207921e5c23b197a049c24d83cb13250d0e3028c35012a021c1f58bdf033907b601281ed06850296556849101490f2e4cc85c4870317842f18381071228aa1e2c727182235221e1cc3307e232c45f983c1847a2f7473443b9807e33fc62b43b7978a1e2a1dac93d07a10d7e736835f04990ece16f82d916ba2fea1d8cc1108c21c8c71242a792be0a9a1d7c8b51cfd0e8e55688b51b6505a65fd81d102d10e8642c889087372f046bf4383927a19fa1a8c2af02d1080e5528253013a07c2006c383074600320fec09516a903ce29380f282032b640804065955a01940fe416199da340458f8dcd154a2a8c4288b8902c1054e75a815282c339b46708351053e080c0b0439795b21dda1c9ca6b0e390e3e76c8aad130a35ac40a865f0ded07f65568985149e07f415dcaad1ad639420b0c1571cda058462840bf99da02fc551415992ba12f20a9c1a90576056205fcc2b02a602fa005c56b00150e36499800a837306e4499434d869a24ca0fcc5f303f109b614a85671bbe29ea0fcc29b04d9061e2f98186809b094c02641878a76149c0c340c1818207e219fca550be60cfa1c2c2830be6051219fccd1030f0cf406584bf0a4903ce19f850501e505ee0bd81870ced0dfe24d8985155a07546564365930a0092166c2cd15590936296824c8437086c7364361829e055a0a2ccd10a76051205fce1f185638f47198e351c36241c48a8393017d077e04e853f161e15020eec1dd03be14a205ace0902ae389c28685f3066e0d9414e80b4866f149c2b2833d06c214920abcdcd02ad051619b80cb02890d967048aab18562cd405acdcd01690d8625f850501950d7e482829f0dd10d5e12d88030e290d4e58a84e483b31fbc0ec8513183634042d0823d0b061f24671432f87da0cba1a1ccef146e00920ddc2830be606ea136c5d714b60cf429284bf0a0a) (q (ReplayFast.packedGroup 6 0x28240d4833305061d040088a2914262a9400586790ea236e40d280b50d4a314438c80f9041502fe64f807902ae39bc2828e27014202fc0c3404d954a17f40ea804d0c2e0e7a085cbc507d1032e55681d50bfa09d41ba8762818b0ed455540ad9c8e0b1c4ea8283067d028670f8e0915562ccc28681af1ce100465568487002101fe6198bc50fa100465568635154a0754310837306ea307c129822a801b04a46c3400b801600440068aab155201fc0058aa502ee2a9400580110f3e003455588b514a22aa449e801b1e4635ec4978469107e1f4c3ec87df013a094c6728d9319362b6423e86050f5e01f450e8949027a13cc18989b880ff1a5437186e115e901f63d7847d0ebe01f427a4011954a0044096807f001600345558f23155a17ec23f81d51b06094c232809d009a364c2ae8f1102da290c07d81690c3e175447a407784a611943138c58802301fc5568aa503aa006c00580110e762aa40068aab127a2c9c4a28cc716ce261c4c4849b1d86268425e856909ba08ec66b88b706ee11a411482210bfa0e7c03b80ad0b96200c12f869d0bca00fc4358629032607242fb8811101101fe5568aa503aa002c5548011001a38245558db71c8e006c6588dcd11a228d41048f2303ca2ad433c8e1f1d0e30cc2b4849b193e17f404e825307e20d34572823b1e220e340108e970a0a019466b837705aa306c315861f0452175444f83031466160c25383330506295419e8525097e032c66885f316662df41fd81270266140c06286f280cb3c8c129809d0936284c39d893d126a24bc2348c9b0fb2364c56c8ce50f5e1dc409e832909e6322415b82ab1042121458c8a9c80433c8c51a8ab5127a331c66a8f171b35004655686d51549002e0068aab00162ab445a8aa5002234b4554801b00ca0034555800b155a22d45528aa9127a1eec49a846904a602746c98c9b19ca0084302847d0f5e083c29a875f00fa13e2032cec3020635b42348d93178a094c04e80f901ee0fdc032807f155a37cc1d1874104dd01fe30287af00fd01966db8cb115562ab445a8aa91ada30cc1f8838d0d660d341348e871c3e38247238dcd11a219e41b28a331846327c74b83271d6a129c1998283028a17cc5998e1b1ce2070413f8a7d00c901fe15a80250e06126c27c407194260c2a010c00d00162aac55282530746075c5fd400b954a00440068aab1552028400588b5144235b4234809d04a609a42fe80251426126c11d81830cce16f42d787410a561e4462f400b954a004403f8cd706aa006c0068aab1a5a004455280a100fe17f40ea8cd70ec618ac30f8db7196222cc45b84e51552284c6678ced00161acc2e585d50bca28547438a2913d219e464f8cb311a2391c6e68a33004232cc0068aab09ca2a9400885fd03aa05cc4c4839b1b3611a44cf8f2a80433a5c282802107361a8c1de8ccb1dca0ca418c83410ee2154c40588011092196c2c98641103d00866e68d01003632c4676856b1c3e38246db8c331b360fc4572845318362c7c0b083031d6a21447138e73094e01c428f83330a9e07e4628802080ff2aa45528011001a2aac49e81030f7611a404e825300fe17f40ea8a130476060c333815f02c6150c52186170bca169c62f83dd056e0cb43f08b190e2502865528635041d01c6704833500ca0ccc0dd40659c120cd45c48e0915562ccc28682e70f310046554800d005e2aaa006c06500222aa42e8800d0f3e230403880110ba20034460802712ae24b2038c16b0e760bc403886e30dc22bd2038c92d1342250c58d864880cb004455485d1001a3294460823b0bba11fc55286d504a6076c1348ba9025e388414686f50062285c038856903c90036008800d029a003455480a100ca2a92050c6d51549003669680110ba2230455480a1001a028455480110ba22304552817519461eec36c8091100e217c0c8400d801a328c4ad80bd0f761b64275880710be0642006cbc51866006c5548db70022174474b82690a0a2a9411d8cb101320e3435989331d0e391c61184e30366006c6588c2317e608ec2718c331c8a2aa46db80110ba209a45528253178a02646c187af1a0229741e18eb510a200345e2852d0cf2327c6768078801b042c705893d0d2a06d40eb87a50cee1d040b1810d0a46264c041800d01362e844cb8387071605e4262410d8476138c0ce823b09c61ebc09684eb057a0a5c2f085e307162eec5d18d1101fa03ec65b810d033506764e78605033906d6271866d0c0a126c0b48cbd1a3e16142b9821282170cd437d8cb101320e3435989f504d214147438e971c8e0cbc0528283120a09f40a281c1080617cc08589d5093609341df81fe8367373458e88d1070619e4519820b1c16327c1938eb5094e211c0528b8902ce340402f419d943a05a20cdc8f509e902961978e6d014906463518a13032232ca0bac2690bba11fc5d4823b1182094c0ed85bf051a3884097c50309c604bc1ca87ae82d332f43d3410b8a0a3a5c19a82c7050605142f989d51cda181465e822c814b06cc1c240a1802217444608aa9154a08ec0b280a5041e18d431786230f762f4c05080a391821eec65186d9068a02441a9885f0e0102864a1893b0af21a8c2ac847d19461b6446083c5142602442fa80b70c0e299c65e87a7140e0284051810b021204441318ab707ea26b424e83110dee) (ReplayFast.packedGroup 6 0x23e449a40d7812209142b3812d052a247c51283a90612184416740b58e0a2c2a041c95b1852020a048c49b0f2a18441d482cf0611020e46087bb01220eea03cc011001610fc11d803d0efe159c14a814d11820b4c2bc8315052611f40b282050c5e020c0b48a4f0c0e2ff2028ca13182202444e74019954a006c008801d04a601445e28cb118462fcc61981b90132255c460892d0cfe284c6e6800b087e053474b8d2d1c8e0a54282823b007a1b6c00c84e30ace183467687af18360c8408d8eb50da201e45098729018e28a466786850eaa1d64452817b0f6501e664f80a31d0e01e450987a50cee307427585431a521e540644079816a126c2a1866d1df63404705890500f102d67438dcd196206e404c8c1b1d6a1b4419080450f2a0eac1168e0b1a0201e2052c23b09c6065a03cc1a900f239bc05240a3834625ec60e867680a32a9400580f50022028c0058a1300a2310479640a3803600440058a13029a0074317805115e214d423e831504a6310461a80f901ae112c11c80b480a3155c007811f0d4a041200ec67f1426359c0048ee501121a8c6088ccb014620ec27583d51cce35ac380805106d610542008883129615bc00e410592ae343433f40f9813a3c4207acc351882307a028c8c10a7a01442888983178103ae5988a9f188500fe5528253186a02746e38646806b30444af86a3006a0a9c32b8ed7053a18fc5e083b1007e0c1206bcb5d1d35014e0c682d3051225fa00fc03d087e020c113801f010e014c08480d281070a5411383a9024e06540de80df168a2fe2009c55f052a30ec21f823b007a38ec16f82d900da004c2718dc480db0b7c21f8e3b0c8e020c06980f900da3742065c2530765021653d82271136332a034c09d0c0a2092030c03d0c8e01a442b403592be00d476b87228073026c399403592be1a8c3768a190e122f8c44380850de100a655582b905021e6414f8e091666275470f8e6d018a1232008c5d100222aac7918a13155a11fc01c80110f36002c01e823b155600a445480cb0e76285455a8e4b0a720c6422087d31e1a2d043bf8035008900e60058567155a11fc01e823b155600a445480cb154a094c030801b00221cec50a8ab51c96255c29c8e6110760e942208a770fa61f741e38f0d12fe2d043d780451c0e179414882c306fa189c1bd82bf102500a60658aa504a62ab42fd801b00221cec0ea8aab001602747888a13142a079455a8ccf0ad202b401c84750652035c014801b154a004406581e515561cec1298a13156a00e4194875101ad00a611d803d0052064c62589470392072c0e2862b156e33a459581851e1e304c30c40d78ef21ddc3ec86a50b4612f201ccaa5013a032c1298aad0bf6006c008873b03aa2aac005847f142628540f28ab50ad203ac0cf823b007a00a40c98c4b128e26ec31580f5013a094c4dd847f1e22322406b83a7039607141e3803881eb12f42348c5518be16ac78740eb8022006c0658aad154a0794509809d0bf61cec0ea8aab0ea2035c25e885508d204f41cb40d783aa1f643bc813d1349032e55286d5155902d659581390d010186555801100c21cec06580b480c3032c5568aa5155600440058021154a2ab42fd801b03aa094c04e8ec901962834008873b1556018436588550f9a3c8455a89e109da12f40ac899d133611a44a9877b0d5a23943e5891881972ab436a8aa480532ab40ea82290399008601e873b03aa3c8c79080b501da12f412984690b46067c2fe809d05c631540108a691b3611b430b8029164502d67908538800b094c00d811d0fe2283439d81d50bfa027476480050dbe305c06b8dfc800b094c232809d01ea17f40ea81f714d226946c1804d1a6a077c23680a70c9e1e043be8005028628e43eb846f0f8a132435e85e5167d02b622385630c3e04da044c08906a501fe085816680bf0b3c17d40118ba20042017c02d03b90046556802f00222a94129823b0cce1d0450a402f9a0234b400d8cb10196327c28c881d0a9200bc4288ced163d00be00d8aad00222aac02f802f142608ec4548aa503aa094c5ff86670e82273c05a813d065218ec1068001196d00be00880cb04762ab455281d517fe2aac02f800b007a22a44ab8935088225fc07e801b1426094c3338741199e00bc0b1861f0c5634b464f8519196220742a482f31266306c75a8a090ace067c7438d011c1217f404e8a4314d21754177830301d601fa054c22b015207c203fcbc5186623747238cb11b9a06a4509802f058e36e46118283171201fc0a7835f13aa02b42f98843066e0f1c615822d020902b674b85050159032e11d8aad154a17f402f81d5155600444d28253013a29a409e866703ee057c0b18617001600f411d8aad0bfa006c39488a91426255c5148d0708fe24d43ac87550b9611042f2877f16823c342b887b0817f2ab42fe81d50ec60dcc065405f8476017c00d8aad154a075455589a504a62ffc09e86670e8202d64af89d90dca098202fc01b18660fc45e28d011a5a32c46118bf300be214411d8d2d003630cc1f88e4505e632c41a68c1b1d6a28246118aad154a07544d2813d013a094c5e285fd1c3e3a1c6808e091556004472386670e8202a40268dcd0352284c199828302c6185c6cd8ced08d21e2c34d80bf1d0e391c7048d2d003630cc1f88e4505e632c41a68c1b1d6a))) (q (q (ReplayFast.packedGroup 6 0x141c2368b6305522b4a015c0ad08fe3c344bf877f01f603f402285af0b5217542da871511ea09643d38ce917f206fa014c13318de13cc06f8188803b00440098019003a002c23f8029116a00ac7528567007a08ec2fc8aa503aa060c129809d14d216f42d78c5f169a3c343bf8f0e8057004400c801308fe002c33f8441047600f4786877f005601142d78183154900ae50a874111ed00a6009847f0016004400c8aab0bba00a40058aab0026177423f80110032284c33f802b12f60292015caab052a177421f847f168e201c4e7856710e21d0411d803d09a236c474680e71d0500a675280a4803b30440f6808900a10066009863503062a92009c0190022002c009823b005a00a400e8985141a00ac0378aa480572aac1d18aa503ae273c1298060803b00a4009801d0032004401588b50096126c038805f154901c6005801d0026012c24d8567007a016c55240618e8208ca02fc4650aba02746c18b550c0a32f40b4846d00e2303a02dc4650aba094c04e8d931b06181465e81690c4e06ac066404b80220064014802480572aac0e78aa48053002c009801100562614506802900be2aaa015c047154900a60b282d3007a08ec21f8b0b044e38ec5da80b90751004e00d8cb1003a30cc5e280191c3e0044696800b022e391c6e6823b00520044009805f130a004c008801d116a012c081846900562a92025c01d0026004445a8061001500a67528365004a3a1c24d807914a2308c5f98083009636e446887051466327c6198bc519620d341938eb51c122fcc6e683f11c8e34041e1885103520ccc141805b0be62ccc28680291c36389c1c88360809738247528e8706ca3734658834d07e2387c03f8ea51d0e0d946e6891706363ad42aa804a80ff327c1938eb50aaa211c0ad83330506016c2f98b330a1a38cc71a8b811c36389c48d81c1022603a203cc02509360d947528e870ace00f46e68cb1069a0fc45e28e1f1c8e2aac705843f07da38ec3cb8ced045a306c1908eb51bde0a0c02d85f3050a06a455988471b721c1464f8c2300fe07d2025c8471c12387c658804b0ca6092c13e8b890666028403c40838db6138c1d5819680ff1f2403f402b84a602741078d930056339429a807c80c311f42b3803d04762a94129809d0196083c302853504ce0bbc5a68ce5005601f46c9405f8cda075c5308aa480272aac005803d087e08ec00c8013033e059405c806d044e38ec3f28067033232bc01ac00b188211f421f803d189a08ec71d81650022285c308844b193a036c06e80d507a212cc4de83810089004e0058011018e2aac21f823b007a38ec14a8567142611f461d8c41006a004c5554035989a089c44d861102a21b6c7868dc5008a003c48083890b62320a00ec019002200d402f801c8097387c0258eb5108e2acc199806100f30a0c2f9805a80c3387c599850d1702386c71381c10435017e45a866f004a263c106401d806a0074008800b155610fc11d803d161609a4030849b0582017c01a801d155619e4585405f833e3b4c308805e80c300d400880190049016e74b8505028900d6005801d0022006c169855700c222d46b687bb046a2c0449f8939047600f40b28ae105322a4c02d8aa5008e00d469e875b179501860058557003a2aac21f8061154a1ca400e8aab09120c540058295087e155c1698011186a011c60f8e0d130a1bb42c88551023e2c243a7833918ae2d745e5812b0cfa05f405b8087080a02543038aff03ee02a4100862f0ab501866c3823b007a0594093805280b726140238aa4806b1ca445a866f14a21ad415d8aa51366011c4d189a90726041c364401d8032004400583bd1dca284c4af8c11199600d477282b7002230444af800b1b42155c00e8a51116a19bc1d7839b017a263c76b8b110d6a075c3038aa508fa342c11d803d02ca215c2a382ee803b0044005805b15560074552405b9556284c6d0819f047600f40b280850a8e018201ac59f06ca0094433898f13220e6c5e085531262212420a83d501e100760058557003600441e2811f186a244c14a8ee5056e368407a8c410c0a00745ae844b048e11d40918139045600d429a84ee803b002c2ab801b00220f1408f8c351226031c18a82951426332c77282b71b4231043028b5d089611d40918139006a13bc29b813501d500660088019093601e45528253003a360c005823b029a2a9433f84411e1a1ebc15a8605013a1c0c27c401980322aac552825300b608ec4e58c1d046501e600880190476002c01e805b155600744608b0112fe1dfc03c872900a101e604184990e82014202dc01d0016159c01e823b002200645558aa5118229440a6805b08fa0b4c46083af1602181465e82ee80b7360c530807903ae182200ec14d0a0a002c01e823b002200645558d01154a23745288e091d2e230469681171c8e006c6588dcd003a19fc29e805b186602642208c231b722f14129804b16822fcc1e18eb510a2054c2aa8b89058e02442208aab00b6255c2b3803d04760ecc41682ef05d6397c18f409181463a1c14181450be627541af8ced065501e623e8579197a05a42ae8469169a040c0be4019954a002c14a8019087e004411d803d025a2c2c2b3877f00f2091406b801100322c2c0058079048a10fc11d803d0efe159c096829503ae094c1198741012223040aa89d110e2) (ReplayFast.packedGroup 6 0x1eaa00cc01b00661cec5098aad08ce009c1128aa503a2074c0028019004200d43e08aab14a2181445a845b013a24f456c8c2708e21f8c0d086b916a20c343b982991876189c2368abf08ee3a5440189b8806b006c0028aad154a00cc39d80190042009c0e881d3044a075c509803513021cec5098467047610c40d3847d0f2e15342b6857705ae138c2f6846d07021784581817104820a9201acaab001a29444568cdb1a36271401a8aad009222b452889630e76284c3e787fd0fb20df435c81a11a521a84274868910c225b201ac34b0d42068425286b911e20df43e9857e80332ab4552802703a200140e98981121e2aac5288aa90066089411d8433007a318c39d8a1308ce2bdc0eb860514e6027433687ab09360062019caa5004e07440e98005043a00cc5528005004e2ab450981d7006a00143e08aa4806b2aac52888ad0cb2116c04e88fd11f22b6444340338a62116c1284027954a08ec0028027007600cc00d8afd154a284c73a813d006900ee4a3845b02be058c29886051b3500d6129885c80672c4c552402b939e26442a24027800a006c57e8aa5155a08ec0138bff128e094c0b2802b155200cc55287c1000900ce5558a51115a01244ee802d005e1a944be402f94260d2c707402d955629440f289e913be2ad44c7896314261ff47798689094a34a475d402b800a2bf45098aad154a08ec5ff8467128e057c0b2803d005600f40028433155a2a94509823b08e60d9c04b8aab14a222b45a08cdb0342181c69486a101620be416188e105320322015c51b180600541458ab500b2150c0f28991113621b44388d2915ea1a9c35d830d12ae248c1b1402780362bf45528aad142608ec351896506ae0d2c013801b000a2bf450986a306ae1dc409e8aa5047610cc01584d7128e094c06c80e502be058c0f8860719b62aac25a81b080572c4c552402795522ce410c8b5710762c4c3cf894702ca2ad40f28991135e219417b8925153500864bd8a131c2a083c40c401f802e314a00eccbd15520b4421a816909c228747668234802707543254011800a2aa421989cf002e04c44c881ad0fb5003e5098729004a0ef47728ccb13a6263c4c885450eca0b143a6800e8017002c556400f875a2f32006cb1d155624f4426400b8f3e30f44d78d1a800b004400780130f3e002c552801d15560e8c00f802100260044007801f003a2aac55289610f3e0e8c0068697009a123c002401f8026004400e8aab001e1e7c55286d5074500760098011001e2d7c005843f001a0074005800d05a610fc00780111c1a0a54570401d847600f42af81650172014a006c0130e76003c00882710f3e2a9400686d507450036552800f00261cec0088271001603b4006879f155600745558aa5001e004c39d801104e2023c009873b0022003c4c2870113d6283454b8aab00160a547068e3104e203b4006879f0cbe007c630867d158a1c9435088050ef62ae449883d51111007e555811f154a30d4489843f130a2a9c6a68bf1098e021c00f8c6d0186151c2a582d91e69007e21f8557154a313408f82d90c8e2d740538202803b1cec1388c35004e059401e823b087e03b44c28701033e191c626810101e5003600780130022002c376800d0c59003e00585670026004400e88b5022a00b411d803d001e007c552802b00be016a016c01d005a110400888b51c9500b65528013001e08ec005803d003a2d0400888b5022a29443028cbd047e360c1d48f0d132e1e9c3d7846d160e0a445208db1073a0152015c01d1e46004a00fc8b502de15e4169847d1a36347467e8607088224f43bf803b02d22a9200ec00b155610fc007803d0476007c0078aab003a02d200fc19f0ace3b4c30882cf0b860d6c113401d8016003c16981650abe2aac009873b04760044585827b062a18bc00f897b14260ab2007c0130e76002c01e823b00221e7c2b3800f14a222d4791802b156a28a44c789911d0229bc6448d85097a2dd45a0877f132e25fc6ab8469007a08ec5528253013a09e40168225003a32da016c03d19d6312c14888251b6100ae008800f116a004c3cf847d02ca294400d800b0ace00f411d8aa50daa094c30285ad0b3a33f403284410efe25fc786807d013a14dc17780b900331fc400c400f80261cec509800b155610fc01e823b1c760044015800b1556003c0cf8013087e00f411d8e3b0022159c0b2802708fa1f94625853d00da243c1138e150332019c65787af186200d2015cab516c6333c4c78991058229bc50b86db09c6054405286270712024c21e85e1068e2f1c2ff8c44801f002c14a843f00261cec509803d00221e7c063800f156a27c45148ccf131e26446d8875b058232247128ac509d62a9412d80690ed100760358d9a803300f45a08f0d0efe2cfc3d98783025221ea007c011018e11f40058557154a02743028a1304a610fc14a803f003202cc019800f023e0c24352889b104a222200ccaa5013a30d462082f48027004c0088019154a075411d8a0d130a1b544e7874104a608ca00cc0130022002c00e802b088e10ec0168249005e004401680191d4900be1878567005e057c0928c01046e16bc249402d802200ac220867e8057002c01e823b003a004c008802b001600f411d801d0032004c0088aa503aa17ec12981830cce18ac30f85b91e1a25fc3bf874101c2)) (q (ReplayFast.packedGroup 6 0x7400080050c6e000c11d800b056a1814006849b1a16007a00acd8317d2094c00a85670fb608d400c8b5d0dea0cec099809715a23c940fd400d8c0a00140018457056a2aa401e843305a21f6c19d8567000218dc556801d14a208ec5a08b0b05d618c43128a8d19ce075c479818b02c62f641198317048e104c1f981fd0031000e554803d047600142198001154a00343028003157e116c04e80290ace00ac3f4841f028100ae07b862719d6088c534402980060014552825304762aa4219801d007a2d040008637155a294445685670059000e0068aa9007a08ec00280010866159c00180290e82312c015847304ae0bba015c73f0c6e2ab431c84eb004900a60028aa51552159c00a800d047600a423982570dea3aac1358c36805300140008637155a18e443f8003154a181455484eb08e204ec04d80119dca0adc0714003803a001400086370c72004400e8001000a18dc55688ad154a000c55485670d4618140068a13007a08ec52884330936003c239837103a602345ab84eb0f7e0adc477802905ca0b0a008c2cd06a621fa007caa90ace001400a803d047610cc12b8cb702822a4a006caa514262aa401e801d000a10cc00a8011003a2a94006800e802300ac55f845b0022027456c8627052236c41a48b56800730d4001400d80361a8c0008aa9000a18dc556823b14a218e4456800b001a196447e859a801b284c3948aa503ae009c23889d3001a04ec3a8825b00720694119402d94262aa401e8433083a1094672890f060205041758057114e0c7c236402b800a116c1298ce5013a2afc3028aa9104e10cc0088dc70e22189c16e8c0b0556051a013c7a509d621fa008c09d04a6181400280010c6e2ab4528843314d21e0c0eb817e801f181400d8001000a18e431b8aad14261ca4554800f08461074772802508f20adc4c783451b1e038c407809f00210076555800500021094487401786ce1bd2006c72902921dd2001caa905b604ea000c0030e7600340028001154a06dc0404001954a0074555800103aa005c23f8376802f007455580010006003411d8005057e007c00b86df12be296200bc1d504a6005a00fcaa900f6006200ec00d000a000400e8b29099500760028c530019005e30e8be90476093c0af837908be0c1c6c182bf0bf6085423f87a708da17ac2b9858f012e0c9419182a08007000400181d51549000e5528005047608c442b816313ee2bf4000800d017e2b9c12a836f002e34c46f9842b0c3a000c5ce8af90baa33a447a81c301dd000e215861d03aa17ec23f8af90ba623d40b484f9011a0abc37a4001954a00140068457056a04b40008be9079100065568005001a007c555801d00021e7c52888c119b60dac33788f9131e2dda000c005001a000c23c8aad003e2aac00e802b004e087411d871b02be22d433782cb00023b02015c21d04761c6c0af8531003e2aac6c1830718d62ffc23682e1050e398c24d89ca804f2ab4002800d1182007c009801d800a0034001847904762aa4219803d05a21f6c3bf83a880332aa4219803d05a236d2009caab003a19bc0a54003954a2ab400c8aab116a00ac0018013003200340968aad1556346c4c7849b1b7a011c3378d1d0f3e1cec528800502d6009c02f8c8908e2142452c8c17159e068422487f30d722ae42038b50805700645558aad116a00140018d5102be08743a0820f155a004c00c800d004f14c422b8aab14a2005c6f982b50c0a0b2c6c783e109021f0c3f08d0b054231c2001caad1182004c00c8aab14a20314337801d0006322439d8d1d14b213fc47484a50341000e556801300322aac52880c5000605340068005118219bc00e814b1b061ebc129845f1c2224f411d801b1aa21d045ff8c6b03ae0abc24082f11b5618145bd84f5135a29b40f58a1d114636a44e986a50c9e277c4f4877707320b24324861a803b2aac49e8aad14a217a44c7882102aa23b45244019801a007c0024013954a2aa401e800508662ab4006823b00261cec00c8d4704da2aac68d8d1d1b7a126c30380bb0efe0072009c0051aa208740af853100250066006800515520b442198d30802700140068aa905a210cc698400d800a00641b780050036009c39d80191426116c006801308f236040158aa48027001411d80190026093c552402b813a17f41298c5e80272a940138165156a00145098543044a058c0af800d0e76116c00c87c1013a005c2fe8d41165a05b456c8977056e323c516888b15521f84328400d804e001400c823b001a11e4552824f0daa004a006c005003208ec006824f154900360138a1302be058c1128543154a001422d80190f82005c0b68977001a2aa2009c73b142608ec2a189d30ad200ac0908aab0b32238c3718af5002500ae5548433007a005c1774027954a060c00c4021924e24ac5f5867c80332ab400d8a1304760014552802703ae074c0e880330e76119c00c80210d622ad44e9898f132200b430287c11556294422d809d15b2309c23880310b8a2bd460a86bb02522d443d9858d0ec21f3c445834f0ee20f34015402d803600cc556801900421cec0028aa5004e2bdc0168aa50f820012016caab14a222b402489dd005a00bc35286a310f1008600c80330e76284c5568467004e089455281d7047600145548433007a27f453d8141155629445a089d31aae) (ReplayFast.packedGroup 6 0x2a8c5508005000218dc5568003130a18e40128005000218dc5568003130a18e439088c5118e32d2001c005000218dc55686390006002415a8457001e08ec0088007143a003424d8481059a3ae400588bb008226642518aa50b8a0572006caa5002a00040028009025a00640028009002a000431b801108ae0ad45568017000a002400a8307000218dc0018011001a004a00bc3df116a003c01b8009000e15cc0068005000218dc55680110476000c31886250c72010414c80ff07e6043c4bf80d1086e103200acaa5000a0024096801517d214c200ac001000a18dc31c80110c0a002415a8d0b001e04b40038a1d08ae2ab400b8005000218943188009056a115c00385730c6e000c00886051a1600540068012802f363c1ef846d181e046445e88bb175e11c475d4015957e02743138ad51889004e55688ad0025002e55682cd1d72002c47e85e880172ab44e780b70e7e081a003c015154a000400286370c72000c0088009056a19840058aad0c0a04b427a84ef002e001400086250c6218dc0018011022213f40048037001a2ab4528823b115a25fc068840b08562be460281c315fe2d4400381e709cd005e00c83070c0a08ec22b82b507ae07ac0f78a13002e263c4c88ec08033107c1b6837100c614c200bcab500c2273a005c00b002b001400086370022126c0018483164212040068aad14a2003c11d800908ae0ad44cc80170816351c1b88531022a2a3405b8cb700622a940eb86071682005411984f116a207bc3b98a92802f126c4cc8aa50002001431b80030022120c590848109360034007823b0012115c15a8aad0c0a13c409e801505960f5c23881630b8a07ac0f7812904661e7c30586c0802b126c5568a51115a0dac05b88f311fa2d442f48c05042235aa005c00900162a9415a860517ca13d46858076801700040028637155a005400b840b1a8e0db41b8800b1549005e002801500120ad422b80171549002e00080050c6e000c008800d155a294411d800908ae0ad430286f502d200c40058180802f18146858bec802b0004002823b00120ad43188625154a181409684f51a161e9c0888017002a102c79f8530802f004400280010c6e2a9455688ad0cde000c0068a5104760b3405b88f311f223f45a885e9180a185423080cf141e1cf4238869d0816103c14c82b30de900560088005000218dc5528095155a22b4001800d14a208ec0048457056a25c475384a516a2022c2758615141e11c439e87070de900360028009001a2a92008c00515560d6421880091706004400b8011143a00145558359086200245c18495001e137c2a18aa5186a1bd41e583230029005e5528495056a181461a86f51a160c8c65b801597b2010c1174011800a002400780110936266400a8aa4802300145558359086200245c18011154900565558495086208ec15a8605186a1bd42098323196e1714021824280231254302812d186a1bd40b48b6500c5003e0018005000218e4382400d892a2fa400b4009800a000431b8aad0012003439f87370cf900360018005000218e431b8aad142600244e789d313220082004c005000218e40018705047618c43128aa5025a003c302800900221d0439d800d001200040028637001e19bc5568639002a000a006cabf04a6027422d81110466075c0e98a8d184e126c018800d032602bc31340159d82263c012401180122a943028003000a000431c8a130e0a333c2338011000a000431b8aad0c72003c337887f131e3b040014011827e2afc129809d08b603dc3d7800d08da049c53480af0446063a006c60505560f6460784f4801300140008637155a003c5288aa5000618e438286310c4a284400487410e7e13946b586b90cb223cc47e8b510b36007407b8abe8013000c0078005000218dc5568a1100362c745288aa50c72284c76d8ccf13a6119c0048abf013a116c07b8ad916ae224c42f885b01560034008873d0d7223bc4758f2b1d7500465568a1313a62d442c68d29004e0bfc32c400993d2277c5288a130d4600244b28b570cb61abc44a885b11ce085c017836910020bb2007c005000218dc31c80030e0a2a94096823b0c6218945558431002a1d043028359186a2e0c00e8019003e00140008637000618e4382823b154a2aac00a874108620d645c186250c62007400c86050e6e003c5568a130ad232fc2cf898f0f4a00445e08c85132d003e625800e803f00dc01889930896170c15884191a1607a200ecaa50c0a2afc0068253013a008c0938133015e063c0f985611e4900663028a130d4608645ab82b711fa226c05b849b1a1601740494015800a2aac2188aa50006000431c8637155a284c76d8ccf08ce1e5c1ac8b83001a00540018005000218e431b8aad14263b6c66784670f2e08ec3518b571136138c0494015801e00dc23682ab08b607a2007c005154a2aac00180010c72284c21883591706003461a8705025a109411d895f0b86332465b889b032632740278092801b181409f809d08b60c72001c005000218dc556801d116a000a005c3fd07b201d403980d28007002c001823b000a2aa4219803d00022a9400781d30efe2aa401e843305a21f6c2b38aa5047618c43128019001a049c2f78e930311003655283a90266312c10f80c080172a94554800500060b4401e8433000218c43128015154a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080084000040800010000000000000a0008000000810200084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080084000040800010000000000000a0008000000810200084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080084000040800010000000000000a0008000000810200084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 45, 52, 59, 87, 101, 103, 156, 175, 182, 202, 207, 219, 235, 250] 0x4000800080084000040800010000000000000a0008000000810200084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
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
