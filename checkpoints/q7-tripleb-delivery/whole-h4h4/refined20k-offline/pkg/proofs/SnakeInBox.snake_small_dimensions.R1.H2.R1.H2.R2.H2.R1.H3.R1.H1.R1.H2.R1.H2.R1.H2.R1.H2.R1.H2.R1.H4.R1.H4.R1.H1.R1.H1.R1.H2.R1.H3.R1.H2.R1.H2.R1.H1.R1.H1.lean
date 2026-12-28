import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xde17c2784b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe615c29813) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19231c62889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe618c29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1622b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc214426811) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61ac3184b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e639c718a3)) (.fork (leaf 0x10817b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe1642b853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x87)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346288d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141df)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x115195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45288d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233464851)) (.fork (leaf 0x107163) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x10317b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c857) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe616c29843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x85)) (.fork (leaf 0x1822844e899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635469893)) (.fork (leaf 0xf21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1a214426811) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x15226444809) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1bf)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc214426849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x107169) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1a616c2b853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b21842c857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1a433863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1722dc59837)) (.fork (leaf 0xbe13c2380f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19623c45883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5)) (.fork (leaf 0x1c22844f821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ae15c29847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xa213c26849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee19c2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c440871)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0xe214426811) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c436851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19222424809)) (.fork (leaf 0x1161a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc59897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b454831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec598ab)) (.fork (leaf 0xb615c29813) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11e23445883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c6586b)) (.fork (leaf 0x11318f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466851)) (.fork (leaf 0x10a163) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc53897)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e639c718c3)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101d9)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7)) (.fork (leaf 0x1c22844e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b899)) (.fork (leaf 0xe214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e29c4b837)) (.fork (leaf 0xe21442784d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1642b847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x101163) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43683d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5602c)) (.fork (leaf 0x14227448821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f89d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee15c29847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe615c29843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c63867)) (.fork (leaf 0x19623445883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f460881)) (.fork (leaf 0x14227c48821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1a115c22b16a10dd65a9887904be0c221b9cb5310f20d62183c30716a50db649081b486d7072c2f1431196a60d2c188436986222d4a1b3c5ad16ad0d961d483a303650d8e5778ad286c32d2c18d808d02290d7e5a9831b04be0c321adc1c10ec21e443ad435984a20c421a9c311176e0c2a1a3c22516a10cfe56c8b568673281c50481b4866f1bdc5a543358b9616a2197c9c7139a2d8a194c96906510cb64d589a316c50cae22284470365060e0c18943065325b40dd43258df62d2a190c0a3056d0c660a08143036d0c5e2e680a7056d0c0e5dc880085ff17342d442fd916a295c50d42dd9206241c0da42db8b520b5e220843f0365060e49f818312850b4e26284d3056724044cd42b1882610640db42af9fea4012101c2031c710ab61018e368557080c71a42a9840638ca153c2031c6107860f08d48854707846a3429d83c23512148c1e11a850a3e0f08d4083db07b469d428b83da34e2141c1ed1a6d09de0f68d3484d707b469941ef83de3472127c1ef1a3509360f78d18849707bc68b424983de3452123c00b1a1907e60fc8cba848b07e465c423783f232da11ac1f9196907ae0f58c9a83e307c4645423383e232220f9c1f318f9079e0f98c7a83c731b40f181e718bd08c60f18c5a83472d1c0d1418996860622117cb4d0152087e2648132843b2d2c0238110843710ec0d942198aae0e2c20242178e761cf45b14213837e1a9c487869a841f04dc5a6420b9c9a0e3472742039c5a0004717420184422d420ffc05f16a107f65058a0d036907ee5a787c517b61f0a0facc930d6632520f7cd110382344a0f6cd2f1a6206860d08b5083d3352c6a681e583ae2d420f0cd3d038a34fa0efccfd19f633445cb8cd2801732fc00581f703f233dc0ef8cab1976332c00581f903d633dc0ef8cf919be33846688cd3198e32e40fd8ca883bf33a46738ca11716328a005c1fd03fe07e465e81f7195e07d464f81f1192207bc0f081e503d207b40ef800b20064004610400b801630ba0efc1df187907b60f68c4683d307a462a41e583ca31920f0c1e118e907be0f78c8283ff32fc66741fd83f207dc0f58ce319ca33446698cbf199632ec65681fb9936324c5c28c9483c7078c62481bd1895078e0f18c4c83f332c40e18cb283ef07ac0fa8c9c83d707dc0fc81eb03ce078c6378c7118d2317462f8c59189a048462541f983e631fa0fbc1f1191907d60fa81f303de32020fac1f1191d07ce63b800318f107c664281bf190d07be0f081eb18e507860f281e118c507960f481e518a507a60f681e9188907b60f681ef20023ffc60f41ef801630b20f6c1df187507ae0f081e718c107860f281e118a107960f481e5188507a60f481eb1ffe3ff460e41eb801630aa0f4c1df1871079e0f081e3189d07860f281e1188107960f281e71ffa3fec60d41e7801630a20f2c1df186d078e0f08c3f03c607947fc8ff7182d07960058c2483c7077c61941e183c2078c7fd8ff91831078e0058c2683c330d40efcb471861002e5a18c22801300245ec800a839b00245eb800a839700245ea800a839300245e9800a838f00245e6800a800f00245de800a800b00145b98006838b00145b88006838700145b78006800700145b68006800300045b58002838300045b48002837f00045b38002837b00045b2800283772d245a28b5e836f2d1c5a18b5c836b2d145a48b5a83672d0c5a38b588363002c5a08008835f002c59f8008835b002c59e800883572cbc00541a99656002a0d3cb230015064658d800a831f278c005418793ba002a0c2c8c9000d060e463800682ff228c001417b9142000a0bcc89d000505de3c3800682eb1e0400341738eaa000a0b8c751000505be36c800682db1b5c003416b8daa001a0b4c6d3000d059e368800682cb1b3c003415d8d9a001a0adc6990005055e34b800282ab1a5400141518d16001a0a7c687000d052e342800682631a04003412f8cfe001a095c67d000d04a63218002824b18fc00141218c76000a08fc0070c72001208ec0070c6e001208dc0070c6a001208bc0070c660012089c0070c620012086c0070c5e0012085c0030c5a0002084c0030c560002083c0030c520002082c0030c4e0002080c0030c4a000207fc0030c46000207ec5db001103c62ec800881db15dc00440e78aea002205fc39f000902f61ce800481770e6c00240b98732001205bc397000902d61ca800481670e4c00240b187220012057c38f000902b61b6800081330dac000409586d20002049c367000102161b2800081070d8c000408186be000203fc359001101f60d9800480f706c40024079835e001203bc1ad000901d60d5800480e706a40024071834e0012037c17b000101b60bc800080d705dc000406982ea0002033c171000101960b7800080c705ac0004053817e0012028c0bd0009013605d8004809702e40024049816e0012022c0b50009010e0598004808302c4002403d815e001201dc0ad000900de0428000806b0204000403180f20012017c077000900ae0368004805301ac002402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6fc06180a3010d182e5a78a970eda1f1227bc1bd09ed0f860e083e0896706fc0538086892f06fc24b445f89662d5a226c19308bd10d65298a55089a10d2304c1c1039e066c0be43b9837e1a6a004c0090771110e5ab844305fd0d665a9831b06b118163f182128c07012c01d846e864b00f4028846e861b2d2c37a8be1064904ee5a9830917520c3209bc13702750f7e1ef8b4c8c0321345a940c1838603022d8c5b116ad16a62d48b568bef001c44c45ed8f8e2d3a2f1c001114d17860e58b1c8bbf001446745dd839a18422edc6f31695176637a8b4a8baf213c5a945d190962d4a2ddc1c30db5068e0d081a286df00041b745b3838e27a22d7c1c102f9138e0e384e28af306fc04343e587ca2d52016c1bd00590e8600283a0837307140dc41c9839215e2111c22316a116b60e0875a86bb001c1ae43eb87d62d521f3c3e716a916ae3e28b4e8b2f1efc5a74595839a2ca22c6cad516ad162e56c8b568b0f002459a458195a22d5a2bfcadb16ad15ee56b8b568aef2b4c5ab4135826a2d32099c133169915d62d58b568ae70c345a9430f861e2d4a1a9c35316a515c63928b4c8adf06fc34d456b8e522d322b4c7211699158e3938b4c8a2b1c8c5a6450f909a2d4a26cc84916a509360048616846f143c28a8b60808f011c5aa41f3849a08dc6828d0719fa33ec0ef84d9046e34140ef8cfb19fa341c3998ce919da335c65f81f289b32d2c0a48ce719da335c65f81f2846f08dc26c8563046e32fc0f98cd9198208d418f81f50466079c293823118ae2de462c4563846e334c66b8cbf03e513666688cd7197e07ca200cdff095a37f21decb5310c610021dac3b5077a06ca06dcb57161a1fc426c40d781b6035c0d9413982722d322adc40508120dfc01781b68a4f149c635450b8a163f222acc50b1f8d08de11b8cf283eb07d464b431f863e32922aacaad150d154e054834f056d153e7d18ab11f491536750841b1d45152e6e888251ba51526778896f1de5151e46f83b7132d151670983491c2115066ef8de11ba2374c6e28bbb1b7904464bc8b62821f2d2c0888b8f021d0fb65aa83e987da2ddc1f4453b81ba17f4189422984522d4219ac32d1335046619a8b56822b2d2c08c8b77022914c62e982b68a5f0b1415f43578f221e640da4349869214bc1ab8b508a5f221c5a6434986922d4a295c6cb0e410eee1dd8b56885707bc21442478f361e740da41f7837a191a0f7c76d169d07b6487890b036904f65a6820f171204f20f5cea108563a8a0f0c999180a2652005c52b0a5e07840f681f11a5a07bc0058cbf03d6331c12381df19b5002e12381df03ee337c67a800b1a1d14be0f48d568a5735a46ac424f83d235520f8c24f0a5608dc67a81f103ee3382295cd0b046e33c46738ce91a1233f45cc8cfa846f07c466e8cbf03e7078c66141f183c607ac66441e3846e14ac29781f103e6149c0f1452f83ea3262295c31f194d149e5a88c6900c2319a28fce1f000e388228cce5b000a397228bce6911be39aa289cf2b09963cb2288cb4f1f322aac7cd450b9f8a12f47e142459fca07347f341f99fda00247f741f783d633340fc831f03ee32aa0f5c2450a1607d40f5450b863e32a20facc9303ea2d2c0488c9483d3352c0f48b530f3e3532284c2c9052e141e04789ad16950c7e65080ab1945089667d8cfd0e9e1d240dd42219bfa0c7c6ff407396a20884039822489f70e141da836e89f32d5c48684b289ef193c32344f5834202ac40b82b689e728745fd8a1e89c3174c0cb84df88ae137605081b6832f065c22f44db9de2260477944d996ae2b446038ad8843710dc10d44d78076010414a44d580a6012c14a44d38b5e2d5a267cb57161627fc56840b388d602cc23844cd93ea27dc0da44c38f822d3a0f2c1e50f2e2d4a25ecaed0b762d5a25ccb4d0e4611e425bc72d037512d61298255036512ce57489ed15b512b64338b4e894f14fc2a18b60894b1be45a5449784aa021a248c0cb019e06ca246c4f109de06ca245c4cb081d12264a18bfb128911e65a6872302ca1c82234c2b107cd117e16382be88af0adc15e8075089f0b240db444d8e961d345b1443594b229545298a5703761d143a38b6288673de452d8f7a886325f44c181ba885f27e45404429852a2e0c14c43978b9a0e5a213c923132910963e687d116c5107e5a883c50aba0e6420282210162107603981b686db248c1b6440196a61e3c3fb884a87ff3f2c2ea8fcc87fb248c4cb43fb96a622043f8884e844f2e7c11343f9940628040da43f79b0e36721facdd1059a374a1f8c72f0e620efa09dc13b16990fbe0aa817303690c261848b5287c7158420543e18ec61d6a1efc15d02d21c921eecfad03923eba1edcf791ef6297452f81ba86e7218c5a9834306e50f6609e8b4c86eb218c1ba4137969a2e1c09b43d79d8a3b621eacf39038e3cea1e1cfcf07850f465a6834b026d0f364278b52878b15742044395872a3f621e1c3951fad0f0652a8a5316c50efe5848b0116c50eee2d98bb30b510c2e5a9830b17620c1a019c03316a90ee6584888516690ebe5238c1514950eae3ca8a86873f1d9c0dd439d8aba102a1cdc2570b5d0e665a8855d068d0e5e12b85b4872b3f4c0e58fd487271fe43fb81b487230ce4568438f8fea1fcc0da43899696218c379437b8f2a2a1a1bbcb5304d2) (ReplayFast.packedGroup 6 0x1c6639b873516c51bb67608ed71dd21bb223fc47f16c116364f6858c8e2f1b2c40d4421884206da2d5cb53068616aa389c0ab056d09066c082411b0507d66c681e39ade09da0efc1e303be07d2118cd6f046236446bb8d5903e51c46755870d9d023a52381cd810f96360a37fcef1090e3bca218cf5d1ed9099e6d48db082cf3bc42188ef282bb059c0ae894282d7251c0b5893e84cb099413381b28ddb1974315865f1e26198415586ec82bf02ac235415999fa33ec0ac815f036d1bf62d681b48df72d341a581328df33ba477f4089811215e237bce3b117238f22d5c1d5060d0dde1a28376829f165c0a785aa8deb06e40db46f386ae2a0a376c6651ea61ba47b086eb9ee23e0a374c6710a260e54319824f07860a8a372cdb11b891b86351856e82ef28640bb8a208dbf15ac5f285148dbb2d3439586c30ae11b6e363856e8db32d2c35888710bb51b5e2e9819f0aa51b565a680dd068a04ca369c0cd01a206ca368c9a7136a0f02367c2bb173e0af2366cb570b9a0eea0b0c16302c22d8235ccae916ae12f412b84d28baf13645f685d68d6f0b1c0c986848d6b2d2c21a868b0caa0c32359c0ab015215a2357c34306251aae3dd87b509e51aa63c9878f036910ee21d80cd092d1a8616480a105751a7e5558b4e8ceb035c33a469b8f1e0f8234ccb4b0d5a1cac19b4697969626b4356872b10c60cda0c2ca1f030a286234ac9ef13e206d2349c85b0d231e54429468f8b9a17542c0468d84ca05f225ac1b3096a05f2345ca5714b206ea344c6bb0c211a1e3598b4a8d0b0afc5c682c0844f2d4411383468d071e5454b8a8a875b0eb406886388d030cf41a88b608cff21f442b860080cb019c03285a88cfb09bc13681b28cf70d241a184d88cf306642d7467789da13ac0d946758982128a24bc0a7011a125a339cb5715d227cc2bb463980720764016462f93f627f40da462d91ba2652315cf011dca3b24768462988362d52313cf591edd0aa67a68f210551189677b8f0a8c433b34773461f9d9a3b8230ecea71d79186e73e8e908a3f39f474b45178a3e145a30ccdd71bd9185e6eb8df28c0f36b46e0456d9b5a371a135c26b1b390a9e6af8d7883d307a46b942779abe35ca119c20b0c5e3be2105c20b0c5a3b8a105c20b0c563b3a105c20b0c523afa105c20b0c4e3aa2105c20b0c4a3a4a105c20b046609dc1538e428417082c73f42338a3a08cc3108e048a3b144430f8dee8a23142c30e8dd88a170a3c30d8dc2851f0a3c30c8dae851f09ac30b8d9e84d709ac1478d8884d707a41358d7483d309240f48d60855f15b428e41a58c0e06920f1c1e30c7107d60f18ced03ea1444681424983c609241578cee87bb0f7428546318c62142a31ac3dd0c6919c631886348cd73ddc7c446699eea3e22333cf771f0d19967ba8f868cc73d547b346619eaa3d9232fcf17055919767778f048cb73bb478246599dde3c0a32bceed1e05194e7628eda8ca33b1c76d464d9d3a3aca324ce9f1d69191e14e8e888a33146474446458a323a2a101cdf90405190e6fd82028c4737ec31146419b9e378a31fcdcd1bc518f66e78de48c7736946dc400b8016365231ccced0491078e31c81e3198918e66608cd883f33f740fc42a39fb607e2145cfdd1fc1093e7ed8fe083e307c46be423183e235ea005c1f1001635fa0f9c2311ac507c631c824f05460a2c0f981f11a5518e61188d668c6f08c46b241f99fbe07e21cacfd10729142e7e0850a8c6b3efc28545599f7a1562319cfbb0ab10f767cb83dc8c633e541ee45279f26149a289cf910a4d0c7e7c6831e855b3ca415642ab9e4e0aaa1eacf2507aa144c79943d587aa3d02317cedf0c5b3b2c315cebb0c533a94313ce8f0c4b082c73d429d9c920a7228cce4b05390a4672382908507391414145179c8209da105c2a70a2e146471f820b1ca1146628c8e5e8a2f145c73642039c1a080a311ce0f0405092e705824a8a8b382412542359c0e08d228fce0304650a9e31082a70a3e38042a28e148a3f147c71146219bd6187e6ea861d9b7e186e6d586199b36185e6c2828f9ae209ae0f48d5c849334040fa41e98a2207a4147826b1a4633fc12441e983d2353a288cceb055f330466a41e798b2079a122cc5703cd07e615781f9048a3faa0fcc1f91fe50abe1578511048a3fa2288c1f91fe10f761ee8fab0a223e821eec3dd1f69149e2938fa90a223e7a293c3dd1f650c7e18f8fa70a223e7218fc3dd1f610ab615685131e6d0ab61ea8f4485570aac2898f3485570f547a142a98552144c79842a987aa3cfa14ec29d0552082c72c42a98a32399a14ec5171ce90a46148829d0416395a14ec5191cc90a4628b8e7285070a0c148820b1ca90a4628c8e628507145c738427784ee0a0c1058e528507146473042778a2e39ba101c20304ee151470e42778a3e38aa125c2ad0496151470d424b8a3e38a211ac2ab046a151470c42358a3e389a119c2a90466151470b42338a3e3892118c231053a07cc6938282846307a46a941f583ea0a4413b824b1a4907d60f48d5083cf08d418f81f50466079c1188526808f19740238b4a8c2b3c744d78f1a85b72d5c2e482da8c272d5c2e682da82fb07040e8819902f904467788ef309b60442308c1bf0d421a6a307c1bf0d521a6a0e6c1cd1651021e0df808d010d13ee00084fa8c1b))) (q (ReplayFast.packedGroup 6 0x26523dcc7b9197e077c6748ce70f1e031c66882488f732d2c6698cbf0f71213e5a683450271207635187dd103921363b58a971431212e05d81b680930a4c0248298908337146ed483b9696334c3dc471f9ee21c7a227c2c7089d20de16480c0906b2d4c06987969067245c48d81b49063236c48b8996903b246c364856e83bb077400683b100722072417cb5307261362415c30f17220c1a412c40b177e1022411cb0b08bd207e06c802c903b06cc248802c8fff24343ebc9ad132d1a7e06a80a50af105a62cf85910bf617e40b48b550d3e2ba45a98c0d121a20543eb80630aa62d423ebc90d14aa294c6068b51169e15745a683a716a62ba40c082b10fae18b456e85d7161221f419a47d78996122c204837f00ae06da3eacf131ee20aac3d7c7b51ec11a7e2cf859902fa2d42343c55d0401176635681ba88df12dc2b143cd82662e3c09a427f83de285a0b4c9f304fe2d2c0e085f902d20db42fd85990b3e11bc4d68997133620940e0836d169626b42a38b530d0e0f3434f8b52879b17441e685d903de2d3c3d784f28e131a9445781b48d3f236c1c943cd89960f341a48709104511be0e88b5087d311c45df846e84ff16642cf869f169e2d540318ae9038217e40b4836d0bf62d4c2c8859f04fe205c4578393036a2b742eb8349161a0adc055856f1272265c46f82b107d11a7e40f85af03a22d4213fc5fb16a616142cc859f04fe1f5c3ff885b030217440f285ae84ff1f943ff416995d217ec5a981690fca20745a74169820a03fc2fd8b530bca17bc2c8859f0b0a166413f85f90bf616142cc859f159e05a43ff8b55074e0ac41f4869e82d32d545a78b4b020a03fc5a986a910c6193c28789ad061a266c2ed81690e122d342658b4b16a6218c1d38817098622d40a881bb038a0ac41e28b5084ff2d3c2eb86a90ba2243456e882b0faa243456e8b530bae0d24031827f161a0afa3eac7d503a22d42415cb5510c62d2c256834905260a5c0318b0d0a5e0b2c3b683a707d1207608280ff103a2d4a412c17d16a11f562d787d516a10f1602f83c48d3f05f45a843e996aa07bc50d8a1f11721a7c1f44823969a1f7e5a887df07332d4402b855d081200c41cc482195d227b440b468790c62d3a0aec15d0c2102460488686903f1f545a8481d90b61aa42e848198916266a40bca1b17ce288240ac7f1161a2b72409c9830d1620460018481036d202e158848a88d32d541d384688fff060416384288ff722fc2f147e7857e2e1c15d47df80be107a316c9950c5a236c1c947d7831a2d423eac06302f91f4e1a782008f9b27b45858adc8f9306043e3c18d0b5d1f16107803d02651f0e05981b68f832c342c047bf96ae09a417f47bd899202a423544b78e5612da0a3cb4d0a2a2f8c2b14079852601e414b4145828a051c5b040bf817e06da3ddcb4f0ed62a5c2cb439196ae2c341c847b983be09240a48ce68e8b3c4c33282ab0ce21ed41ca8f610e863dc41e1871f9f06144c31946ed838a06ea30ac71f1281153e2a786150e8a3ac47618eab0dd908c612282308dd3153c37446318a9e18c232fc6150cbd0aa63a2861505510c7e2a7831e87ab18541ea4637848a18da28bc6f70a2d0a0e37b82828a2309140f385111be50a4637b82908c8f1bdc32341f3848a07ca0f8c24503e1142e12281e70a15082e0f386f7048a082a0f4c1e7048a07a228ec24503ce1472135c24503ce09aa124c24503ce09220efc24503ce077a147c24503ce0a3c6e3463b801618ea338c54f0ce10f762a783dc8c6b153c31a45278a9e149a289c54f0a25198e3a286628cc31d1433042ab8c2a0aaa156c6151e320ab23dbc7451ea11ed63a28f52833b06742d747b1839e074c0d947ad833e0afa3d2cb53061e2e541b4479f87ea377a311ca8d15262d8a2f6c913122a06d22c6cae90b19130e5a785ed17ce130a241cdd105d2374a23dc47b09062d8228ccb55083200fc1f5424b8dee18543a2854f1b7a0fd43038ddb0c2e37dc125862305221464742864d1d320f5c75786571d86197c76a86611dd2199477f86711e260e5415587431ea60f0c7b086331ee23e0c289479796a60c6c09d439b96ae17341cd445188a2114c15b478f99fa1ccc67d42b98ba6067c15c478d83de1dac14d43fb96a61fc45a983fb11022fb4424478b93da1a2c50f47898c5e06d43c3c8af14451e16317874103691e0e5a981d506860c3a3c0c4331f051dfe45a81ba8efb2d4c1a280c70ae51dce0f382451ade09aa3b8c9f30afd1dbe1f3876d882a105c5b0476985620e04207464b8cda192c0fb4761811e0b2414d475b96a20d0c0cf82288eb30d0c1b447579d1a3abc75887558a9a3a5473b8e808ea736043e68b4e8ea30e5431983c30e851d36069831b0bfa04ea3a5c4cb08091d1e1c6848a8e832ba44578a18801709146ac874100151d167a38a051e91091668f81ef1a41079e5a781e7008e09123a1cfe303f11d060f981f08e7b1b142b743e387160f8a39dcb0d13fe2b7239bc4cb139e11d20a4ccfd029233ea394c1b507f21dec1ad472793e62b72097c571025e15a2392c72f0e622d8a391cb4d0e561b042b5472191721ac449f471f97c2251a027cb4d0e561b042b840338066013c01643b98d8a0ee2185cb5303aa0d2c185471b96a201745a88561033e074c100409b870e0dba044c09b0111) (q (ReplayFast.packedGroup 6 0x3c1c2ce8fb900c60bbc3dc81a5113a18dc1188ef11b4636d432082030c8e19340c5827900c606242cd858305de0a540c487b905de0f646ac42959696023c164829684f32d3402f8b508317062c6ac83d9054e07d45a58da1011e031c6d8829719ce372c2a082e705c237d43b6854505223a1474c8eaf1d8619441e8899b1d92100476e887f08c610320c5c59b0b06062417781a505ea2d3409a80c709960be45a540638b36160c2c781890bf62f2c46e88db16aa04e46f4854d1cf23e2c14a859d1f72062c13c831b05d6356466882f300c62f2c488818903160c6c5a582f30e8a273c4d6899a80c71bfc7ab8f0712223ae474682211b52365c1188da31b6a32fc335824903e60a9c0fa8da11b62372c2a08df50a8a0a447428e991d5e3b0c7648ed5090618ec32082030c8e193432886590cbe19847e58edd1dd23bfc78982ab0f6a3d8426b87b707aa3c3c77d8ee51da23b047558e951d020a0c11a8df11bb615b43b980a119ce0b0c02d806305ad1d165a6805f16a10bce0c4818b06362d2c1758bcb12221d145e581890bf62d542a68e8d1cf2166c2c1858f11ba236c09c8de91b2e062c6ac8cbf063633444888b4b05d63e2c7e58f070b3a3ee443382211b5208c46d18db50cd609240f982a703ea36846d88dcb0a8237d42a282911d0a3a6475784830c76190410186470c9a244475c8ec30ca23d5c26589cf1dba1bfc32b8ec90cbe3b543308ee91dfe3c4c15587b51ec2135c3db83d51e1e3bec7728ed11d823aac74a8e81050608d46f88ddb0ada1dcc05082f290cf26b44cd4745841e132c4d6899a85e704fc673418b8b36160c0c48b55197e06940c582f30e8a0bcc5aa818b197e219c02f8b5090cf339c0ef83d91ab11d1617c84cb1ab20f640ef8ce7112a04fa1e8cef107a10f667468bcb031217ec5aa854d1cf2166c2c1858f11ba236c09c8de90442120c6cb8da90c7608c46d18db50c82080c323864d0c6e227477881a51f163d5c4888eb91e0e16747dc82a703ea36846d88dcb0a8237d42a282911d0a3a647578ec30ca20be41e8c4cb139e3b7432b8ec90cbe3b5433084330e890be65e58911135a266a179c18917962d540c5891105e6132c4d6899a85e70f445a841398042006418282f905e6226c0c581a508ae224c4408b4d02722dfc1ec41a58076010414b418b9696023c08a41898b36163c2c18b53114e06240d28867031520de46e88db109d1e063b6848a8e873d5c3138f850c6a0e543a183c30c66149c2198f7e8c8b3bec256c7b71e1e0f520d2cb530042006428785d106922fd404e84568347218c445418b96a6008400c844f013a0a5c436808f10c62d2a0c4c59b0b06163c45381a31796166c2c1858f1222229c2ce8fb9052a07bc6ac8b4d03122d345a989111102143c26c885710ca22b44ca89d113920f0454b88b0831321ec0108019089e08846f38da91b2e32fc67381df0462368c6da8637054e07d46d08db11b9615046fa8545090618ec3208203052219145a98fcb1de206244cd85070a123b2441b84ad134626ac060850f113e21f444288a91f1629ec535818a8347012c3c0418b878213ca0c4c1ef0042007c00c84cb139e137c35080a100c62e7c23681890716062c0d281a290f7265c283878110f522c64f584f2915b237446d884e9157213c26c44019d1a3d5c3358483044236a420048a99d1a3d5c65f866b090608846d48eb91e0e266c200cb551cf226b42a68e8519a6193474c877307ae15b432b8ddb0cbe37c4330823505063a0420048a58042006445248a78f2a2d4a452c44f013a1b3a451c3a716a922866c084251b05090e6c082431b0521ee41b887a829b05343998b4c87a32d3402f83d0913f119476e489d8096014c14b489b808a013414b4899804200641a28456912f2d2c19b8bdb094922561a58b5091271e54431884f10a5224644088528e8b3bc47e58edd08da3ba41c58eff1ed21d1243dc0210032113c05080c0909f1fbc3f681b48f032d4c02980430f0120de5a9804d007a1e0614b84ad10d9040e6688cd3009a040c14b44019eae3a343ab854d1d2a3b0c7558ed51d823ba47688eff1dca3c4c77d82ab1e1e1ed41ea8f610f6e135a110c40104422d4a38fc0ab106d19ae010801f19fa33ec0ac814d16961e3c5a644d79eae3d747b9866b0ce20e543a183c30c661e0428944d5922226b44cb43db91022d3214accbf1ab22d3c2c1859b09ae135424181c3004200646d48bcb1222163c227829908520a545a58cd10122141c0228879066e176c764899b1bfe052c73c8e8d10f60f6c179879510d90f6e5e589111d72166c6cb863b19f609241188da31b6a19040f982a703ea36846d88dcb0a82190c323864d07ae132c778858f1f963c1c2ce8fb916a637a42fd82ef1bea3e2c4278545139e1c2c1488edd08da339c742865707161dcc74c865f1ed215b475783db1bb61c7a447caf90b2922365a984ad1117143c5fa85d08d2b1a5445485e2910f1334441c8af0bc5189631282a890ff117476e487b8a9a2d5238fcdf11d8608d476a82831dd23a0477f8e951e263aac1558ec10f6a3b443318ee50cca3bec3388f0f072a0f543a187b707863d8c38f487591b6091a436cb530a1e17441a48bf50579218602f8b5090bf2d5c2ba8bc90b611a1e5a881d50d0d21563cd8a031501214641981b511b6) (ReplayFast.packedGroup 6 0x287c473446d8996273c23649fd8d8a10024fccb55036e0ac41b883ea93eb2a5c54349e991021f6434949e7898e0932274c19f0d09139e27484e709211cee3f8873a8a83372c2a049e596ae27fc2c542e985d20b940db49e39b2e09646cc479f9b7a37243cf49e19326262c4a349df8f5e3dc23fec7fd1389277652b8a2093b72d4c1a280630ae5276630c851693af132c4cd4047808e2d3a2a8c3a70eda2d842a8840e93a7295c40b49c788e62e3423a49c59b520fd46d8884093870d0c5a949bf8992017c4dd49bd8b9a154a4ddc55d074e10124dbc44f0d0920ee2ae83b708090b0622782c0849332fc124883a926f36cc6e28936936707b44cb48ff815223fa4d8c7891d3126a6053846a934b1f843f181b485c30ac4170876c849309240ef878f19d1267e2f181b4933b218c287498f8bf62d4a4c3c37f098e103a384c1d50d5d185630a87090911261633b86088b5b1e6c2d6498194962ff452646ed890225f4376497f846a376c6f8497b80fa06da4bbc06b056d25d64ba858087ab23841ea82450dee079c1198f10846b238411a451791c2145a2a2c8e10a89190e470864284072384101497597e615fa392cadf0e491bb637681b692e7034c5a5497196a60d0c183496f96a617ec2d5496985ae0d9a39bc4cb0e6e010c4254959833e14324aac035006e11aa021c475008611aa4a9ce9b0ead0d8e5ab890d06c51bee5a6805f0df525465ab89190b01253642e8852928b27dc13c494384c6110405280869283152476e42679bbe15042a58266827b2d3402f813c8b572d4c3c18b910b551f3e6c087cf1b0524de1fa8dda8bbb16e42ee4933926e24d450c4421948a303452341eb9d423a8c0f5842092532ba43e6491f90ae21945b1491d8c9e06d248dc0050375245e1a282bd00ea0ada489c9670b6517661c987cc830717640c148b392d222ca47fc345056d23f64fe83e09133027444c439d85620e7247dc2cb058a2d8247cc01700220b5a47bc1a106b5084e3f5821291eb103c5bf840a91e71fa43f581b491e3158402f840491df2d340638b4a91db1dec2d648eb81ea03cc1f545218ace148454348e985622d52473ca97169d239634282c709bd12965a584a517b61a62471cb5713e6229a470cdff066637f20f8c1f11ade35da46cceb912223ada37ec62f0df9235e39c873f03752356365812e86fb0df41b748d3969e216c3dd48d180be131420248cf93e60e4c56e48cd8d4a15ba465ca8917de2a02464cee91ee23bfc17a87ae8faf07b43eb48c792221f5a462cb130b0d0dde1bb8b528d5f094435748c3910215c2348c8810d21230625688bb9df63bf42a48edd0c3d22de0ff8200916722d430a489b820a226a456c4b7028d19be33784088f1717b443644a596961ab439584a48eff2ba4345878b10421d9c3bf48a989ce13a415948a7921a21fa44ec919139e265244dc35709ed22566e882e51ba5221e46d88dd071d0c265a9830917260c3a43fcae90eb11bce44084d88c832a5c379463d8c8218f46e88dd31b922eec6de487b91ba2a0a43cc31b04be0c4a3dac011002e086c1c284bf08d51dbe265838508d51d665ab857717ee15fa331cb5303aa1d62330cb55094e1dba156c2ad0cc50a0e1568660846b08d414141f183e23642331c7b50cc50a763da8f6285230a4437b829d1d151ede1488e868f130a4474243d587aa1eda155cf1505550ace06f82b28acf159c5a84333969e0ccc43c8b4a883f2ba43c443998732107a04dc01501351a5645d869490db042444348678bfe0c6c06981d50d5d20ae25f84cb09ad1b6e48086a70db51dc63b88b568ea721f439785148e8b1f8c353856e8cff19fc5a9463996ae2ba44f68ad287630ec431c41238216048a394c91b0db5197e4158b528baf175c5a946518ea6360a153c637054d16361a4888106a5135e4d6899a8803237446d81b487b32c2c2bf43d195d22d5a17ccb57120a2c2c2c642f59e260aaa016c05d00590bce18e831516c10bbe09584a4813719dc04d42eb93e62ba42bf42b381c206ca14acb4f0c9e1eea13cc7650b5908c64ff8b568443295c45e8a4883eb2d5c2fe84d2834b2bf42ca418b86360a5a0c4c123036904e626284a28247041c08087db0e51040e4d682b280c7035406c81b280a3197c3304045969e06245e589110b36160c022899709aa2d2c18d8508808b3a340c485fb1f163d5c65f866b0906008400c82210b36365c6d4863b1796244475c8f070b3a3ee42c7858311ba236c5aa8e790a9a04e46f4806300a2011401e81031136092418d82eb0c6e08c46ac8b4b08ae368c15381f5029a36d46d086411b62080c6e585410c8e37d4326854505223a1474c8eaf1d8619440c581a507a2048c0308146834b2d3402f8b5083172f2c0c4859b0b06018c44d891106362d2c17582ef03162f2c0c485fb16aa15347468e790442166c2c1858f11ba236c09c8de91b52365c65f866b00c6011408182490462368c6da86371136356415381f51b4236c46e585411bea15141488e851d323abc241863b0c82080c323864d12223ae4761865106362d2c01e80511f163d5c783859d1f720f444d6899a83171f1426589ad133501860308b5080c7166c2c1858f031217ec5e588dd11b62d5409c8de90a9a39e446f8e8d1f1617cc2f48f57197e120c1108d971b5218ec4888eb91f96)))) (q (q (ReplayFast.packedGroup 6 0x226e07f889a90db0414436409b8022026a453c8a716ad1dbe4e7876e90cf094443347dd921e1f72062c9f10189030e06189428a43239c29047538ea62d3234dc7ed13e21dec34d4b1d895a188477d47178e0e16ea306c08d0c19056667e8cfb163a056218ccb150ef61c5a0b8c98102e213ca107c4350b660f02051c319041d025e05181328117025c04549c19382223a59bc86910b20f02273cb4d029a139a59ac2b700820afa599cddb0c2d1d763ae893692930ca434586ad129110b6216844e8bbf0ca434585df03752cc61c98928965f06ec288c005089d08d62888234965b2d343658b15009e15c4097868b1302293c3bc88bd096d2cae2e68a7c96531b0c2dd4809969a12dc40484b88dd33da47ab84330dd12c9e1fb856c964b273c4cd4807935a201a582cb050c452c8e1d1836e92c7258c4af84208bbf22f445a85de95e302ac2b84a1d9d5a2872258c5fd09611d762a58dda8e232bc423a42a18e220a822acc38b0eb90f0e1ee831f072a156414583c303f12c864f58a18963f041c3eb48cd86960c4a30cc8cd036908be1178b4c8a97152c6de45178c32145a58ec00511ad0f361e68b4c9093220442447db853a3dc2258c4bf074a12c230ccac30c3103163ed80c4963739e45aa8e8d0a9a1872521ca430bb52c662df8366962f3a5456d43db962e03241ed4b1781a61362581c3f51bb5167e2cf8585052514be19e852e95fb37d42a24af79ef2296c7bd4af5848e13345434af18086212e018884a95df362c50a4aed950a303c540487f96ae27cc43f45b58b6e16d24d4c44113512b9e05082c28fbb1a9c3ee4ae385ae026c0d94adb9d562872117c34f045d1af635e861095b3085c3454ad791f61b3a216c42d11f52b5619e835c95a7010402983e895a30b5c3bb47dd8fba1cf2567c7ef07712b36199829a84a7094c565c1990aa52b261fb8db2958f02ac36740b38d9e02cc2274ac387ee181a376cef11de61bfc3764abf863e2aee2ac83c29573188c54346ed93061bb255bc0ab0ad52ad674a8ee515673aac150ca1d1da10a7e14f82a108d52ac63da82b295570dfc209840c953f1ebc7dc8a9e95533b9432244dd88ea11c41bf84dc954f37c411a4aa3836e0ac41d0408b811615e205fc475008602fa315cee90cba18ac02882f50cca1ebc54fcf711f06144c270436f870a0dba3bbc5bf0b6e134a3aec04305611bae3888a1c8a3b147428b46e98cca1ebc37586e8876327cc34140c58ef609e202cc059018a0ec22eec75d0eee16b21ffc3ff036512c621c84ab01a6128a1e6c0a907990cc619884b10bb92a7612c825f09b12a660da87458d8e1d1254ac54d1ced2a3e2e08a8d8b6e16c230ec61b0c3929fe1e68b4c87cb03d407983e48f8b1f140db4a7d8d6e137a53dc09d036d29e6580857e94e710043ff4a718caa1cb418646918fe21a42536c25f0ba10bfe21c82fe94d70cec18a830e94d312dc18646c98fde1b22533cb530f2a1742463c439118d29964f5868294c707042004a5f915e288252ec1ef09e5290e0a58336948302cc22b47119d1a2d5473c854d0e211b2636488cc945b149c2704a1196a609443c149e38dfe12040db49dd952e1dfa240cef109023bca494c9051251161e4ea858690233bc477986ff1022059a1dcc6a50771238645a89dc830722cc0c1445f8baa173422f48d991f61a12174cdd105d2374a404cbe50ad5201e20089cf13411d460e182b08e87284452746f7838606ea23ecef108fa3bca319c7510369079e76481e689f720244038a4487ff0b5c27d43d58c660f0a154c901139e135a122c3ff0e8508ce46c89e3197e0f520f3c8d9197e278c47082a90dee079c12282331e15092e46c83ff0495153e46c83ff0a9d1dce4f18cbf0ee51ba61ff86e88c3b236430e4511997e278c288465391b2194a1ebc8d907ad142e65f89e30a15082e46c89e3197e238410541e9997e07a228eccbf13c61472135ccbf13c609aa0efccbf03bd0fde4f183f6851f278c65f828e8c77278c31d400b93c6002c6d28dba872b0ffc1ca43c387fe0f0a50ec8d91d81286e4f18da2942b278c6d04a0791b23b0a3a8c3f90ef629122abc9ad132d139e04e813489c30ffc31a875084330c0417d84e7140e086427085ae84330c04473830505f6033c27382190aae243446d88dd072627cc5748add141a237c24882d7013622e45188a20940f0c0418282fb019e139c10c8557121a236c46e839313e62ba456e81ef146213cc54b8b4e8aaf2d5c16d885f0b9212f427085570b5d1cee45c83ec8aaf07bc1c58b4f152e155c2b08b508aaf143452d89eb143d13860cd8b508433033c06582fb060a281c50a85570716034c17d82f715d208645aa83a703c2243424584130e761382503cb57140d086650a80d30aae0e2c5aa83a703c2132c245802b0431285e54b87951505285650a8795169d28564f58a83152e2d3a273c0cf0196281433b84e7142a033c065867716ae285c49187f90ce5285e00080cf019619dc5ab84e7140a285c46e83931419285e3208b4e942b12440e08a1516ae2ba450b8923124219045a74a178aee211c54188e6942b2d5c46e88db06da0e4c3394a0d96ae24343394a0b93c632fc6ac826a88db014c2364a099392247a30bc6170469281e33b85c916a216c416d819b130a07bc25e85c9071615842868a5b13d6) (q (ReplayFast.packedGroup 6 0x4dc13f42cb8a860cc213fc25711722b2c309817d152e07bc59041378b9a17ec02f8061012e2d543a785e50bf617bc12b805f00ae018404b88b90aba132c4e789c913a204dc25e85b70b062dec4408849111a143c3ec8803101e203443288570ad60f042a3827f059606040be42cb8996017402b88b9089e09fc0c982c3014e06cc040840f082e1db40b0852a826f132c2f285fb0bde095c02e80570aba0d9c09b817d0332060416588490fb201140db82b1015e122a165c55d09be1a1429780af016a0b2c3da85508e9f1d3c3c041e3854e078c50a4171952e100453b88dd07f205c24a3c76314311e0612b805d00ae1adc26f80b701720dc405780b50f0216dc2c18477036612d40cc82750d091e0612b86b700ba15741b381370332015c26f82b7015e02d422d840e88ef17942f782570aba0c5c053820d0d9e11dc16284bb11f6129c0e4474f9102212440685688a8f008c4a4452b84720d7213fc4dd036e121c3b089470bc209fc550832c8967220429541378b9a25a204bc55d012e243409b85a50b2620542a387950965151e5a6805f114a0d3c2268547169a0d3c02f83cc8a8f2d2c4d6899b0a8e132c20482b116a912ce04b84b3068619fc3a744b3812e04dc0428bd109e222e44108a5514a6243440a8b7d16aa228c57485930b4a1624502855d089a2e1c04b890d026e20542d285931172208452a8a5316fa228c57485a3140a157402b805d091a02345c184cb09662434065862d0f012e0e04684b3006a2e0c22b4b8796da1e0433f87e5138e0cb4442850f066614241588824970702bc05a840e96db07545b64137812e243409b8b4d13ae1e545c149d78bf62ddc5a589ad03aa1574451853d16aa0f244eb83c496ef17ec0638b76970b02bc05a84109707025c5c18137169a0d3c02f83cc97072d2c43183bd0ba21fe453945a7813e0ac21e6cb4d09920f3209bcb83026e169c041859d117207544738ae913e6205c50c81ef02fa0d0c5b68b7c97071e5404b867f0e9d1ed625d81cd0f6a103a4e3ca5314aa266c4e489d10782247c4e34b7b889a2dea5bfc1cd09bd2dee26f8949816e13723dac0af089d1e0633f890d0ba2136456e8865110a0efc1cbc9c9066904de04b8795026e17ec33f874e826f22e457489f3152e28845be855d012e243445189f311722a5c5748a1903de095c0be8a2116aa1e542e683970b6e16e409b800710ae21f433f88530686075443c84910c5a279c04087808e9f22e409b8820839b015c0b5c419104904de5298a55152e2ba409b89c913a20f0448f832d039904de48681e1066a29dc004409782d6025c5a589ad121a218c45c808509e220845748a5916fa2d343da84c500be035c4a481370caa1d3c186409796f62d3426285f9076e15745bf8b4d069e017c26283b70aba025c04088d096ff14f41e283c916a92df65a588630d2e29c434547b5969a017c2e6822f01521ed406b4097969a07640e881b301ae025a5bdc16b1696218c34b8a71152e1dfa4f0c1d10365271e552859482d72d5425583b70bf205ac04285a309e21b4c25f84a282d710e445c8ae913e62a5c50c876303de2ba445c89f3102e2d5425583b70bf204e45a6890d04ae219c0be8b7d0f2a19fc4f98ae91172125436980010102294c52a8b7b138e27843fc839308021a0c3258aaf02d61a2a4f0ca5514a627cc574879515ba17445128b09123e29944bc89e096fb12fc251416b865a05aa5bdc9f3139e2cc446e868313422abc19643ad80ba0eb25bcc4bf09452dde0ea834b10f12dd62bd8c150aed2dce5ab89ed01b52dc66ed854484eb09d41408366963316dc58c4b41949e2fac5254b178f122d02522cb1513d62d344408b2d12ae18cc5228a4f02522c5a5b7c83f150120b641685e082a7054c0db4b6d892221e2062c0c508022bb22a7c4331eae3da42a786e91dba0bd42a48efe96d73abc3294b178ef2295c40442e182f60b821d9c3b306dd2ad6746854d162d1e2e356878a8117022c0d9462f96ae18bc453428b9d022ad20fcc28b03f12da642e88528a971b142b442358c2e152c11a4b679df60aaa09cc0c902712d963db8e9896bf1cd40dd4b5d9dfa0aaa34fc4410d3d20565748814959712f4574885e84db17341368aca8aeb22bc3fd42a3897a2ba42ba424f849e0a8a5adc1df0492339c6688b598186016424649a98b9a26a2466c06311992d2667e88d719f52d1e5e78574968b0e9409c4b4383be09da5a0ce99167f3abc50d4b3d88722cf2546c1df04921dd667482a919a516f62de8a8c8ebf27dc3f6875f0eea16b24a6c7d912992cf62e485a891831884460481593da2052315ca9d0c552c0e6d48db10ada2c0a59dceeb1dfd0f0e7bf83c2967336a428583f513b12c7e4e7899a85c304a442742df85c20b7c3b64a07813a115a501cf7914b63dea4c2c06309222d341548b4a8f1706ec19485ba8d2b09c400989848d230414085878a8c87218c34840ff81fe2c7a2eeca030fc21772084c10502121a520eec011001e0772148c6430521080e10182908c8f190c32343958406191a145c3950515093e1ca824e8ca7281c3294a9d940e3b5a50dca071da907c60f88a1a8a8b37dc2a24a159b1a28522ecc9190bb11cde4e787368de71bcc5a94a8f8f2a2a72424c84916a51dde3bb8b5694e329c45a54943951e2d5a461c8c31699) (ReplayFast.packedGroup 6 0x13de5a5891111022b3c23bc8630f2a155c42984638fda10021ddc439016f02345a58863012e22e42ae89ad07920eec2fc85fb17a20aa412b8b7d08c6228c2e684bd102e27bc27b8527012e0f241dd8bd108c6228c05b847716a9149e49f86a516aa1aa45c583490a1d13de0468b4b07920eec04b8bd10bf2118c45184d7016e11dc5aa4463811a2d2c1dd85fb10c622043ca850e87930e9c5aa43bb811a025c45c8b7d0d9a173450286b9102d0ede3658329117a2c544b243898802268219ecb4b135a07b4497864f0711087642786f2826f02bc05a840a811b2d5409b84f1011a021436985f9076e12ac1d6832b097e128a0e4c64b036905c650c83ef127d04de04685f9012e10e4366411587920204207408d812e22e42ae8137069205c4488890b121e1aa405b81c9099626344e489d1043a28145e88b8916aa1a6c1d382cb039a07b43a781bd091a098c04680c30eee0cf418d82f7069a0cec2bc80890eda02ac0db866f0ad6071403c84f7097a04544e988d6867b22e4270421d82e2025c488821d0b9a0eea10ec137069217ec0b8890f039202dc2eb87ed13a2272445c8448839304dc0b880b70d3607b446e81e0816f242c48786a912220d2445c8257069e0d0c1a88b9f067a173435080b713922744287886510ae07245028bd10d7208720e4c90b121e1aa4287885710ca025c48888b9114612f41e089eb102d02de4808911039224042e68257180a244445c8a0517a21ae440b80b7037a07b454b8946816f123405386cf07d20b1c05b8813036e24f400183df0d1507265aa83a70b9a095c04b855d0d9a228c2f285b70eda073441280610d661b3c0e483e8843b0f0440b41c9816e113a0b8c1c902e21a6c2788bd116aa04dc1a480971172157423189c913a21e5454784e106360bdc1a6833b03ba017424681bf0802265c2ab89af0439077616583a7104a0774568876c843b2f4416584f1140a0e9c2ae806100ba123416b808d0eee08743b681f70e8e267a270c7950d36175c28787ef0b05118e0e481710d36281409b83491172266c0f088dd11b6100442786c50bae0d2c56c417f8b8a2d820b8c1c916aa2f4416581370692025c7dc88b9069e0d0c1a8833d1d9205c42e6825717a20e9c2ae874f039a113c36780a7091a01743a5882508c21ddc3b641718bae379c6738dbd16b618dc0f8800b07ea18fc2e6825709ca10cc5e88f571ed228141d3854d1e0e15740f084d71cf2334c1ca8795152e237446d8e8d039a1ed43268da907ae36d46ac8dc903c6377c0bf8afd154e1e247408953156a286c7688eeb0cba0144332827f1dfe0bd43d78f711f0613842938f7f1eda3d742568efb1dca188476e8b1b13b2181c3b98cfd19f61ce439f868b02e2205c36386b91642117213fc4810dda113c563812e83932d540e482cb026e0e9c04b855d04ae0d4419e89430eda09fc02e8824839304dc1a488b90bf6175c0e487ed0fde118c4e489d10891118e09b83490bf6175c0e481e10fda1fbc20044498f2a160c287417f938a1ff457f89a502fe28620e4c137067a2e7c2fd82570bca17bc5aa83a70692025c2ae85cd0d42118c0f081cd0f2a149446e88db0f6a11241d383490aba008c05c80af016a1f242078061042212ec35981c915ad112622781b70d9e02ac59088250eda16dc4518429089201ec1b54463874e0d2445c855d139227443a781cd089e1e5454b89eb0a1e216c4328857078213cc40b84bd08551176231845d080904de5aa83a7026e2e345e8808509e22db44b488810d36243c6028b91121e242c354850f117227244e88582972310044cc4b8f80c220924b4c90116aa157412b896915412e365c683a716a92e3609b8b8f171a0784487869b08012e3e04b813716aa244436684771145057e0af8b20971b243c4858911012e2e3434d88810d5217ec28789d1139222e42c14b8d8b9a0eea23bc5b70b9a095c2ae81cd15422cac02e80b7017202bc05a837108ee06cc25a81990f012e2e26581cd16f5228e12b85cd06cd04de09b853511452e2657f876b170f2a5c50c4ad98d1215bc097893b0d16205a225ca5314aa2b62224c44908961012451c13717a202142788b6d11462e1c0f088810d36175c3f78400970f228c5aa81e1026e2f442788257140a22e42ae85cd152e2374550805d12d2123416b81bf0d72251c4284b838b8a279a590c06100be15a2550c1cd104a02d459549698b9a13c402b805d1656123416b80b7014e0fa2451c137010a2f442788b6d04ae22e42ae89c913a21d3c5aa81cd1656220434d85d70fde1e542c1850e901f173435c413791461e5409b480d84ae217c309819902fa1e061408684826f04dc3c0880d101e15740f08b55108221240ea853d12930f2441248418fda1fbc200480f8bf6078442487ed0fde1002406c13716aa20340118021015e0e72406c80d0aba0732406c2571655200e2e5819f056d1eb62e587ac8f930084057839c8f6b216c4d285d08f031e0444081370996157420489d1139222e43da8781110227444e488b90bf6143c42487ed0fde160a3dacb55079214f40ea88490a1e1fb43f785828f03157409b84cb170a095c59581cd16a904de3ca81368e9f02bc05a848a8b07219442b83c1152e27ac2008a8b102e2ab4579891e8aa336c44208aa686630b5c02281d10f9206da09bc05d012e))) (q (q (ReplayFast.packedGroup 6 0x130c2488b6d010e0cec1a680ab0eda14fc245866f16c211642b584af02c5130e487890b0d521a6c0f6864b13922744440850f10ca215c1e083630d5607dc383870f152e13845328683116a24b455681bb0986247a1b0c815132e26b44d7853f09c612445b6833b069a0774030805d091a0b5c1b080870eee058455b4263889e098a271c9c913a222043ca8a9709c22fec390416382c6138a261c8290b75025e5aa825707f6130c34d8acb152e1e542f2881510be1b3439c843f0882025c2e6855d09ce0d0c346819903020a0416180a108c2202a39cc6d50802265c390c9c913a226ac440850f10ae0f0436a869b13d629942708aad115e24c448f81b5160e1784325882902a5130e34d8acb0aba2a5c3ca89c913a2132c440802f087212ac4c884b109460dbc36a850f019a1b4c4328857012e0f044f584e109e61aac45781ef036a16bc32581f7031a054c3a8866e87f70fec0f084c309de13c434d86610daa1002261c3fb03c21a6c2618b770daa1002261c3fb03c2095c2f284c313351796486844287f72d5425f843909560eb425884a307f6033424686cc8a7f14fc20b83ec898727ac46d88dd09850b8e25f843905c50b2e2f282ca86571d8c4f88a18827312ac1958138811b104c20c808c8dab220436a46f58fde1cf2379c193036d108e227842311f507662eb834903b11b563f785d68d071d9c52c84f28cff1a04595466183aa139a2bacb2f0855139e248834310f10d461a88b8289872d34440869b036a213c362873d12722b6219ec93b02a50b7e34b833d02a5023604682de87a72c844dd43cf86fe103a1cfc9ef0ae9043e1e783d3021d0d8e4928927102d054e3458a1f11c20e7a06dcb4b10c629a2017c02f074e2d5205bcb57121a2d3457488a70afe15dc2ea825901520d3c0e6845681072d5c3f28362805f00bc50288b901062d5c5748817121a13e45ba8a250fee1fe4057c40114c900be0418b570aba24340578b4d00be1324054834f170a04d41e2802f089e02d65b9863908be096436740af82a6017402f80610aba2d540418b5701b602dc3fc81cd0fe2096448688b91042295452984f908be2c24057844f053e1b3c35480a1014e000426181b6815f294c52a80af016a1d3c40c8335135621f41dec51508f2112a14fc44f0d9e02ac05081b70d6e0d241a1860114122c820a9c55d16aa020c06d80b7039a22e409b8825089e1e545ab87f104b224344108ae914aa294c27c845f16121b3c05082b10d6e0d0c33f832d138d036e0418b57121a18e205bc4bf016e0f345a6805f045e0d3c05481351696218c0418b570daa0ef42ae8b8516e61e542e882590d6e036c186864f072617b4000845f04a6035a06dcb4d09ce054a05bc08316ae22e44108b7d1172020c5ab882114b613dc574866104b2036c21d868308be02dc14f81ef0a9d0a7e0be829e816f020c5ab8b55075a10ec57484bf0aba22e42a781ef016e12d2341c083121a2d5a2a3c5d30d050a7e25f805700ba086c0d98b7b0166151c0408b9f053e084405086f48d070e2c4ac467588760eb40d9466181062d5c486863881b72d5c4ff80da8cab218c42945c583aa17fc29e45a1847a06da190c34f06410f2e1a483430795166e02b840a8b1f015c204457996ae18b4339454f952e27cc50c423b899613144cd41b9847606e2295c23b04722d8227bcb57120a208a21acaaf16c50bae1758b568797218c3004399869207660ec8398859f0b3c3b642e79d5e286c7468f57156a3a547688eeb0cba01442a742e38da612ac25142dd85ba2a620ecc09f14fd025e0ec89e0811b0b9c17181b68107020c1d38b548107025c0468b4d00be157404185fb0b362d5429588630f2a143c2e8834917ea2a82041c0970b1e16840468b4d16aa15e45a5855d00be10e404188b9104a0f2c21a84f68b1f025c21c808d169a2d542bc8b4b10c6157402f84c9170a24443ca855713ae143c2e881cd069209644208b2a8af3017c2ae805916b20b5c0e889490a790f1e246853c84c7064c1614097812e0e9c5aa409784c602345a6809716aa14ac431855d00be13245c285e517a217ec2f781cd104a0f1c1e584150af21e5428785d104b22fd4595458383c635622bcc3490682175c3308259163114ae0468b4b079b2d3402f834f0799130e25a818103650f2616f852b0ed9098e13183a716a9098e0468b4d04c62d541e484c30aba017c04288b9104a0f2c21a825709ed149e34d81b489ef0d3c550443596b213c434d8863140a14dc2938863152e27044d6890f03da10043278683061a176c557843509ed149e2ab8401037e1fbc0d9881f14cd13de4978816898702345a6808509e2017c2ae8675078e20920a8c655061a0544261442d8d6a10d4356889687932d540468b4d04c62d2c02c80c309190eee3ca853d03aa222a131c0970d9902de0408404810f098c043408d811a2d2c05b8911135a160c0468b4b016e13dc293855d077626b41e4891113361d3c2cd858f0bca17bc216808d169613dc2fd886311021e54287442d8af21d2c412822708c22d5401880ed085a1b3a2c1caff0e4115e62cd8bd100ae0174198452783b2074416b44f7917202341dd83c9016e24442ae84f704ae11045e48527091a01742bc84cb0e96102423086cf058e0b241588b548af32d2c4d6899a8a4f2b2c5be89eb102d) (ReplayFast.packedGroup 6 0x1adc1a4834304e9025e03d8a05169601645ab8ae916aa00bc25588a710ce13e448680830baa15dc12c809706fe0e1433a806b00ce146422788e5016a0d242308533169600bc25f84a30f2a148c30083e51599025e02c807b140a2d545a584ab114e00bc28c8b5500b22d5c27c8b0916021754574890d0aee09643fb87f9097e15743ca80af048a20ea03dc05916ae2d542ae807b012e24345b981cd04fe0dfc22780b5014206dc35b8349068609d213fc059012e2d542ae807b16ae243431c87f70ff2073427c8b011612117c5b987950af202bc26582450e9509d65ab890d0c721fe43fb84f916022c243ca8579015e18044e48aad123d091655681d9053d025e5aa8059169601ec5ab802f0aba12fc25583ad012e10ec28c81dd0cea12d40cc8181121a117c35081d9036d077621b83b2812f2d5c3f88a0c80f7096450640598aba025c5a6805f0992077402c8b4b00f617ec43187951115077612b85cd069e02a445286b70ab604d204bc0591696218c03d85fb14e2095c34b8b55012e15740e6879502c6143c0dd8349000a2caa0ecc413079d058e54b89eb0d05025e5a588630f2a222a03dc55d02c62d3402f84c903ba2d5402c8b4b02c6218c0de807b09e213bc5a684c900be1e5429b888b078a018c20a86fb012e076203dc55d16aa01645a58163169a017c26481bd135a218c3ca8a97077601ec0a8888b0a862b2c42f89eb0696054c2db8b8303861ab40e683c515561db40db8897062a1d241e441dd84ae17341a780a9089a22942ad813483b313242ae879500f6222c1e287770696233420b8b8305e5058e0ec85cd00b21a5c5a5816309e2281412b886314e22d542ae8a97039a1a0c0a981bb101e001416b844f00ba025c36741d982c601640ec8a050d3622045a5886314e21e5454b885305be1fbc23b41d982c6281402c8b4b10c629c421c8697101e2a5c0a941bd921a20520b4c3d70cad058e02c8b4b04ae218c5388a9715961a5c4f58152821f095c36740b3954a2702053c6a5112d021e22682b080f70964536405980b22f442f780870b9a095c5aa802f0aba073403d834916560084209837f104a103c02e84bb02c6029c22d83ff03a2066433c868502d209d203dc55d16aa073402c8bd10bf617bc2fc8087079a173412b802f0bae06f44e7807b00ba043c0e881990cf21a840c082b1016606da03dc4cb0aba07342e68257059620943a58aab082e10542118b2b0d9e1a04050809708b216dc15888a306d61f9403d8428837b15740e685cd04ae0b2c0f081bd00c21acc367808d089e0dfc20784bb11f614fa0dec55d039a173412b82cb104a105c20a841308462cac36786810b6e025c45187f90fee10020b1c25705961b3c47d853e81670dfc245405996aa016404385cd04ae0b2c017855d039a02cc1a48b831656104c1bf8825081e017425d848d014e1b3c47d853e816715745aa81cd010e016427784f10cc228141e682570596175c0ec84cb139e02cc0de805d02c62aac57485890726113c3f288af08562e1a0ecc08700b213bc27886610bae2d54171802f03c215740e685cd04ae0b2c29188dd11b614fc1f68393082a104c595844f0d021b3c3bb80ab08c2116c1e940b3899613c42e68257016612320b1c55d039a173412b8825082e10542098b2b089e1a043678777012f118422d89ba80b3021c5aa802f02c60d241a18de7005e2d5404382570bca2a5c3ca85d70a1e219442b805913d615740e6825715962a5c1e682cb099627444e789c9078213cc40b81ef115e05f429f810f037a017441788251556250c20a867e80b3025c0ec88dd11b601641a78393101907666738b55010e15740e685cd04ae09fc0438ec916aa15347468d5903e607c40ef81e31b6e1e7c57e8dbd10b6271455387b71d323abc50d83f5001618fc148864d07ae19646d4886319a610cc12b85e51596157454b83cd0b9a3d5c4f5868311c239e45a48e810ee62ad43038ed113b23bac58d8eff0c420a0c77d82ab0f5e199c04b88dd11b60e4c7dc885f0d9a10e421f84411e0e12b47ae8f73048a189430f8edd113e1174367805d050212d20b1c55d039a095c2e682cb17062cac209837f104a103c02e84bb0a7e23ec34286cf0332029c1ff410f8996173412b83ff01670b5c05380b2812f27ac42b886516aa00bc0f089a114ca10e41d6843b13462abc1b783c114ba12d2043cb55005e021c5a6805916ee2d6406183ff03a2098408785ef169a13245ac8b7700b2017c165855d039a0f14555809703b21fc43ec83311631043e0e88b4d0992017c2ae87950a7a0f141cc888d0bae143c3f8886310be043c047828d0f8e0ac204bc417169a132402f876d028a0c9c1a083c90b4e29fa043c881010e17ec36a85d70fda100404380970bf617e40ee8087012e17ec0b141dd89c6265a0b1c9c913a2220436a890b0d52143c43288570782175c3f681ed0c962a5c4f5844914ca1a0c1b186ab116a24b455681bb03ee247c36088290e2d025e44080870bf6175c2fc86d50fda10040f0408784ae2d542ae83fb012e13bc278869b010e263440a816316da0cec1a681dd00ba12340df840082c71b54200408796aa025c27784f105c62d642ae83fb04ae2204165802f06c22d5404b84ef09e21a6c5ac8a050aba0fec265825711020b2c0178911121a07b43bb81bd091a)) (q (ReplayFast.packedGroup 6 0x225a066cb530f2a0e4c1ed80b516a22d2c1f780cd01a2123431c43ef952e2a1c2b385590b4a16241f74559872619ca155c8bb0555083e396872b0efd06465728724830b2ab45b141738ace1d643b885770baa09645a8834305bd055e2ac838b081d01b650280471316264c5ab806d16a6034c07080df01ba12345a68a971696225c396872b0d16055c54b872f0e5a1cc43958aaf155a12240a9819102e5055e543815709e505ce57c8b6282af1ea43d585da80db2d5c5028b5511b623744c8849511be1e545a881850f6a095c036879511ba236c0c283db16a228145aa849511be0d2454b859680db175c287833310c621945a580d1019a123454b8a870ace2abc03680c9169a07040b986d3041e024c2028061077901b620081571642101420480930832104c20b84150da6113c036806700d60a6410085b70b721a022cbcb5704ae173416f802f085b159c543420f940a13ca0c2cb57140a011c4c5899301a603745a58897169a1cac396868b152e061442187010ade10043b184f2830b237c24a830105ee281407080df091a1e5454b8a870ace04540698047131603745a68b4b112e1cac396868b16a2264432a8b2102ae1004502817309e504562028201012601ac1594047808e2d4203cc42d1695011e02382591326095c3394047808e045410780790bae0d240238b530936264c25088df11ba236c3ca83db0d9a2d5424a815593fe1e5454b8a870d1e159c16f4079808e083c5a9849b0942237446d83930d99011e03c8047041e2d4c0aa87e1080101e61078b53008e216c5334047940a083c5a9849b13261284023825911ba236c12b807b0b02175435c40478b4e011c1078b530122125446f88dd11b61e545aa818500f2083c5a98795140a165c2b3855d152e2a1a2cbc185041e237446d8b530f2a0f6c5aa849b0942125446f83ee80f32d5c1c98a67016a0ccc5a58079052e1b4c1648093091f0ac41d943ef873607640e68b2b072619ea0c2c20f11ba236c5a9879507b62d540f78a051322264c24a88df097a0a0403d857d152e1b3c0c2802f01562a1c2b382df01520d240b183df02e304bc0dd40478b4e083c24d898b1326128446f88dd11b60fbc5a9879507b6281425e807b0afa0244247804716a6281425e807b059205c2023c29b0d9e0ccc050804687df2d4c46d88dd01220a4c1998a6707260e6a1edcb531116213c43183db169501ee03d8b5682e312f45aa8a0516a61254247857d008e218c5a586d3010a024c28c83b30826113a023ca9716aa2d4c3ca8a670a1e222c1f78171069222e422682b107d6011c2cb45a7940a083c2d385670a522d4c3ca8a97150d169e035806700de01b40e0820f16a6024424a88df08021e545aa81550ba213641998349053600a40ec844e87f708a4014897a841f034c5a5820f056607043528400876710345c0840e841f034c24d84a107661254250899301c2037c5a880d316961a94128809301ba2d3400089911316237c1ab840116aa1d8c54b8a0516961ab427989330d162df4538833310ee21bc1fd848d150e159c557840f0836083a1fdc2eb144a1e0c54343b384a22d2c3528a9705460fec45c83b28b432a5c0a9457996ea2d5a0eec8770b2904565a78115005e1a944b98b52822b2d542ae849511be2d3c0178b530b8a10040e082b3022a07722adcb05149d14fe19988630ae514de7bf8fb714590fde1998a10847b334c5a58ce7169a0fdc3b98d811b061c0c11e81588a6322e440b452f8686089a285c2570a5d089e113822900ae1bca014c229005208021ffc3ff1509139e2b0805f02c223c2271c9f3142d0f3e57483ce89c32d342648134899f005c00882d70b9a11aa261c4cb09162e0420644b58f2a2d3a257c5d5161e16a2251c7f50e7911de5a785fb16a600bc5a8437d86e20df2181c0ab0606200440286ce883b3bf42564379832608a403e868480b723d4204805500b606dc1bc81b2806300c420e445d921a135a22dc19f069e0b0a224c79b0f3a0db221dcaeb12321f3221bc3c1154a0ce2211c5cd0f79101e2b381ff080a05865e18406828b05840a2814687ff304c54143fb91ba1004266894687e310044d9402d8f6200b2133cdb10f3e372c133433796961ac44d6833687cb07944fa423d847a2d421e9c3a516a90a3e12486371aee2bbc6d9828f0eba0cc21e7cb57121a15da1ddca9715050eb65188f68846b142c11a416582ca18421ccc6bf0add09066c08d8316a209042d0413381561c54099436f8326154a1b1cb570fe21f021b0cb571232133a1a0cb571616254219dcb53063609443be43399356223a198c2490c6e35dc577827707ee2c0c6d4850b07ea185a017c02f074e2d52171cce703d10b7e35b81d916fd0b2e55683f0853f067c298429195a60af2146cb1b0c3d08ee19c88ec816310240588404816f0e0428640b590c6174202cc38d080900be2ae8b5500b22d5c01780b5169a26b4486823b078a104c4f680b684ff22d44e9427580ba06ca122c8810fe2195205ac02f00b22d5c5aa855d121a20ac0e681d9048a18e405a82590d6e1e541e5424596ae243444087f1159e18bc3c98654812f12dc44b402f805e0f345a5407b872615da017c059169601ec5028097114e2d5c574890d0aee00bc5aa855d039a096412280b50826148c1f640b5889e06dc05080b4848b) (ReplayFast.packedGroup 6 0xcc46ac408585e20bdc17d8301018a2d2c06980cf0196031c5a682730cee123439781b3010a239c1828a0516a2334c7c580ad01262d544e7899511ba0004598839b0afa16dc2dc80eb16aa033c06581b3010a1cbc5a882f705e21bdc47580e90792159433a40eb80ea3b2412485831ade3ee414d843b01d6047415840eb969a2d542a68e8d1b5218ec66982490c6e07c46da863d1cf2099c323864d07ae2c7c4d78ce71e0e2d2c1f683eb169e3564075879504ee33ec290823d08162c0c10685451b021aac198849482ef2d344708a2102ee0f0443e812f16be15c224ace8105cd10ee5aa8b4d139e0e241d98b4f0f2a2a1c13584b308ce0ada1c4c2b1011a013402980410e3e15941658b21040101d603b829b00ea01f41154273939e28145ab89190c5a2ba4139436196ae1fdc1a0433796ae1fe41b04295969a1cc44e5857082e7216459b817284d701842b3820082e7156c54341259d021d32085c9991812265a062c0c50fca2d5c3f187e1107a211c09284f109de0acc0318491169a2d2c4e7810a824b2d3c06287e30fc228142008a1682170a5442840c5940a03145a580cf01a6031c0658b4d021605cc09280c51696031c36d8b4c824b2d3c4698a970d922a1c2008279145204920b9cb4d139e1e6c3ce86db10a1042e2468a050681031642e8a0506020bec17b864b04d60cdc08584cb139e2d3406380d901aa123439c8173034203120b9c9891812251420086a30dc205cc521896112ba0e22085c10b02050e263458a48818b2d443a889bd103a031219bc2fb05ee13b42758063169a16945a8871b0e9109ae3ca8b4e82170cdc48080dd169a15641c48725021609aa1c4cb690e0a2d44396872b0e4a273c24a843b071207042ee82b301260ecc31485de871306d436f8388866f217406983368dbf1b8c0fb455981ba2d34392879b04d50b7636f8b4c824b2bfc2ac84f314421d9445782dd048e049454145879622221455785868e87037418082f70ae215ac2658061022910ee04c830105f60bdc3a78b4d01aa018c21d8535140a237c5a8806b0382009c5ab86770ea22a04544879d10661b4c58a881d048e22fc3a187fa8c97192c5ab47518ace22da3a7c49f05511d3655a8ed08e9319dc01a88028e8b0e94247473f87f61a1239cc0d506020bdc217856703fe080403580630e5e024c20246558f2a1952347cb4b135a2d54486868f133629f4265837f08260eca397c099004e06ca26acb57060a0bec10c85c9169613542d4407780ee01c411547258d461ca2390c72b12da2ca238bc12b06191c562b382de8df7240437d470f90560b7a1eccb5713fe0f62380c38509851bee5a589ad139e0aa40ee89a08def2d5404782b111d507de46e81f68de735bc5a58cd10f1e282a36ac56710490c8e46f862e86270c8c18946d3833226f2366c9eb109900e65ab85d504d216c2016c0cf007200b2115cb5104522e0411540d196a61e5436488db11ba034234ecb530fb21a72364c79507fd1afe36483570d7e23741ff46c99402236c54446bf86ae0fe454346ab9d1a39e44d846a9969a1b2c4e788810ae11a765a9879510911a5638186f704811a3612f874c8cff1fc4448467b9242248c1b6835710f519d62f98b828ce71e540f2897116a119be0f2879516a2270c1b4464b93e6192a330c3fb032a06da325caeb04e518be264838b11e1185e5158f688c231da40db460d805e2d3a01ec03d0d9d16ae0d0868684cb2d4c13285aa8c032d5c5a384d28bf3334c07d8cd08bdf0bec17882968bb7095c595422d869e017c116417f8b7e05fa0a4cb4b135a1a9404b411d84a20c6c3b0411b823a046c0a48b491699043608e810d02361e2a2e2c17b14890e460f881f31ab10a3e43a8390844f089c5a84235846a0cc209cc3a5027105460a88b4e84d72404403423b84d60a3a016c01100590406080823a87ef218c1fb45478ac2151a2dec6d516a512ce2598b4c8b7716f45ab45a7967a2d5a2d2c8811299162e159898484e72d5c2c58c0b0aed0226220827301960222251c923094504ce1a4813280b3132c02c459791162d4a059c8770165095612a860c8b13241c3644559920e1d12250c00f0d290f661ec8b5687df007400c824087b7008c00f824087330e945aa43918f3a091c3cd81ed11050b2e1a48881056d083e4e88aaf001100ae207802b080907760368b4e82e71a741cc415596ae0e3c1c8406f80de25da066cb4b10c6290a05ac5d513da2b72036c06d019a05544f98a97008e2d4c1d5802f16a1011e4c5804711ba236c0368155152e02d45a680d3112e034c5a5872d0e561dfa0aac49b09421b3205ac49b094203740648b5316961e5405a83930d99033603688db11ba126c2508a7502aa01b424d84a1019a1b320aacb4d01ba03245a98b4b016a0e4c36640d18f6a2d4a066ca75008e264c06684a3110e10043bd88fc819b29bc46d88dd1326237c066839316a603440aa8abd05d5055624a817316a903460668ac111b623741c98b5301a62d2c4c58047112e2984537872d0e56054a066ca6114de011c4c58993019a29d453b8993092a237c5a8867b0ce62d5412b815516a103365a980d31696225c0688aaf0199034656e81dd05950336556819080db2d5446d88dd0936264c250849511be281403680cd01a603745a6898b008e01b454b8b4b041e))))) (q (q (q (ReplayFast.packedGroup 6 0x67c18082fb05ee2d542b0822d0ba60adc3f3809d024e01f404288df074e138c5a7410d848e27ac54b876b142e2a1c43d8a1f080228a44d2894481d73a343db8e990c921d5c1eb8a1b1dd2197402886651dfe0bd43d78f711f06144c1ee824f15760c7c7bf8f6d1eba12b477d81251dc900e64d68901021a00e408b812101a6037411e892901d50486352803b060a0bec1548557169a236c46e840101b22cc40e08612821b00e44f58b51091225ac4b3810d0552266c5a689cd129618340638a43107e21644348173155a0cba086c1170256034c06e8a43169a20e439682ef101103ae06980dd0072045c01d823d05f20c1417d82fe807327ac095803b060a0c0417b8329120226b40c18489097a2bfc57480910d5a00e42f781bb01d61442057c10d015e031c5a582210d362d3a057c901052a04ac5a686a911021b2c4e7812f06522c544b288bd02da06ec18c881b02ca28f40578b4e821b04ac01d830505f6034c06e810d16960a5c56588b2821b03745a682fb060a00ec48489050b5212bc15a82a31102034c5a5812b06020bdc086830500760bec48285a6821b0b74030868713d6240c5a6888116961624135810d0b8a255c3838b6f024218ca16ec9eb101209fc5a7415182a22d42152c8610b5505b65a686cb110205b214bcb4d096e1aa20b8c79510a505b635489cf02da05c2090c30d02420b7214ac7ed0fde100414a80d301ba1bec5a6429592021fb44ca8221139e23ba142c77904e729644f58a48844326b42c48401021505de02f8b51033605462b082008257058c5a740c58f962d3a03ac06103421a1a01dc0c5140a0c0417d82f705e200ec5ab807501ba246419b836106820f642008847097a042c26485090e7214d43ef410d969a22045964085856215842c7861080eb2d3401d8b571232273c04289ad00e902164d088db11ba0e4c506406785620e04205403b969e00ec03a8b51140a0c0417b8a970f2a019c46f82a9020600bc5a684cb150e017c2b384050126162c038c06b0401019e03a803b135a042a027c881112500ee17880c516a200ec47380dd169a021403a82fb05ee04ac0a88b4f04421a2c14b869905ca26e402782f105f603145a88075010a00ec17b80dd02562d3c0e28b4d0442295c06d864f052e0b940338071056604340008272809f0a642be844d1102013c41389d502ed09ce2c485268443239c011801b140a13cc0f78221140a13cc3b181c5097a15f44708a21089a036c457858912390886227829882a3218c5a7412b838a2d3408b812b108a20e40a8412b901204ac06d8b4e807700ec110423d969a1cb40898843107a1c5c404422180422d445aa84bf06fe1d12086c2fb05ee1a1201dc0dd01be038433b807516a2281418082f7007606dc0868221162a03ac00181bb02c62d3a086c03b036e000c06f80e10cee0374246807516a22814182830105f60bdc173810d0b9a0afc0d0806b05661cbc0498273047a2934345828484432d343658881052a2c5402786ad0e421c8c41484cb13aa209c030862302ee2d543a282b1074a0e3415240eb81d60882152c4090ace293a0bbcb3713820f02086cb4d091a2814166810d07120a940bb438988721ae2086c00311ce238408642e7807606dc00180df01c219dc06e8b4d091a01d450283050baa0b9c16684390d720e2435c827f169d0e26473810c85cf17540db800301ba037c03a8b51140a0c0417d82f7057e068403582b30e5e024c13989810d1608f4142410d969e058c0868152852f295c52c868b021b12dc361810c850b1b7447484c284e7015c139403b96a20bdc00c803b162a176a01dc03b00322d4417b85db01be038433b8a050442070c06e8b4d16a20c0417b88810d960a1452c89811492159c4af8b210402012c1c684bf08090a1606e8075169a1b2c440829501be0214502830105ee06ec25b8809025e04ac4ea830d166e26042b3826b0e86012e035872e80770b240d081c301ba2d3403a80c5140a0bec17b82f1050a0bec0d0801905ee00ec02582c111ce1de403a858901ba2d3417882fb140a031414b80df01c219dc3bc80dd169a22042468a0503de019c27982b314ae28a4519800101260b9c54481290c650b9e5a684b7101212e42b584cb015610e42394297809212f447084b70d510a1614b829b097a15f40f7806705fa0afc15988810b121de43bd80010376202433681b481d7068407542738ace0d1c018840a847b211454388e682ef04745a78a970f2a2a1a08ec567005103ae45e8a57149e159c01440e98aca0932042c07501a6031c1548b4c80eb2d440628a0506020bec17b82f11696033c06980c701962d344e78273091a161c04281c100ce01ac47381e11202237c46d88dd08022c7c36389ab134601d445c817712761ca442188470ad209ac5434075969a1b1c1158b551202273c5a58a0501d215f42dc8075050a183c42782be80eb01d414d838908760fb45a78795150e148413582010966100c16f40e988520a4c03e86f6810b24045a580cf019606cc0568001018e2d3406982730cee161c2468f8b018a36a431d8cd3049218dc0f88db50c7a273c6738f07140a0c1458f899516aa39e474688dd0a9a2cc44d589a31f72239c6b7858304ce191c326839b097a238476483d7010a07bc2798a5907822d243288a0b1606151435582e71d02) (q (ReplayFast.packedGroup 6 0x7de00485cd16ad067608c80df00122d5c070848d140a00ec5a740fb8d162d02023c00916ae03ec070811901be12345028b4f008e285a0c8ce8112a63a6c32486531f1610cc55a862a81f7046418280fb1696175450281e109ae237448881ed0d722d3c0bdca9716fa02ba07dc00916ae046450280cf018e032c10c848d01f62fac0bd8b13155a2c1c44081e114ea236c46e884f10a62d3c34d885703da0cd20bdcb4102f6078207dc0090232175407d8567144a052c5aa417b91b62374427817b08022bd450985ac82f7295c52c88810d8a04bc0dd83df121e1cf20a5ce8d019e2d5c065848d018e339c01c82190f72281418082fb05ee012c095c54d0b0618dc0f88db70f3e002c31e8d6f16a23e2c7b48fb91dba39e45a78a970f2a21ec53e86b709022a5c6de8f0708663d5c0b184f302b21dac3b18da903da36c476484d71b8a334c505824a81f700245ab8119140a033c065848d169e00ee54b837a8013002401d8a2501f6034c0ce8b4f0f2a08f207dc119001200ec2ea8b4b0256296452b8a25029603ea0b9c1af0e6a112a0b2c3bd1699052e46f8b4b140a0c0417b80dd097e2d3425b807500c204542948129169d01d606e803905f608b42b1806b00e904ae01d8009144a0ec45a7407581562ac201dc00914ae29645a8811906020bec17b812b0076086427f85051696080402f8b4d096e057a01dc03b023200240a582f7084201d408c8009029610840d0803b0256295c52c8a0506020bec17b8165007604640a582f701ba26542138921048e0a942174165969a12dc1168061040214a45768a8910aa211c3ce8a0f0bda2b7203acb4b019e034c0658995084e2484123842f091a01d201dc03b024904a654b83aa8077002452c80dd169a295c0698b4b096e037c07081190256052c50282fb05ee00ec246812882bf13fc282820100c208b2094ca050cee10840d0822d0252057c42187f10e2615c20afcae915ba05ec48a8b4f152e2bd201dc99311b6237401d412b8232164c27c4075940a057c4908923048e06845a88a8b085e283c03a868713ca017c095414b8296164c27c415f8c5a16020a5cb5105f60bdc0a58b4b0ace06f448689ad134220ac46f82df16a9052e069812595d22434092412b9086211c31687f708f214541b6868b029607da004c119140a0c0417b8009025603740af812b16aa2d4417d82f70baa2c3425f83a502ca159c16f4165961a2c2458085d5025603745a680d3169600245a88119140a0c0417d82f7075e22a42828151053e018411687530d661cc44228ab882bf292452884ff0a0214145568aaf04d604740c8412b8012057c5a88aaf15d207844868a77133618b409289ad134626ac5a583cd02562d3a0afc3af043211745a541258c5a1c9a07dc90d02e5012e5a8802900960732004c0fb0232088410781a116a2281418082fb05ee057c0b2815f00120464110820f00720c0417d82f701ba2d340d08a05024a02743428295150e14a403a83fb045a0014396872b037605d42794165837a2d3c0b683ab005201d40d088ff09ea2d542b488451086059434742958f2a2d3a0afca97169d049625f8b51140a04945a088810a06057c0a8418f898e2d8207dc0090232088410781a1140a0c0417d82f701a6031c10c80f901f62d045aa809d0d0a13d4115807d0562063c422879b0f3a15c41b686e71335063e4738b55140a0594543852307cd002608c8221041e281418082fb05ee2d2c06980c70432293c27a8009108a210c11e4009969a00240d085690ae20184100890d133618b40c78529135604ac5a7423d8196033c08c8a0511ce2a1c2468a0c841f068418082fb05ee1d4451c826b041e15a405581bd056d083e4218ae9140a243456e419185f62d3417b83010072034c5a58191047a12fc114888107a60274342807d07f613741bf820e847b15a405582b70c862d3a116cb4d0a2a158c05582ca832328142d1843d0321088608c85d50b2613e2107c84b081d06465a6857f0b020644421851483bb070c23c82b1171d0676562862c830724440b9c9ad1335059646f83a715d9046608c8b50824f0bec3698062823304640b2812682db159c2ae83aa82cb0c1417d8acb0c1a24344cd862d0e4e26b44d589a31696031c5a6820f169e04ae58089f3152e1e542aa83bf123e21f4429412782320c1417d812702321ee431b81f1001635640f18db70c7a0c145aa80390c1a2d3c3ca8a9703c23a3446e88db1f163b2417d885f097a3ee42a68e791e0e3b7418082f7135a26ac4d18b4b19a6033c0638219169a339c7b4843313d609fc0b18555150e2d246b78aaf141636cc2a0812b14aa247c30981990b5e08ac212860a825730147ab8a1f14421dac3b18939126236a40da8ef30ada1bd412541278bca266a092c439087a21fa08cc30501a62d2c17d81dd135a17944d040af8ec6287a04ec2c90d0900ee1c98580807302bc01d830505f60bdc01c8b4b019e034c0638b4d013a273c4ca88dd11b62d4427b8b310c261efc2e6819908ca0ada04ec03b060a0bec48c8442807302bc01d830506020bec17b8b51007202745ab81190b961eb42d88281033a23e42c54121833e00a43d688030082198204ec09d169a273c0578b510072067c095830105f60bdc2e98561056e0afc0a880ab00820fec030800508dd02760578b510072) (ReplayFast.packedGroup 6 0x45a789ed005e049451b8128815f12fc0ec404b897e1d1200acda907ea1472000cb570b9a00045a580d3009607842008b4f000e00045a580d3018e00545aa80af13d62d3401d869b0ace289c0a5404b80722d5c2e682f70602001c0008b4b01a6031c17d80cb043200545aa80af13d63a346738b4d19a60924487899b169e00ec54b8567144e012c09588810fde1b1439e812f0d120cf2057c2fb060a217c17b830100022d2c0678b5101b60bec182885f097a00045a580d30602033c06389eb169a2d5c5a888810f7e110c3098679018207bc3f786c50d7a0bf45a7812f015d036e309867903321e02057c163037500565a8860c800300045a8802f169d00065ab80010872060a000c0010ace27ac01d8b4e80030c143df8b57060a0bec0b2815f16ae15f425e80fd000e0e3401c830105f60bdc5aa8119022a00540b984bd13d600045a78a97015d000625e80d301ba046408a800101b62d3a0b9c12d0f7200240258b4d19ce2d3c4f58e8d16aa05ec34d812a82cb1734269415f800e289c4f5803b169d036e5a689eb10c6205c0b1827f14e2036c25b81bb0c9e1ab425281b512561aec2b788430ae104665ab857d097a27ac18082fb05ee0704035820100c204b406e8b4d045a2d3c395872d0b4104564f5849100c60acc5a6812d02f62d3a07ec007060a0bec51f8a35022a2d5c27280fc822b00ec5a740fd96ae169c2e485a9135a24444cd40e191be18ba03aca17106e1952038c9af121a266a023c029136d00265a884c900be1014038872e800f0464502830105ee00245ab815f0232011c0038a5701fa0384002800916ae0c0417d82f702ca0464023800714ae038417b8301023200245ab804700ea001c08a888114ae28145e78a49149e06843bd875104d615a4362840103c104564408a57140a04544408b57060a0c0417d82f70ace1d4413582010ad2009436280c1140a134c25e81e114c2238208aca4f14a213fc27684eb0ef6080403180610ad21b1408a41658d0a173415b80a107f5057e5a680d901aa12345aa815f00d6018c049815b00762d3a0afc75100762d3a0adc4c9080d04b60f089ad11ba07b44cd40fd940a159c27f8a4e81c328140d08505149103060f08a6305ad001e0048b570b9a0bdc0048b57000e046450283010182036406a848d0ea200ec5a740c185ee0bec0048b57000e03f4060887d035a05cc09681af14b2011c08c8a05060205942b886c10d8a1a2c070815f0cda04c413584fb0c6617dc46d8b6e825b173415b88ff15e103f600380750f7218dc0f8800b1e0e011c0048fb916ae046450280391dba3d5c182830105f60bdc5a88d6f0b0636dc31e80fd0ace1d4408e826b045208047468ce701da009409682f70602001c0048b57008e03f41358751110215a436282fb01da01d408c8a0502b612dc3af811482b72d2c10c8a490ef610040f0412d9b7a1a1418b87490f3e17342468f6914922d5473c812b0c8e2d2c66886f30f1e037c25b893709a603140ba8545097a360c50f8789152e06441438d5b0661045620081e081fb2d4408c8a0506020bec17b8a4f14a2086427f850109da13ac5a5820100c600940af87490ef212da060c119001201d400380c114b22d5c50280e100762d3a076c5cd0459038618082fb05ee14a427884ef040212440318061004a2d2c24684b7028e0c5a060c7b90c6e07c40058b5700720c1418082fb05ee2abc2c18db70c7a030427884ef14ee12444cc86d1169503065578b550a9a39e42b3820100c21d446738e8d1ade2d441148a291456047452c8b4914aa294c5ab8a051f16173411684b719a6282c6d985410c8e1934060807d0d0a2d3c440869b142e27f459040c18a9a3ee476e89e3033a242c19a400780122d5c2e68047023214140d084210ace00e417b800916ae19d46b7827316922abc5028a4900d601d4182830105f6001c02381190a0a06841398421140a29240358075096e2d54076803900ea037c5aa8047023214140d08273096e10845a88aaf0ace2814524830105f60bdc030807301c2209420d80fd07e60ac426483250c062b4c05080c10d9e121c44088c30d8a078426b89ad051e0b842d9811481fb046403a806b008e14140d084210ace01840708a0514921014049849116fa2d3a076c0ed025a018c049840681db2abc0d087530a2a158c36888451086266c4cc815b08020f845a740079696334c06780c70196124416b8ce70e5e024c2698a0b03ea06bc003887d02e615c40b280ab00c20fa42358347104a03f425d80ed0b722d820fac7b90c6e07c42c18db71b6615040658b57019e12347c5806b0922000401c800b0c7a3a34557856714aa294c28281a1140a0c1418082f716aa39e402581f50a9a191c326854d1f723b744f1819c83eb064c5a8419d9e0e3d5c76481e1066a0cb41eb8a7511ba243c1f8865700a21ba417a8eff1dd2286c7578e990f12151458189a504f1045659b885281c3237c0f040df9222135a03ac04700122d5c08c830105ee038406f80d30cee2d2c0ce8567097e07dc0fa820f034201ac139872f096e04540308074841f07d400482fb16ae00e421c81f7033a12fc17b8119008e037c070867701a62d2c5a8830104d6047403a84b7038a0a1434282b709ba01045aa84590e8907d617d8119140a00245ab843903ee07d425e827f169d))) (q (q (ReplayFast.packedGroup 6 0x1734264837f122e00c40db814300aa04fa029c0351ab1011e3468b52808308246b78d8102e900d60f181df19ce09246688035019207cc5a88d6f169e35dc431837315de2d4c0e981cf1b020cec1048499093a09540d9838511a100e63d987a3150500de46d88dd02a900d65a781e303be339c1248cd110c62d4c06384c9006e2d5c37881f316a235bc1a7805f1aee2bbc6c187b30f4600e4120804703c6077c6738b5100be0924668886316a6031c199803517561a1c029831100d20102029cb5103aa1f7a023c04711be2aac5aa404793320ff4541871d02ca07f2020c25d076900e61248cd103be060c673403783e600dc5778d6f1aed00de0f1824919a2077c67383331b02360c5a88b4f10c600dc3d987a316a6030c063825f0622081c3d8820909920e141ff88df080900de431898f006b078c1248cd103be339c4318b53018e0c2c5a8402b84ce2bf2012c4bf05bd00762698bd106cd002646f83990ffd00060008a97169d000617d830500122b2c5aa8b510c1a00744d689eb0002132c17b80250f2a2d3a012ca8710f62a0c2b388df131a236c0e681d900f6176c4278b4f0d36013c2008b4d02ba1a9406380cd02a500765a7801d005e2d4200eccd300022d2c06980c7169a274467380090056132c01c8edd05f60c1400e81bd1102092431b81f10016160c6db863d1ade27ac7c58f0708663da47ab885f097a3b245aa8e79169e1e5454b803b077627a40b1827f0aaa21ec2b388df11b636a45a481d9109e099c50580c110a6191c581886510ae151408880eb1ab20cc200ec01d0baa173427c401d803a00240128b550ace2d4400084cb05f60bdc16f88df09c62d3a012c2f705f60c045a88b4b019e0c1442f8613033219e41408684803b27ac01d8b4e80132d445a78b55140a002446f83a7142d002601783050002132c00e8a970f2a1a6c502830105f60bc417b86c9150e21ec4c688db0802159c0d581bf039a0764004801d109e2a5c3ca8a0505f60bc4000888113921cf4429809110ca215c1e0844f0f1a13ca004cb4d00121d44049806b1199007600e8b57004a2d3401c85cd140a0004265830105f60bdc5a780371352010401a805316aa008c50b88df008d00d62ae84ef006900de01c837f169e00745ab85cd05ee281400084cb06020bec0398001003a2d5c0128b4d01260e342e68a050056132c17d82f7006e118415b806f03421cbc2488b7d16aa292c2b382de80e700c4017805396aa00ec50b856711be009c0e681b6808f132c2478041814211b415e403589e20452018c0a100820af2012c039033a049a00ecb4f140a00742b38129005e2d4200ec1bd0002009401b803500720c0417d82f716a2009c0238019003a00a402b8227169e00c441288df09c60e9c5aa40478996011c2c980530f85011e2658a410baa13e2013c37916a1009600084cb00720c0417d82f7004e024c5aa804703661cbc01281bd08122d4403982b100a60b7c2ea84f880a702842c985a30521011e035802706fe0c0417d82f7037a027439f4027804e164c2ea84f8804f00e417d8027037a23fc3de806b015a018a013ca05169a014c013804700020bdc26582fb16a201dc29a82df16a901de5028b4d00a6009c0238b510002132c17d82f716aa0b7c46f84e3169d011e33f844906c5009e00084cb00720c0417d82f70b46011c00084cb004e123401c85a308ea02ec20788df09c62d3a023c1bd008d014e00084cb004e281401c830105f60bdc41f883d00a60f3c0de848d16aa01dc46f81d9008d01de1ff88e680a720f448685a30c71011e0218b510e7e089c035820d03261c443978410805700ac2b08b5080572d442e9830505f600e4023801104322d2c1c5800109960c0417b8053093e037424d802b081e2d3402180db0e6d014e18282fb008e004410c8b4b00a6011c01c821916960e2c18082fb00020bdc1828099012a0c1417d8039008e004410c8b4b07160004265830105ee10fc275819f00ee151a04ac0110996238c1c5829f09d2067c2a380a107f601dc05e80950765014e0298b4c81330c1417d8039002208645a5800109960c0417b80ad0132010c07e847480ef010c06d8029017d004600b801116ae13ac16d4047807208641c5800109960c0417d82f7060a2d442b0817700ee2d442b0838b0002132c17d82f701c60bdc1808177043200045a88b4d05f607d40cd8b4f16a215845a584cb0c862d540fb804681c7009c0d98035037a0a7a03bcb570b92255408a800f033613b4250822b0a1a217c2d384d500ee296c07880e701c6237c072840f055e02f428d4115899606cc013c027022907de1d381d883eb0bdc1808b5102ee2d342b082191696000417d81f509c62d3a0fac4cb11be2d442e98b55169e1e5412282de82ef2d440bb8062835f19247468e98835b017c2ae8404833b13240548385099d0646124827682a3067c0a841838282027c09f417b96a2067c3e941759aee2bba0b9cb4d0a9606d2053cb4b135a029a0b2c8dd1135012e01080230095057e3678b50829717c41a8412b96c2296c1b541259492304c52341199b92377a029c3230ffd0106020805308e10456012840481fb0e2c5a883b30ac202ec01581b701b72d440118195169e190c39f40c18f9e1a52003c92315b900065a7800113da2d44003806d005e285a003c00716a2) (ReplayFast.packedGroup 6 0x85e10b81ba85f707cc6ac42f99ab2044217bcf8b0a250b564d18912855f0b5415742f188020d5c0e442ef9ed20b2e73c815505950b9e0ea81d707fd08f6561823d03a103467ab8430814b2d545a6800716a6031c1a580d1014a2d3c17385fb05de0c6c1a942ef8f620e140ad89eb07c90b9e0038b53169a031c1a5835e84e32d4c0e782710cbd06964d588730349053e5a7876b13d6053c54380bf10d621cc21a42e588021902105cd6f04150b2e37582ca85c306d40fc42cb9da20af4772805105820b2a16ecee5044e2aca16cc0d71ab10b2e33282f5153d08ce7ae82ca8417082c77e8232853b0a7433342d1853a3dca167c7af0ccd0b2e3d78f7285833bac78042bd9dd2196a15ccee91e01002e005863c852f3edc338428f9f6e0f5213bcfb90ce109867dc8634836b3ee41ea4187932a061c4cb40fd8ac203f2090c3f9036901960328b56822b26745a940ad84c202b2016c11502410036006802c81cb041c072411582220452123c61709e505461eb865881fb054407e805d0cf903362f885c70199060e264805f030506ae05281aa800f2d3c017800683f70d3c0fd410d852e09dc12340d183562d32003c0d1169e001c5ab85cd04d22a5c36488db0ed62bfc147810c856b06fc18b88f7080103460688b4e855f0b3c15842958e061f3c14a4007969e27fc3f28aeb09c600ec3b58a9711b6287c0868a25000d012e1bf804a82e722040b942a79ba60b346e841eb804600840f542a38032006c0f542979ab2044214ac91b04810a461be81b6851f216c3f186a70c0a0c0c3494161899605843a5428587b60562068ca9701a108865a78d590e060882032c06509410a06168835c84f30e3407d409981323b4210fcdbd043d09de08a8d58834700dc0938d59022a068a139c9eb0b4109be2fe850e848f3714122417b95b605ea0c0cb65030105567408154843f2b24123418d95922c9a0a6cdb1031904d65a6809f029a04d20aac155043d09ae2a68b16821f02a42e6810e803b0074246425d8716132427342558baa113426f424d921a2b72125cdbd07ea145a0c0cb3f0eaa0602124c3f50aa1091e6e2824587ea25fa026c5491dba3b9201ec04d007908f6335824082973a040a541b5836a091c476413d969a0d2c09e420f8562083c3b6423b8bd20c4a0fbcb530bfa07da11ace830a3d08be55788c4845b2d4c1b48bab0ae508a653d82c0844f15345aa422196862b0a10fc1811d1a3a5210dc02d0365083e05085c305b20af2104c4150976103a100c1d9036d07f60f6848883f702a436b8baf057104460888a151ade06420fbcb5301ba0d2c18341f58b82171c3b641f193b2090456141e383e635620efcd5901ad07466ac8118815f0e9405741bd8ace157454341af95fa01a2093c1270f3d06ae02f821e834736f41fa818d9b8a2dc206bc0d7142a35bc5a1402b8c7600aa0c0ceb1143505ee7588a9c82ef3ac432941718f6e06ba0aac7b71d35054e3c481ae82971e2474d41439bba151209cc3911b6904a60f88db4824f07c46db400b83e2002a090c7730ad904663b98606822b1dcc6d9411184920a9a080c2490c6d035e0ef82a68117035c04540fd82422d42078c23b046902b60e880ac81d715940a54071895601c206fc43901bd03a64f98128805b0ea401640e58fe60402041c97516ad00765ab85cd04de110400e4077922a01da029c903073d01063d08d591b0607cc0ba402b8c7a00ac101403783be18da018c0311bce0e541c8800b01d603f431e8db51b5200dc34e8b4e806f33a40ef8582806b36f41fa8118806300dc6ac80e9006e35640f981f101ca0c6c01880371ab207cc0f8800b01ca00d401b8b4f13d200dc00080bb16a100d66d48db50c7a191c13381e303be09246748cd3006a020c18d825f068a014c0208b4e81072d5c3218b4e806336f407e834504a20fd43238ddf1b9236d46db8da903c6020c0298b51151a00c2074cb4d19ce077c0f181f303e236dc07586470f3e099c6d489e9169d01060ef8ce9110205c43f687ef08020102029c5fd0a7604e40e78b508083092466981df01e233a201bcd5903e607c400580e51bd20e5407580fd0c7a078c6da81df1b52339c074811503be33a41248cd300a62d4402081cf03be339c19d80370932234412a8385036500de0ef8ce700be073c5a781e50492334c088803703be339c02f824919a6049c26b81df19ce050c546819c828724345ab40378f6206fc12a891105ae00da088c1110366049c4cc86ef0f75049e1c2874a822b077c673824919a6237c1d283a316a21ec4088c255122226b44cb40fd9b7a002c1fa863e81e307843eb871d113503ae0058db70c7900c601886d305ad020e5ab89ff010503a6063834506b1039e3fb8a7281cb039407383a9001a379c0168b5081cf0e5431b81f1001618f42c18db681cb077c67483a9001a2d3c6ac81f301ca07c400583a9001a18f46da83f516a236a431f802d0d3a36f2072c3951bce00b45a840e388022a2a06dc5bf0b6903361aa84d101d102fe548855481772d3402f822e815b06040c684f10b5d02761fa89d88117086c0454099943a3a3430d40958abe0932049cb5100be15840bd407396a61e5403940778fea0ee2039c1a316a501be77889791de501ae5a78a9703f501a674681af0c9a2a543c44031818e0d1413484230152)) (q (ReplayFast.packedGroup 6 0xafa190c05105ea0ada18ccb4d01760674136806286173d5c21982cf13be0bde13b8311036a07e214bcf5708660bda041c0891eae10cc0418296804f3d5c21982cf0466009a14bc31106160c620d2c7db0cd20a5c0fc828f08660c4204cc235013101e65a781a5169621c435889eb15fe2a5c3b58a1f152e27ac5a589ad112e290c03c8273155e05bc54388cb0f22068a04bc097169505de176894102ed0ade4ef82cf004d06265a589ad056e0622013c2970622009a18bcb551696237c1d287fe84d309a41a1880285ef10c47bf866905ee0c5a18fc79507950b4657d82d0822b2d4c3ca811486330c047bf830503f10c5e182830103f10c4e03b8a72860f075c1dd8b4e80eb220403a42e196962d343c782cb0e1a39e2130c05105ea0982068c7db0cd209dc0fc81b501a20bda130c9df059e098418882e0849f3b9416082f513be020c13b824f036a280c188411f822e047c18342f79f0a0bda130cf8304c10c467c182f6861b3d7c7b6430b9eba189a182cf8b157d09de7c58276852f3e2c14b43019f1618c215ecb6b057905de0bb82bc85f70f5c15e42ef96d6195a176c1770cb10b9e199831b0ba103f639680fc8243213c090410d821a2d5a16ac30d1699069654d81a4805b356401642d1936a2a4c2ca42b7856e2d2a0fec1a3129e040a0d1c8dd135a100435281fc80532d442b0841900ae00a40d187b080ff33446ac81911b7a36a403f40e38032038a165ccd119ce049a049c34516a2024c38d856100be067c0e781a3064206ca15bc64f0db1039e3fc80e6812b0d342e78094856b2d5c2c08c110af50a1e1a68b8282e705cc5a6428192be256c4cd4229803208a2138c2b306e908f65a9806306ed03963b180e4845300843508b9f14f9048e0918b52840b11142238b530f6207da03fc9d9040a001403f422599a2339c0e8421f9696218c538421594d62d4a109c34304a21ada107cb5300c60c2a072c79101c908166d48dbd07ea081203fcd5919a22d2c110807e840b08f44ec41f1871620ac20741ab833e0d0c2e58b3481f30c5407c41a3870e0e8c205406780ce06da0ccc38b0b9214320bcc5d304a20d0c0cf82c915cd049e6d48d59005a049a0a7c5cd0049049e1fa897e8247218c3ca85968093097c024411d870a101a06acb4d069603540d5400b8252002a08ccb39163504365708a7881fb0c1c25b40f9863a1db2071c34504a2007c0108899174608a2052cda90dfe120415381f081133d7c168408388660b3a03fc225023101f67c18f5d1eda0b3c29b4007969e001c5ab890d000e2d5c57589f3152e1dac50f854f00fa1fac3f48083144a038c3cc878480fb2d5c2bc833f02f2248c5128a2f06ae0d6c071403d93e60eea013c28f03f1001e5a78b55004e237c091800716a609a44b78f8b0b9a0d0c17d80a51bd2237473c8e8d00621534258864d1e0e3d5c21989eb0ed62bfc54b84f30d9a35bc52d88b9007a070400b81cf033209b420081ed04562cd434282b719ce01f415880ab03be084c0938afd1ab226c45a18b6b029e09040db80fd043e14644d78b251d923b74177403d81122bfc36688b913d6001c5a98027001a237446d812304d20d0c16b803d0b3223cc59182b5036500f60038b5304d2048c2e68343007a00640108a7c807b001c5a982690b9a25bc091802711be02242f985e9014a3d5c21989eb152e1dac2798a5b15fe1b3445c807f01f2064c4f5834305da0f9410a82050daa0ac4107803d050103e60cf8f690326058c13f8b4909623c1c2a68e8d1cf200c43268dbd1f1637a4158811d004e001c158816315fe1b3445c8a9713d61dac2798a5b014a09fc5a48b5304d225bc2198f5709623c1c2a68e8d1cf200c432688df024636f47c582fb1bd2159c36a81cd00be06dc673837f03b20e840ef8ec908aa049c1eb8edd15fa0b2c182810d19a617e407c83ea823b1afc08381bf121e086c1c28701076604b44cd84c919a626bc6738301021a146476481a315460f5c22a811c829f0dfc0a783a0823b3b74165407f96a612c4134896f0b9a0d0c18b8b350d0a0adc10d838500fe2d4c1a181d7037a073435b82b1029e2a8a03fc22b00fe01f4107870107661144551811d0a321afc4d7890f1335053e22983b281132a5c4f5876b09e6001c5a9826912de2bfc013800d11ba236c09185cd0686197c13883e505ae2894143800716a609a44b789eb0686197c1f28aaf004e003413882d703ae2a5c3b584f314aa069457f88df024617340528193042a1b5420d82b10386022405082730896086c367814f0ede0b545694287850e2434173428789a60a1c34242e791e61c9a013cb550246001c5a9826912de3e2c1a182fb014a37a418985fd1e0e3a342a68e79006219347ab8163086627ac3b58a970622232c27981a505ce35bc48780ff0ace2abc52a8617004e07840c38cd3114220444e783011dba3b2409383d715fa26c459f86f905ea0c647728ed10dd6087c6ac81908633277c7c185130cb219140288f5d053a3db41e14313800e2d4c13483430cbe2a5c17341238246001c5a9826912de02943ee8401062327ac3b58aff152e19044578a231196242c51385e2861b273c46a4307939e24041db430596a60d0c1ac42ff8aca0bfa0c1c34b03050c0e2338edc845f22244e8822e860304446ac42ff869a279a17ec0c70621) (ReplayFast.packedGroup 6 0x2d3c54b807300661e5434d86c910f607b446d81ff1126213c0008619099204ca019c00b169e2d44021805f169600240398b5500b6097426482a915560354022834b01b2074c01987c48087002c5a78b5100be2d542648aab04ba016c5a5800900e60d2c4f580430f321e443eb812d0802068c53a80a702de1c2c09a82b1036e01fc1d9404380f22d3c668800b16a2016c0218b5504ba3da42a681011b5204a417c82671bd22bf401580691d1a3c1c76e8a971d9227ac2168e79039a26c44f18b3f05de1be417a82ad0615018e0c6824480b700244718b4b169e01cc12f8b51001627ac5aa81f709820f940e781d303fe101c36a838501160ac2022cb4b135a042c46e82d31062002458a8b55050207f408381c10c6604740d9404380122d2c586890d15d21c9c44387fe801700244718b4f00162d2c5a682a9169600244f58b4d00ea016a005c00911c62d540058f6916a215845a785c900c6010c03c8b4b001201cc12f89eb169a01d41c580d11222110421f80df105607c43d88161010a0174022867705fe16c410a85bb0199034654b8f6913d62d545a58157099620ac096890f0ec6091c35f40cd8b721db2031c5c9087212fc0ab4043969e2a5c4f5800901ca19ec0058f690b920e2c5a88b4d16aa2d2c031882b0872010c04240bb83d60a8c17440899dba191420e86ff0902187c120811880d70c4c574890d0fe61c9a005c00b11c60022005cb4f169a00245a589eb00ea002c5a58b4d05522d3c005805b82c6014e5a68b4b135a1294004811f16a2273c5a985fd04be06ec07e814905aa29c40a38349066604c429f830f00da075c029805b0391018e0048b4b01ca0c4a005cedd19a2040403c8da90252339c5a58b4d0f1e0b6413389eb00122d3c03a8de915fa0b2c005820302e23b24746818105f601ac783806316aa153473c870d15663b9416082f5055a0c2a035cb4b13d600245a68b4f00ea2d44031806b010f01e45a58e8d169a3b2476e8cd1020236a40948ce70f1e0b64133800b1bd22bf410182cb02e206040b486f91d1a3b245aa854d1eae0a0c1858b671dca2acc3868e7880ff000c13c406b897e00244f58b551de23bcc37f881113c6260c15880850e8a044c02b838d0daa03ea031cb4d001227ac5a58b0d121a2ba403b8727110e2d3c4658641115e1a44513881680b71d8c035401584ae0d3c26485cd05bd002600a8b5709f228342ea800900b61fdc3fc840109c62d3a004c01516ae283412c84f90baa2d2c00480e705162d3a004cec916aa2d2c00a8b57169a153473c8e8d00f236a46de828d0dca0fd4668878f19ce0744599870d15660404094803516e2055427b8edd1dca0b04005864702a60bec486882b00122d44506825909f217541148b531bd20d0c10989d905be021458d8b811ed2187c5558b5d04820ab40d28d590415016e5a882590aa606841b7825303f60d3c114890d169626b44f58b5516a620ac18b805f05622aac20686d514fa0e341c280031496018c34580bb094a2d3a00ac05b16a2005402f834f04ae27ac5aa85cd0d6e22941588b4f0076285c46f86d4802b3b245aa805b0a9a39e474680791b5236f414686e507ea33445a58b4d0f1e339c0e88b330e1a2acc0808129006a2dc44d88b3f0016191c0a9817704ae2d444f584330b9a08a403f8f0705523b7477282c105ea0ab45a78d590f2a2a5c50b8697043e35bc0de88df052a00540e68b1b0dda187c3228625053a0224188830103f206d4486831f0e1d01fe02d8b5113d62d545a58b4f0f2a2a5c0de814f06920d0c08a405b96a603742f985e916aa27ac5a88b4f00fe0334043834304ae2d2c4d685cd04da26f435b84c9114a0abc0d080d10552040c08580d512c6237c02d40d196aa2d445a98343169e01fc06e85f30bd201e412b85cd114a0abc26480a9169609b44f580cd1e0e021c7b48ec90a9a39e41fa8de91b5236f46688d5902221b944bf8e8d0e1a2acc0808129006a2bf40aa800b0c8e054c0a5817700be35bc0c88a971dba0c640ce80a51dca0ae403182f5027e0ab439980d1014e002436a86be81bb2d544f58b51169e01fc0668b530686095c5aa8b4b0b9a09b408786b7114a0ac406e819d07461c0408140878686095c2e580e3010e024a06ecb5304ae08f44ed87b104f61a7a066c05f152e2d4c1a18257040a17f41d284c501ba03345a282d10ae612a420480b1062a106411181f5140d01fe73c8cd1020201e46d48129006a37a457e83f51b7a356408886e512fe052c7648155169e35bc0c8800b0c8e054c5a88b530686095c5a589ad08662d545a68ce70f1e129403f8235013205dc7468b1b0a9a1884160830516a22d3c5a68b4b135a12945a983430bfa0bda182cf0705520bd476e80a5055a173435b829d04520a540f3808906220c040fc81b5060a24340048f7f105602147b4830c85ef2d445aa85cd0872012c35c85db000609ca0a7c3a504ae053a168c567037a232c0368672851b334417c428b96aa0e945a889eb16962a5c18f816d004902967468edd1cf20fd46de897f05163b74322841d014a0a32167c6f906410afe322829683132d2c43882d10ed62a5c4f5822f135a2bfc3ee8189094a1ad43c34239859e08cc17b422b969a1cb4336814684470ac4157819303ea08e411582230ace0f9202dc56700b50abe1588193055e)))) (q (q (ReplayFast.packedGroup 6 0x28c4279406796aa097c04b801d00122d3c058803d00ce023c5a640b181c2019c5a6409796aa2d5c033825d1699019e2e4825f02f209041c18b4f052a00740048d811b0608fc12183db07de09742b0800d0562025c46f82090916019c4c38207042208340ee80450196086433b865f0a1a17a411b409780f607846c18651169e007454b89d113920ffc3d087a306720f04458404584be0c6c11d858d008901665a6814100b101ee00e801716ae27cc5a78a970012034c18d83ef1b02229c5748251012e24343b88a83085a21ec1a188df11b601ec12a8835018a124c05840c5840e08443d2408f8f2a0794046c31b05f9022625d818e803b002c00e81d50636284400086ae80e32d5c2bf857704b2037a00ec08d177e002c04680e50a7200742fd8b5701ba2c2c175401d803a036c673401d9d1a17fc2fd80a7169e1f3c6c18d81018a059c0568da91ade04e40ef8267005e37a457e8e791d920f6c0ac8d5901ba023426584d719a6049c0aa814b0e1a0bb45aa854d1566013478382f5055a0c6c29285390bea17ac1218edd09763b9404488fb003a0964506401d96aa2d3c0178b57015a00740388b5507b636040478469073a03cc071401d853607bc54b82eb019a0072072c4c91699038e108822c81bb17ec4868b56811b17ec5ab890d0a7203740d68b4d1b0214b4202820d0422103c2fa85eb0bfe17ec6c1823f04860f6c5aa8209011a1db4158804503962d5c5868b4f015a27fc128822f0eb2160425e8887132e069c28388a10316269c5a540dd8bfe17ec5ab8b4f071a03744f9838b06fe0904060825114ae037c3b88a4f15ca2b7c53b8aaf030e228206fc5d5161a08a206ec5fb121a2d5a06dc4c90359021e0568da919ce077c372808681b31fc439340d599ce077c37280370252099c5a68b71028622540ac80528177055405d8b3e80a7339c02940bb81762cca068c4bd04e5011e005804716a103361d689eb09e502ce34586830aea13ca00bc00b09622d52009c8b91041003e5ab80b316aa005c007801304ca2d42009c5250a5a004a059c0cd169d004e12d83a7121a2ba44f980130afe2c340688b4f0baa14cc5a88229042605f4158873b016503465a78017001e03341328b50819b00bc5a8401383b6003c00985fb078d02ce0f78a97143102b6003800a815312d417340a796aa39e42a680310c99025e128866e812b339c5a1818c811709443314087854e25fa03fc169059d01f60a88b3b00a20bd433289df04ee0c440da81f880bb3b7402e4007800e2d4203cc99107fd01de4fd874080eb1c6410b406f93ee00ea035ccd301e101a6220849680cb3b240aa805d05f6098202ecec902aa1c3476482b905b9016e5a18775032101665a680c70279013659d804d0581014e0f4805280ab339c6ac8b430442014e6738b4d15860a140e840158152132400a400b80162d3c004802f16a1002e00588e300122d442ae8b5316aa0e9c0058b5716960d0c128890d08be1c3a022c25111b100763ed8f57086601f2005c009001617ec5a98b51005e2d3a00ac01d03b2115a005c257002a002c0048b55074e13245a78b5104ba26fc2ae83c5005e0e341c2837f039a105420b8b53041e07541a58287015a13c410a8309054a06dc18e80f908f602340bf85b70256217c586812480672cfc4d88e78803b01540b54015969e002c5a8800916962d344d684a516aa0e9c2ae807303aa27ac00e84f109ca005401982730d1612f41cd843912220b5c4cd805d00b22d0453b8996803b00245a5807303aa00bc10a80b3135a12940b1855d050e2d541d3822f13d62a5c565853d04e623842a18a71012e0524437801d10be16dc253876d038e20941e0806109e628840b28763125a24d430a4033801213c42778b4b01662d340c48163135a08bc4f58a9700e6045c538809702920ccc437837501220acc01989c9078213cc0f7876305260bc425e8a5e80672d2c4d68b4d02c6045c04b8a970456266c0f6892d125e0caa00ac00909e213bc54b8b4b0efe00541388a70803b2d54004855d169601cc0ea83a70a7a150c0178215135a0a1c072890d05e2100446389a10d22036c3b68746802b2d2c586806a801700240058b5116aa0e9c2ae80148017002c5a98b51001200bc5a7400b8b9a2d441148009169a2d3c5a589ad094a0fdc538821316aa002c1d3855d056209cc41284bd1596017400e400b969626b45a684a500120fdc5388ae904e500265a5800911be2d3c4f58b55074a26b407f899712161902004c00b11c60022005c03316a2010c0054033801227ac5a58b4d006601d45a74033969a002c0e28b4b169e00cc02982a880673b746688ce716962d343c782d9020201e46d481291bd200ac1338afd16aa002c5a782cb02e23b24746818105f615340e28433008a016c37c8065001607145a68b51169e016c02280331ed2021a032cf0705c20bd455982ad1dca19147ab823880b72d2c0598a97001208bc7788ef300de136c0b3897d14e2052443781850d7d00ce25f8b530bfa2d542b0838b012a08240194045969626b42528a97001227ac48680e500ee1afc1728401020a042443683bb0376289c53887a9083d010e011801b04ae0d3c2e680a904c500ce21c8b530bfa097c3bb85c9002218040ca85a700ca13f4159813b05e609f414481b88017002c00489eb1696) (q (ReplayFast.packedGroup 6 0x5457e858513620c3c19d8b3f1ab20f943d88ce701ae2d0c3728063049602943868099163605dc026807b00a208cc14b8f690c2e004a00ac00113e62ba45aa80410012025c00181ef04ae03043b08429058e0ac41498b4f16a20d0c6b780170ec610040df88df152e011c2c88049000600044f98ae916aa2d3c3b3827f169201042a68ec91d1a39e404b80c11b5204e401a8de915fa26c459f81ef0012095c21482c705262d441a180171e0e1d840538763080206fc46f8f570b3a166403b8549055205446698051002a3da4250819f043600a41484015802e3c1c00089f315d22d542a68ec91d1a39e404b80c11b5235bc09c80351bd22bf44d88b3f07ea36f417c86e512fe1c34559804d05ea2d4400e88df1eae00244ef8015052e031c17180a480ef16642c8800113e62ba45aa854d1d923a3473c8097018236a45a78d6f027200d46f48afd13622cfc0048b51001a005c783801d014e095c0018763080206fc46f876703de3d5c76e881105f61be402882f500ee0d0c2b085470942067c57181cd0172239203bcf6913be005414b80c701ee339c669802d03d20292024cb4d018e024c7b48014808f002409d830f11d603d407981d70f6227e421680810b350106000800913e624345aa8e790062000c5a78767152e07bc7648f57012e36a42718a8316a637a40238b511ade010400e825f011e3c1c09c82671ab22d346738afd132e2d0c0a989ad031a018c66981550092167c048854d00ee00044f98ae9169e2a5c54488af0d22289c40b40778c8222742518e8d1dba01746de80a504260bec14182f507ea020c0ac81e6809300044f98b4f09c62d4c12f8a9715062d440f28343061d000e574800113e6000c586824d0fea1fcc5a789f3152e01dc1724003800227cc574890d00062d4c5a78a9709c603a403b84f311ba28944674003969e000c00089f315d2243454b84e301d201dc27988dd144a233a01fc91f10ae026a001c0010012000c4f98ae900922d441a18b4f152e153c27988b9010a095c2e58343032e1eb40cf81ab16aa002406780cb0cee158415880b1007e113c52d80b681630fac46f8a2b119502161ac8a2b07c901265a88f69002e00044f98009068601247b48de9002e3c1c0008009012e00741fa8dbd1cf22d547648f571b52031c7468ce70a9a029c01b8129006a2bf44d88b3f1ab2035c372897f0e1a05dc5598051009a0bd44ef8297014a35bc5a1404986b20c1c46f8d6f0029000e00089f315d239e45aa890d1d923d5c04b8da9001226bc2558f07016200740018de90092237c746854d014e03046de8b511ade04e401a8afd13622cfc05e80b1000227cc574804901822d441a188df04be2d5400484ab135e24342e581ab032e0214265899a817b3da400a85f901de031c4cd82f9010e33ec5a68ce7139e1b9438681e900ba05dc0528283017900565aa854d1d923a3473c8de9012e36a409c803515fa26c459f834307ea36f40008009014e097c00e8f0713e63d5c1ac835f03c62d3c6ac81d70b2205d454b86e5085a25fc38681771566014402682f513be0a5c0528b43002a339a052cb550a9a3a3473c83f512fe1c345598da90496029458d8549163903065868887049901264d7890d00022d5400484ab132d000e0008b55001212ac4d7890d132e243457488dd11b60e4c02480b50162097c001822916a1000e001821316a1000e48689af000227cc5748b55001212ac46e88db072603040ae899b0996237c062868b000606dc0ec8aab17022d42062c4f311cd0306574890d0002237446d88cf072621d437e8a3901d22d3a058c00116aa002425589af121a2d4c05887f90fee10044cb40b181622d3a05ec7d5052d02c6000890d16a62ba44f98add152e03a451284f2815300045a784e311ba236c1c980a90011026e0d8839680032d440008b53005e2d3a000c00b08ee000418d870916a10006000825f12de2d42034c0cb00d1025e003800a802710fc009809a81130e4c5ab407b8c420aaa033c31b111901265748b0d01b1011633b8198803b00745a840398b7216dc044401d969e00e40608a57048200744f58a97015a002418d87cf038609fc4ee84f3097a2d5c0f78048807300745a7806713d62a5c7b4807b015a00246c08d830fa208fc121865107b60fbc01081eb06fe0a5408d83f5016200e446f88dd16aa0ac400683b309863b2426384c909762d340228da91ade04e45a789eb0992339c0ef8267169a002474680a71cf23d5c54b83db07de278c7838d811b061f443ca87910f4237a40f684f315fa20ac3558a5519a62cfc19a812702a208bc38680511b7a2acc02a8b3b13b20bd458d89df0c420afa022c42d150e209455782070422083404b8a2514aa13e4196825f133607740f680450382032c00081b30cbe0dc42f4847f154500e64f58d83077600e446587990f221e8455789eb152e13cc0f68997134610da058cb4f14b627ac54b8d8301621e8427940b1817a2d3c52d8021052a00744f5837f152e01ec0048d811b061f4411f82430ca20f6c1ff887b085a2a1c5aa88df02b62abc10488250916261c1038211012f2d3446f89eb152e13cc3b1840103da1a2419a81dd04a2072c086884316c217a432f4067803a2d3c04b8067121a02c454b89f305d628ec54340b180ce025c5a78d830f4e1e8448689f305d6) (ReplayFast.packedGroup 6 0x39e201fc00b16a6025c12f8b510f2e37a46d48d6f018e339c0ef801d00c62d0c6ac40398026025c6d4808f1bd235bc0058b5304be2d443cb80c719ce077c015826715fa2d3473c81530552334c2a484331ed21534764801d1eae35640c8806312de00e201dce8d006d00e60098f071d1a01f201bcb551cf209aa016c9b1167e3b740098f070e1a2acc03d402195ee3b740098f0700c9005e5a9825f0186014a009c01716a6000c5a8801716a600bc5a7400396aa2d440108089169e1e5400480030026019c4f5803b155e1fbc48780bf152e220412b873d0b7a214c00b803f14aa2c1c579809109e628843c68935105900861e68008803f0dc413a81368033132c01b820080272a5c34d84010d91000e5a880030026006402b89eb0562007c46f8a17169d007e4f586d500762d3a009c0090a9a39e401880131d1a19340448097011e00d46b78af703260f6c78382571b7a36a42e680430426339c6f381df15fa028c7ab86e513621c34764817b02ee2acc028804d05ea020404d8b431ab1004e04482570006002425583a513d62d4400f802d08260ac420b8415089e064c0528021169e2a5c36480bf007601e40368aaf0b9a10e4075804316f2004c15d850b0bce09bc0558b6110ca15c409781cb0e3202ca016c01f16a2022412b8003001217341e6804b002606dc2278193057602ac0168795169d00b65a78a97015201e459040218f2a2d3a00fc3a508322d4402b89eb0daa00ec5a740198006002401681b6800f05444a082bc800702245a78a971eae1e546ac866b0dfe002400c8f69000e10cc4f58b511ade023c5aa8e791b52089c01880031e0e1b2443d88db1d1a193403a801f0042120c1338afd16e2379c00e80b10129008601080b100b2339c01c8ec900f90086427821d0bae2d341a48141013e017c270401f9ab207cc5a7811102ea334c00e80728007005c0048b4f16a227ac54b87950042007c03a83ff000621ec46d88aa803317245a78a970f2a008400c8257016a2d340098b5100ea05e426c85bd08c60ffa05ac2c904ae02842e4845b16a102ce4f58007152e002406880b28163031c0c140af82aa0542056c17b02ed02a61ff88df0daa27ac543407d8e1a2acc0c0807c81472d440568da9009e154c67381de80ef0bd4040407584ae1734114406f8baa13e2035c2fb12820542000cb3f02d20002029c7b10119013e6de82488003014400040399ade35645a180d7015a36a45a78039015a36a46b78de91bce013c00e806a8073018c093801d0246334a01bc4190b1d00064648000805b2d3c1bf80b501622d542098e8d014e39e446d88dd0152120476481eb000a022404b83f51b521e540378f5715ee2a5c4f5842d015e206424581d9104a23d478389ad00c22d346738cd3006e04a4016846706061acc0b48d6f110201440ef8dbd006a1b940b18b711692014c05b402d8112025c6d4837f16aa104c54b8795085a23d46738037025226b46698b4d104a01844d580af1e0e122c5438f571d1a029c73c848103d600141fa8075152e1e542168b5101122d5401c837f082623d46738b4d104a01840578f0709163d5c74680a71cf212040f58005012e0fd46d48243005a1a6c0b9402d9b7a058c6b78b4901aa014c0f4802d13622ccc05d870d02a22acc02880a280eb2d440b180bf155e2d240ef802d04ce2dc44d88b3f02a2014403b8b4d04ae28ec515819f09e603b42158075059a2bcc2f08931144101de7b4807d00ee2acc17a870d0df22ccc76e81d1096636f205bcb330e1a017455982f51dca191404040a3809a01f417a8f69010209a46f3809a807316e42db8413104a01844c3837f0412076424585cd04ae00e447d832716a21b3c0a2868101460834161406f86fe02242e680b501623a340538e7911b623742408ec9121e24444c9890103da3c1c76e87bd02d2339c04484811d1a07ac04b83f51eae2bdc54b806f099a1d8c02884f30c2e00044ef82f50df22cfc4d88da9006e04a40908dbd006a077c0a640b5969e00bc5a840b181622d3c0178b50816302c43ca8b4e8163239c1ff40a996aa237c1d38b4f152e1b22052c3cd16a102265a880a5169e1e5401e88dd11b6022450640a5805e2d3a051c2c515a9026e00380a480272204009405380a60892045c08b16a502660ea8306811b02345a9409384b61822041c267005606ba000c66501060c4400081f8811f02b46d48138800f001c0054001851e00040da4085961a2d5a03ec00100f901960008064807b00f45ab4083800209da040c001047101ee000824e80ef0004185401180020042024c38f16ad011e00082da808324345ab402993e62d5a00ac101006a04a40568da880270d2453e8b5080070d244408b4d098a032402f80a2800300040048003063602a45a9400396a200044f9890d15d22d545a7801316a6000c3b1804108021fe4533885710ca175c1a48a970f2a10b407488dd11b6233c0d480c100122c0405f83bf079a053c04d4013802e3c1c00e80010012010474680a713e62ba45aa854d04ae000c5a78763080206fc0608dbd11be39e47648f57012e36a45a88d6f068604e401a8013000227cc57480c1121a2d545a78b510686005c12b80030ec6100446d88dd11be2a5c3fc88cf0f2a03a40b685d9016a06a458080bf063200fc16f8853099621f419a40139bd2))) (q (q (ReplayFast.packedGroup 5 0x23c003826715fa001400b8b4d0552334c460861d1ade00345a980110bf600240098e8d1d9237a404b8da9011e001c1338afd1cf23c1c2a680a7086600042a4870d1566001400b8b4d0552334c67388c10c3a058c00e8d6f1b7a047c5a48b391ab1003602a809c800f2d4c00e8d6f02ea078a002ce791eae004c783803b015e0134028807680032d4c00885fb00122d4473c80311d1a10cc2a68ec91bd2023c04b8da91dba005c67381df04ce2bf400286ff000205e47b440059bd2025c6d4808f002e339c0ef826715fa2d4c00885fb16a200244f58e8d014e39e47ab80050032025c00280231bd236a4047801719ce077c1338afd1dba2d4c00885fb00122d4473c80311d1a10cc2a685e90be63b242b3800d003600342b38097000a35bc00b8ce703be2d4c00e8de91b523da400380631686356200dc0011de23bcc23e84850a5614ba00cc3e50032025c6b781df16a600746f48da900c62d0c6ac401980423da42b0800780562d4c00885fb00260e2c1048b51012e3d5c78380091d1a029c2a68e791bd236a4047801719ce077c1338afd13623b2401d800700a23b7421985e90be6017438682f51566020477286451de23bcc242852b0eb50036002802300363d5c5a980110bf62d4400489eb1d1a029c73c8de9012e36a40478d6f002e339c0ef826715fa2a5c015800d0636097c00e81cf1ab22d0c03180211ed2185c27981ef089e01a414c8ae3097a14c200bcb53002217ec4f5800904be2d440468017099204741f2400596a600442fd89eb0056002412f8b5105620014046805f0daa0f92002cf5700263c1c5a980110bf62d440048e8d014e3b2476e8163102205a402882b11cf200c4219802b0a9a00746f4808f1ade025c6d48b4d19ce05640ef826715fa00ec00086f91ed20bd42b083e30102073400c80610c8a06dc772800515661c34027806303d222b466940019eae004c783815313620002015cb53002217ec0048b5104be00ac46f831b13d602641a1836880570e8c46f8b53002217ec0048b51001a032c24889eb00563da42b086770336024c02281ef005a2d3a015cb53002217ec6f480971b52023c00480c719ce077c0418e8d16a600442fd84331bd2004c04b8da9011e35bc67381df04ce2bf45a681e1139e3b7400e8f571e0e39e4032806316863562008c00b16a6097c5a88797019e032c01585610cee0044023838b0b921ec44f5819b0b5e2d3c28681ef005b2a5c52d84f28057002c5a9825f16a225bc01c8edd1ed237a400980971b52023c0058b5304be2d443cb80c719ce077c1338afd005615347648f571e0e00fc0b88e8d00662d9415e8051005a) (ReplayFast.packedGroup 4 0xd0c128831b0f4a12fc00140159e0e008c4088163169d0046000855d16a100065aa88df00622d4c128845f0026000400880150832104c158844f0142057a00ac00b00622d4c007801308be2d5418d8b51039a022c508801b0196149400f83ec8003004c0188b530002084c5a840018026117c5aa803116a6000420c841300362d42000c8df104a002c0188b5311be3d5c0098dbd08be3b2474680a71cf22d541288de916a20d0c0e682df00be009457b89e310563c1c669801515fa26c401b806b00a20004043401196a6084c5a8400180162d542a68e8d014e39e438682a1002201347b482f5053e00041818aa880030004013401b84a20d0c53e400d80520032008c17b015a2acc028804d05ea0072006c00d0035000e0018b53169e075c128802d004200bc00883e511be1c52018c001011100be000806e805b0004118402b800201c2007c001001d00a600080848047000403f4021800200f200ec001056d006e00082b4803300041754017800213da009c00111c5004600088a6801b0004024400980020102003c001005100161e8800180022d44001802f169d00065aa8b4f16a6001c00e8de91ade004c04b8da900020014031805b1ab100165a980110bf600040098ec90a9a39e4746870d15663c1c2198009014e15246f480971b52)) (q (ReplayFast.packedGroup 2 0x2d440058007000a00c45a9800f00120c6c045802b001600240188b53019600342488b5505620d94380400d801600040188b5301a62652000c0090022236c46e8ec900020034001856116a1000e0058f5716aa3a34053803116a637a47b48433002e2d440478edd042600d457e803b002a002c0188b5316a2) (ReplayFast.packedGroup 1 0x1000a3b2400980028003001401680090002006451d88cb169d00160188b53002600141098b50800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0082050000000400004000000000000100090800000a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0082050000000400004000000000000100090800000a0100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0082050000000400004000000000000100090800000a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 79, 84, 87, 100, 154, 174, 204, 206, 213, 219, 229, 231, 235, 250] 0x40008a0082050000000400004000000000000100090800000a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j15.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
