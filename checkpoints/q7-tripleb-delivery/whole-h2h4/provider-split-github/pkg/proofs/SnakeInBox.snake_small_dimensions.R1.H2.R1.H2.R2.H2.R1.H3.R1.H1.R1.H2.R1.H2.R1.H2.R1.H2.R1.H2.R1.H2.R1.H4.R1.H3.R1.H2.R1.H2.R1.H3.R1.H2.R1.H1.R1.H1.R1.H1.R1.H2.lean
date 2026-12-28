import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d432855) (leaf 0x139842))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd259d338)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x17a2744681d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba3344e88d)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43b839) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba56d236)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda19426845)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd9dac248)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda19422825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12620c09803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xca58d240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xc21742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6565234)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e27c4788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x109153) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xca18c22825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x10a139) (leaf 0x79072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1d239462865)) (.fork (leaf 0x20220430841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2ec4f89b)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e88d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbf57723a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c4778ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe214427849) (leaf 0xce595242)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x10116f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba344668cb)) (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1ea3646a895)) (.fork (leaf 0xd219c32849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1941a825)) (.fork (leaf 0x340380600a113826048020) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2444788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b432863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x6604c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba3544e895)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe0dba372)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbd5732e4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba16c2684b)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdbdb035e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1922a444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121812)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc6250)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1742a81d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb8569236)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x142854))) (.fork (.fork (leaf 0xba15429845) (leaf 0xd7da8248)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466851)) (.fork (leaf 0xea1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc8589310)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe3dc037e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e895) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc157b2f4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c440871)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x122894)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c437869) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc758e3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c6588b)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x123816)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be33c4f88f)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe05b9370)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e434859) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c27847)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcb58f240)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe65c5250)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346288d)) (.fork (leaf 0xba1542681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0x10914b) (leaf 0x11b806)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215429815) (leaf 0x124818)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1a233464851)) (.fork (leaf 0xda1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc758730c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x13683c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac578ab)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe35bf24e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2744a88d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc05792f0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd219c32863)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x16625c49883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69893)) (.fork (leaf 0xde1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcf597242)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x10a16f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x129822)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1742d81d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xea1942a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5563234)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x15629c51883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd55a3246)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0xea19431845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102139) (leaf 0x6a054)) (.fork (leaf 0x13e26c4781f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043c861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b43282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee35c5b897)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x1458da))) (.fork (.fork (leaf 0x109159) (leaf 0x12789e)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 14 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11d80a)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be35c69897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac2d84b)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e6354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcd593242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b235c6a8d3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe75c7250)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6789f)) (.fork (leaf 0x10a177) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb956b236)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd8daa248)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466851)) (.fork (leaf 0xea1b432845) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39452865)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120890)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe45c1380)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d6394718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f44087d)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437831) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xea5cd252)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1742d855) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10e18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd2d9e33a)) (leaf 0x3783f0600bd1742d05603c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2bc4f88f)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b924c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 9 7 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10d19b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbbd702de)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1942a845)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23bc758af)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12581a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19224444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcad8e240)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe5dc4250)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xc21742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1b434865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2102202402803004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43282d) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10e195) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2844e81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbfd782ee)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20238440861)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023c4778d1)) (.fork (leaf 0x13625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b324a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x108a0f) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe7dc838e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb4d62234)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219c32829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x10e1a1) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd4da2246)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x6704e)) (.fork (leaf 0x1be2844f88f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11f80e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x114621440))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be35c4f897)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x108159) (leaf 0x12781e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2744d81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134838))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xbe16c2784b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16228448889) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdc5b124a)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x11e23445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x121892)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6d8cb)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe6dc638a)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x108177) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb8d6a236)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466891)) (.fork (leaf 0xd219422825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x120810)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe45c124e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c437851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe9dcc252)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235462855)) (.fork (leaf 0xf21a433865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x123896)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4581300)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5788f)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe16c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x110a1f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbcd722e2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xa213c2684b)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdbdb024a)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcbd9031e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3ac668cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe65c5388)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x125643484))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x133836))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x124898)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1c234466891)) (.fork (leaf 0xda1a432825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b472865)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf37c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e470881)) (.fork (leaf 0x13a2544681d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde1ac33863)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433827) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x122814)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c43786d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x149862))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1ba1742d81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5d64234)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd5da4246)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105139) (leaf 0x6b056)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x20220438841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc658523e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14227c4e89b)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe25bd24e)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023f4768bd)) (.fork (leaf 0x1422744a88d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d88a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1a233c2884f)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb224a)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xcdd94242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe75c738c)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb9d6c236)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd95ab248)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc35867) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x128820)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1c619c32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023fc4087f)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e636c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd1d9c244)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142e4fa89f914b9141e3e48834892b1254526450590fe1c5430485b88a0321f418c44fd935613ee3f3898889f3292c1af8aa506b513de51187f113110d7e1af8a4a89e31c4452844c9884e292a263c5e7149d12fe1418270897b0bdc17883168123119c237809109120c6a16fc8b305be22e225cc9fd0e7112de4f689d0896b01fc06544b183b609c2253c84910860c7224fc91312422972248c8c309211256171889b0923231c18e447181f603f418d445b9076292a171ca4d112e0b8c44d445986ca0dac18d44519d163a6a1d4c3a91a19112e1d48d0a887f0ea468444358752341a20dc3a91a090e2e1c58c2a88330e2c61444178716309a20ac38b184910461c58c2287270e4c60e44058726306a201c393183110061c98c1687f70e4c60a4397872e30021f1c39717fd0f6e1cb8bfc878f0e5c5fd43c5872e2fe21e1c00b17e10e9e1d38b9e87830e9c5ce43bf874e2e6a1dec3a717310e661cc8b7e873f0e7c5b743bb873e2db21d0c3a116c10e561d08b5e871b2d441c6839516850ee61c68b3e876f290c3e743b594861f321d9ca3f0ba10ec651f858082a329040a84055948201521d7c865149d0eb633a867714b902060408316875703c452343a99a02000468143a3948e292c023835f00ba03c21cec945128e0c621cdca1713090e5e5fa833917ed0e4e608869f182505e66168179185d0e2e60f834518410e265f08bdf15062eda005cba300160e941d38bdb07122e3c5cf8baf00160e9c1cc8bdb07122f745e18bc5176e2eac5ce83a917190e265e68bcb170a2a045c3400b87560eb41d38ba1074a2e4c1d18b83073e2dd41ce838b07260e5c1cd838900163a6474b8b048017002c589438987122c821cdc39b16550e5e1cb8b3887270e4c5a4438b87162d621cec39d16cd0eb65d18bb287570e9c1d28399178e2f245db8ba3175e2e7c5c883a996fe2ddc53d8b78871b0e34596831f165d0e361c68b30874f2e5419d8b96874b0e641d18b8087330e941d38399072a0e345a98b55169a2d045a18b3d166207cc59743a787422d8a1d2c39f16e10e8e1d183a1073a2d921d1c39f16e50e865ad800316b90e7e5b4832116d50e761c5839916ad0e2e1c9838b168d0e4e1cb8393166d0e5e1cd839716510e6e1cd839d1d2e3a54581439d80162c421cdc389163d0e661c5839516890e2e1c9838b16690e4e1cb8393164d0e5e1cb83991d2a3a4c580439980162c3a1cbc38916390e561c5838d16650e2e1c9838b16490e4e1c983951d263a4457f439580162c321c9c38916350e361c58b23071a0e4c7478e8d15f50e4e0058b08871b0e2458b438b87160e347488e8f15f90e360058b0a87172c641c4ca411629002e51e8b068013002455f800a86ff002455e800a869f002455d800a869b002455c800a86970024559800a800f002454e800a800b00145368006868b00145358006867700145348006800700145338006800300045328002867300045318002864300045308002863f000452f8002863b290c51f8a588637290451e8a56863328fc5218a54862f28f45208a52860328bc00542f5945a002a176ca0700150bae502800a85d326d400542e79366002a172c7df000d0b8e3ee800685c31f6c00342df8fb2001a16ec7d7000d0b563ea8006859b1eac00542c98f52002a163c7a700150b163d2800a85831ab400342bd8d56001a15cc6a3000d0ad63508006855f17ec00342ad8bf2001a155c5f7000d0aa62fa8006854f17cc00342a58be2001a151c5ef000d0a862f68006853b17ac003429b8bd2001a14cc5b500050a5e2d78006852b16b400342938b56001a145c5a9000d099e2d380068453169400342278b46001a110c5a1000d087e2cf8006843715cc00142078ae2000a102c56f000507de2b6800283e715ac00141f1800e15a400241e7800e159c00241d9800e159400241d7800e158c00241bb800e158400241ad800e157c00241ab8006157400041a98006156c000419b80061564000418d8006155c000417b8006155400041638006154c000416180121544005415f8012153c005415d80121534005415b8a9200220acc5470011055e2a2800882ab14fc00441498a4a0022096c523001104a62908008824f147c004412589fa0022087c4fb0011043627c8008821713dc0044109886a0022083c2ed0009039e175800481cb0b9c00240e385ca001206fc2e30009035e16e800481a70abc00040d1855a0002062c2ab000102f61548000816b0a9c00040b3854a0002058c2a3000102be1508000815b0a7400440ab85320022054c2970011029e14a8008814b0a4c00440a382c6001204bc1610009024e0af800481230574002408d82b60012045c1590009021e0ab80048107055400240818252000203ec127000101d6092800080e702d4002407181620012037c0af000901ae056800480d302ac0024067814e0012032c0a50009018e051800480c301c4000405f80d6001202ec0690009016e033800480b30194002404980c60012022c05f0009010e02e80048053016c002402780b20012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17f23eac89d14991f3e45a8a4e8f9b22f452747c5913229320a8c69f02a102762638a4101391ef600082b08f6f226c52645b1800616c23d9c82714911ebe4128a488f5b20fc52547ab9072292a3d4c339025510de1a584368f4f0c8403b4325864a29223d2c31f00550c8e1918a4885df001417747a1868a05923cec34d09fd01b6001806c8d1f0ce4347429f800e0a7a1acc35914950cb61968a4886570cac5244327864e29223cbc81d14911e4e40f8a488f13208c524436186c2292a1abc35714951e0645c8a4e8eff22cc527477b93a629423bac9d714a11dc60048a328ecf273c528475b93b229423a9c9d514a119864e88a5081df03bc523465d8cba291a32fc3210b71196e3308a468caf195c52346598cbe291a2a5c659148d124e32d8a4687b700242a543bf891e124c52d43a187b60efc5f48beb17c22f7c1c4810317962f445dd8ba307410efe3a983bf17460e845de8ba5077a1a0c34683bb072a1a841dc8b3b14e22cf23a9c3bf176e2eec5d183a08e9f076c13f8272861b0c1418683168e9b103c47b83f28887110c18b40f381e6291a2bac31f0fd216542ba474782020322397c8db11c22972394c05d06351c964c68ae713091a863508b4e8b4b169472f47238b4a39721dfc3bf17ad1a363468b7a8d071a0c5c44039949200e402f83268d570bec17f82f30d562612390c82114911c7e71d84ed1c791c760ff8a8904051c3627384dd14b51c163e0889e8e0304f4051820086db35dc1b68d788dff32ac3a78cac8dbf36f44648dbe8dbb32ac3aa8cac8db7026c5278923148d1b56524832501be0c9a369c6f903a60c74002831a8da3339c1448ce48d9f32e46558a9b19591b366bb884b1af11b2e4ff82d909050ca6524832d14de0ca22cdc0530b36291a335c4a70cd60c7235ec3f515520fba316ca4b05e6109c31646ad935617b44c246ab9356292a354c8c511822972353c2c3091211aa352c0cd14de032a351c9d50c3f219452645838bca12e2272c4e502da12ea1d8c1f70c3e0ec43118a250b050a2614487a1148d10a62138429148e0f0e2f28656874b2924133829510390d761ae8a4a87331af435f8318872f0c7c2ba43938d721ac418c438b9aee0df46bc400b8d461a941c58393073e303c1cb800b17460e645d583c307122efa005c3c307120e945e18bd900162fca352c17918711a8e61d8c4887c705e461b439f87c61a8c1df8bd9073e0e945e246a397de0efc5ea8bcb179a2fb45f08a8517bd0efe1cf8bc117460e861c68ba6873f0e341cc8bac871b0efc35186a5073e0e84350838c8d4b1a345be46a38d062e2a350c6a1148e2d342cc8b4a8d432d2c0298b4c8d3333cc0038cf48d2f34bc0028d308d2b34f434a8d3d05fe34fa34aca490d2a34f41858d3e8d2b292c3f58d3e885b1a545238de3085a379234acde30aa63792349ce3109ae38ca2d2c5a514a10f0673d837f1cf90e9e74180091d090e961cc8bb1074e1a0c1d28b8e87330f04349868d07311a4e3418b8c8d1b2ddc0478b788d0f293c3438d2305b63482343ca4b1a421f2c691468599560924656450194a2148c28089ce8d072e142638b868d0335c46c18d851aee35e46b58aaf1ac119fe52487f311fe19de2bd881e8ceb0c7419d831a8cd71eec4134669920e240c52e466780020be415d82b08b8b10242078a49149a21bc2e287c3112d19462ff86010631193e3f386499332262a1c2c38510962922323c6e50c720a5c18e463f949a18fc577889c8c8b291c15182ad0cb118fe44a8a4c8c731b8415a86e48c6b0e1c1c0831a8c6329444e78aef13ad18be4c38ad5131d18b652584590636011c27c4625927a24fc18c45fb809a0d5a2fcc42707e517de0ee81df062d17d61198139040517ce01d80ce8be311c418d8037019d17be0ef80768bdb1fec40083188bd7131422084668bd310ec23485e78912122c18d45d194960d741b08a770aa6291a2e7c85510be0c722e6ca4d11362b8444e429d948e196c14e8656810f021c051847e8b83225c52645bd846a0c6a2ddc8df11c60c722dbca4d063a16fc248889c8b6b1bcc52e44d789ae267452445b3891604ec23545af891604ec23645ad89062a2c23e459d868a122c09d81cb02c9014e029859d149516ae18e800508e1020e041831a8a0321fc28045a98c0a23ca2d3c3d91b99169672c8e5b13de29322d1c7570ea229722d0c6e915861b9a2cfc7ef128a261a2c6c4a71045162645b8a4e86b70d6c525458198c631e211cccab047232b22b9c7bb063903d607a8a468ae3227c526456f917a2b3445d452593ee14922b6c5bb0a0915ae28182008ad3283428745679c8a0d347234565953209a207bca4704fe03da2b1c0f7148d158618e87bb113d157e3cc879d075503c65238a7f01e115766ca8da68ab737b41a58dee8aab39942aa4559948e0a0c0784557892222da29fc53f1cdd155629f8e6c8aa724cc52745518cba2b0c32f454f926e165c293454d949613841ae45498bfe16e22a3c9ab131115164c58af91311150e70c848d1c351506524881f15ca207229fce69069e39aa293c527148d14de38c87170631148643c85208a632844519452b949e21cc25c89fd05be1cfc15c831c8a4f195c56786588a4b27ec52e45238e2a1c4c18c452190ee0c6228fc74315ba1cea287c845108e2972286c2ad0639) (ReplayFast.packedGroup 6 0x1d2e3a5831c919f0a942a548cd850a296a465c3f515560fc245ecc8b193d22ee45c8ae31496163c4d5845a8f131c8456f87889173292c2c789ab0f5514365278a470bca1e0416f850d0cb922d6523892d116922de5278491063a1f1c3e648b5948e17942cb86568cb715e41cb45c98cb62b2c249428b8f260a2c3d94561949a125424885c90ac11d5e248831d0f761f52272c4c509c91abe2f0865e8ccb1aec134450f84ea09b2174c3190d5e0e5a173c2e705d226220ccc199150e067a08fc4a70eae143a08ec11f023a296a2ecc5d90cca198a459c57b072d1abe35986af063122c613e827285bb14f43d582dd0c8d22be21e843b062d22b64a48a5091571ad4453c9ab130919ae1938aa1065517563358a488b7317542dc48a383c6078441144438882110a450c02f02d61e9209dc13b0339227e03f80c6913b135409f889b832a2a3c0cb4899837a070418d45ef80fe17ba44bc133032d225652889e912761982415c6110cbd20964858a4c90470c3c1888316904323dc526450f8a1e1d44253481f92821f243d847c391f62932165c2cb0f86292215fc2bf103b293447b85c08113022420ac24703f10f1e3458835196e1a841d48cc9078e1a5441d8ca3082a355c369885519721a646c087d30aba33346c88da10802105c6ac8d6f1b06364c6d188631b6e22046e288871ba2223421f88271bfa14fc70284051c220e9c70f85550d061a3240acd9d1b651fde6ce8dae8fa735ec6c746d39aa2359a34ccd511ad9105634c84148d2b1a6434a46a199623312349ccb1199510462088c9a8d17321c64d4687990e32821fdc3fb18f105e60bc8c548ceb30fc62a45d382f2313a20dcc3f189d100e1de88251af90ef61de88231ad10ef62e983bd0806106c68b45d38d0e354a1dec5a5077a208466d45a58ada207c663456d897a207465944bd8822205464e441188221fdc644441187f61a8463d43fb870e1044632438782f20fec6284179878a05e4620402b801e003418f804d097a00aa1c0c387109a213c1c086748a771bc40e586d28a330c842eb856c89e7289c3e94451944a1a2a219ca250ba50f3621983cc872310cc1c841238866048a050c43301410c56219831485a313cc168405789e6015a127c519049d093629d824c871b0e3441543b9871a2f441dc869317cd0f161c683c508a22f4a2b3c5670b49209e2b388269127385471248919c2e388a446ce151c45222e6ff8e0a910f37fc70448819baa112a43ecdb91b95218e6dd8dc890bf36e46e4485b9b2a36a242bcd971b4d21566b98d8690a735d46c3483f9ae6362241ecd751b1120ee21a8d5c875333441d4483999a60ea241bcca9197920d66538cbc906732a465f482f9902324a005c00b18e120b60058c6e90572f441e2438d90560e345d4482b974a2ef21d3ce73074d106673883a6880b39cc73b43e39ce239da1cfc39f18b10eee1cf8c5680170e7c0058c5a87430eec621439f90560f8c20c840507420e7c606482b8776311a414c3bb18890e9e73a83a68a7f399c29f45a59cae1692413ce550b491c8e72987228d1b394439145679c5a159a341ce2b0d19156e714868288973784225443f9bbe10fa216cddd0ab610b46f3455b8ab637c2412cd6510471a1c6a744359a3e10d220bcd1d082d105668d84148d2f346420a46959a2a100a343c41b0d2a1a5c68986871a491a5e34b8d328d2b1a546a043a999c60ea2200cce108010f1e66f83c68da333741e3469999b20ef220dc82108361a6466b86d119d11a6634c8cf69043330c40fccaf103b326440acc850fef31dc350cc61082331341fdc17918790f165f283b882f31a4c0bc841107f6301c5f183c482f305e46184693979e11465d28bb8872b2cf41ca43c196760e521d3c451074e0f0474043a7874e3a22228c4510d260f0473f4693874e3a1a2b3c5671c861a4c71c45678ace3932346c68d1c821a4c71b468d8ace392a341c6831c7e1a4c71a46838ace3922225c44b085a37aa225c55b1be910fe21f842d1bd110fe2ad8df2886b10d421f86871a5910fe34b8d3a886b1a546a44417882e10d43438d2a886b1a5c69c44178d2a351a20ac415082e1a1c69444178d2e34da20ac6951a89100e20184150d0e349a20ac6971a69100e34a8d4287530ea420186d119e1100e34c8cfe8803112c20086d119dd100634c8cfc878f10fc1e386d119d90f1e34c8cfa877b10d41de86d119d50ef634c8cf887770eec20b83a11816100a1ddc17918690ee61dc841508020f1c60443b982f230ca1cac3bd0d061a341dd839507721a822a9cddb08163762218c553148e10c4525892f149d0b565258a49094e0c7441282d508b516d646288c10b6a1242351c5110d4513263f887f70fce13241f74811827e08023fcc17704d116e619085bf0b7101de190807f00ed04ae19c843d026a04aa3f6c321013601da2f7c3210bdd0ac600082bb08760ac23f0c34b11b624e23efc91f125e0fda0a5c33902fa052c0954531801214c22a4c3210a91153e2a78a468a0b0c84282428f85120a3a27fc6f103962f845ef86730da60452247c4dd069a123c1b884fe8fbb09a4548826c8fb7037c073846a82cb0d142458145037a04ec0b240f181e203d216fc2df149d02de19d80b68f6300043d847d9869a26e23ebc0050fc114f641a8a4a86ff0dfc29e45fd8676))) (q (ReplayFast.packedGroup 6 0xb74322833b0a7a293c2a787cb0bb61e0428a86cb08f9089652589ab08620892365c0350bcd08965258a4f0d9627f403c82248d1f32ac3ac8cac877336c46e0438d8bbe1ce21c4c38d07120ee22a7ca4b0862291c2cb82dd0bb6153c34746cb8c72165c523827f13fa2552347c54b0ce603221e0c2fd05f2166a1cac3c1007a0e522e2c4a70f110ec66aa8d6a868305a415741c598ba071462f42af8636226401a8198844b0b743e6858f063901e61578a4e80ef292c42488ba80db2944526807713da1444036811f04da01e4106881080f30ffc206806d0682047c5288a4d00ee27b413682810a1e234c28883430412204203bc07900da0d0408f826d050209a45288a4f0a1e10341ff855711a61dec487834309da053411286cb00ee05d418b407980da0d0408f826d050209a45288a4f08122924332850f149a10341ff83b10aae234c276834309061a7c0a68147044a0b6416b82db127a01e449789250d1e01dc4a943b1949e01b41a0811f04da09fc52382810fba1994287840d07fe29442ab88cf14a201b42ab8341023e09b413f828104d2102452487dd0cca143c20683ff125e234c1a1869f029a089437480770dde24e41f787f902ea10c42a28317133202a42e283b092a70c7c18b407980060c6c0ba8079062d24961908175062d1a3e1ce868e921f09b413f8a470502102452488250fba1994287840d07fe155c487855704da0a04332850f149a234c3bd834313f21a7c10486e90e3a1bbc376808f0f6e1fe4354899b0a89243e46784091492209420683ff092a023c38e88d304120d0a467c58b0dc2234c34f83428b8b140c38645578a2a1dea1a1c47d154a12021a0c06d149a2944525834103b61f74136827f0cca26ac5238953031d0d062048a4900da209408f8a4f14961f74136827f0cca26ac523892d0b2e1eac16e86391092176c4678494831f292c2cb8a4f125a0b7403ec8c70bb61e0203ace031c1d01b62048a49104a2934528890f12ae27b44f48511023e09a41368925149a17141f78a4d13da27a42888075014a293c4fe807d0606102420683ff00da055c094818f014a04a4386418f91a611fc16b85170a360b44167846f031e11a2036ca4d0b8a293c4fe840d07fe01b41a0834305b6257c24088a9148e24442f2855692bb1d7418e4925800604fc0fd8925068f02142f342cf949a0b2c51e82ce8153135c4a140758e3a080403f8075127101f634f807d0e7224e4263807680db10341ff895d09ce0d1c198895f08fa122424588d30152029c4b1831b014a01b405f871c92c7021411e871c92bf27f434f895f098e1ce22e2c431084e1714523495f8d3e01f42c1893901ea02e43d3495d88f2120c34f88a90b06291a4accc5d0df2317a4abca510ef627f452749519906322a3a1c69b0dd20af43a1490f921e10245258a49109222ec527490f92a22944526851113d2292c08f87dd04d21aec4d5895312aa243a492c46d08d2135c2e5490f949a1024527890f11c2124426b843115c60fbc2c4813f02ea05c4263846700ee24924aac69b0e820af43744953937626f43fc898492a329443bd8a5113fa293a4a7c28304d524f64a2893c929b32ac3ae8cac929302e407a45bb9b7a16ec6df480d901a17024a1c13f08d9250639f82b90e7124fe4d38530855315c415485c0927b1ed43d848a984f20a1c469411f94a2047c4548a4f13fa232c2048a49104a29340f081e30ef624e41f78431084e291c2f288d10f0223c444287ae9153047c52881db149a293c4fe81e103c624e41f78431084e291c2f2891111cd172e165828a8b8b293c48889fd0bca239a1d8ca4d13da1dec52389f913ea10245248825081a0ffc16c87bd0d9617141658485090e15c42e08a5b115223042e5800714ba28344cd86610f260e7401e83b10b22195a49cc30906060c5a08fc11f08120fc417e82f90b35047e5258a49023e212445d8a4e923307a40f58316922b09e4135459b83c2078c18b456994961eac571845a84a705a4135411f94a224540ed8a4b1356292452789fd0ef615a4218892d1256246457183f5149a20944f289df023e12442c484c70bba1754253831d09ae116c3dd859b0f5e04fc077803d04a515a652789fd149626ac2b482af11c524de62e86f118bd24ce7068543111a384470f88d4921f2924527849111c210c457183f50b1220942ee85d491c3238452747d99bb220946ed42c19a1e0b2c688425384a6065a08fc9ab03b21a6c3a08751057a0b0408f8a5d132a1f62157c5dd0f020abc39f4569949626ac4fe85310ef6243c34d85e30e820bb43a882bd0dd20e4c4a287c90ece15a43d64915949629440ed8a4f122a24b4523828302d209aa469c48711a524be4128560924b02c418b4915949e27f452688e1149e2444523828302d209aa487c90f097124464fe85e50b06243e15c873e8ef71d4c57c877a921b165c523469197c22f7c08dc11502360c6a347c3190d221a3a45fc31d09221f1c45f49019b6a371203cc0790f4d23f60eb81ad0452191a47dc96b12c61b92450c04f114123c6133821f0a951f365258a4f0f8e1f3417287ac91c32384473c4910f0123960868a5a91c7292c253831d0f8e1eb2470ca4f159a177445b48bb9176292a46bce051c22387a46ac8270d0614fc34683e30aaa1062469c48514b5234611482950a95) (q (ReplayFast.packedGroup 6 0x1f045244b0f888a19c2586cdd1087d2c2e2f68a4a961314543ad4b078b2e1b82027c04f0f49136626c837e95d729445758805160b0e743b34b03899a12142374afd95fa2942580c93b13d21d6a57fca4b05120a0c4d583930b2a0b7257ec86513da1c0c4af4afb949e21944fe878095e721945284a2b8b2228aa300c5910c010cb64f3832c92a7292c4a986e295df1dec52849538f92254a574c42707f129d652380f314ea03d2572c553110d25de0b5897695c3312c6294adb87062b0452d43fb870e0fec2c081c518952b6652786df14992b5e52380f314ee158a0ffc06300ce07fa51dc0850d4910b66e08a3b1b9e10b2565ca4700a21562037c06f00e607fa564c06900e207fa563c7910ee52b0e010801f0d212b066bb83851af1189631287b90f610e0e6bc8d7706ee0e0c55fca4b0d9a2922557cd77155e35e21bdc37706f6296a1c2c38506f6292a3d5c5970f552af652389270cad2aee4938ab991f223ca559c7e709ae263a539c19f14e60672558c5dd155b1d7439ec73f15a61cf2554c48b028e0d0a3f5c17102ea0c5a185c39313090bfe18582ff14961fac5244aa391a6044c08c85e6953f179c035c1fb00d6080254ecc970dfe327c65a48d5976e23524e7c83b199a2154200855d082e217c6ac85531ade221c6c1888d1b26209c6d1853f1b6a273c6e285551ba21a3421f868311af28e446b46818d02275254cc0290191068601a81c1034114c63d185308b7b08cc2de4a9392de25042864a918bc61c5425c4a8b90ea178c32f4a85995632b436e875f14b90efe07f8101077e11c2367ccbb0d9e325c64f45518aa2291a541c68f129a0c720e6c1cd03a2296a01cc6d500720c6a540ca391c0929fe06181fa94fb171c18e4a7b89c611e253cc61d0c360c6240ec08f103929c638889fd13b5020e0ce817f010529be3c8873894db011c0784a6b808e0c6a534c03b032d299e02380f494cb00dc0644a63826e07ea530c0370635297e144874094b303fc14f4065875601940774a579ac2292c6bf8d810d9a35343694a558f660a2c172831c94a720940648909149929165288515149e21cc3a94a43818e01a4064454f8a6a153a0e5cc5d18be072c0e9831a811b07ec04681fe8927165c2494a4181fe040452d412f825e050e0a187a89437383444688270a7e1c7c7088e1f0d061a342aa8a1b139d28fe24482c308c928f6038806903f1255e09f893380661f2e0ba819685b71f2c16d8a4a91ab0e241e28991179522061a2831c905329344ab87c48e3f1c7c49946978e3e23522b3c71f0acd154e2a988808ab71c7c2ad442d8aa610b20a0c14110511a5616086948adb0b0434b439582820e542b68cca882f0b0420b483b858220ea1d0c141074105e61ca814102f10e7e0a0839e877b05041608395077910460a08395082112f60a083950979100e1ca81410582100c6c745d3872a05042e945a582820e542d247d9872a05042b68cc487f705041ca83fa870f05041ca8386878b05041ca83c4871305041ca8388878f1f64160871f0aa60f1a417c00b105d209e38f88268d071c7c341488b8fb2222a443c7d9110d10fe2a9843e8897154c6eb844a94771f646fd4a398fb237f251bc3ff01950b2e1658a4c946b03f401a80cc946705343d44a3184fe12c2252c4a509ae1512517c779143d05fe0cb8049033905f60be817f062d28b625284d70a89180630086b9072d283e5268319141e1ed42e04a2b8c021ae445941838306061418b4a298d761ab2513c9e7086e296a512c177032d287e3ca86b50ee5284e3e28adf0f6d283e436886f0631227601d889c870335dc1c08d789417102401880c694132924018866a940f32ac1238cac940b14e450c87dc93ff0be417e831693f7294438889fd0ecd27d62ee858893e705c413449f1943222aa4f7cbe10cda2f7a4f5c27f04d9279e1b3836914b51ffe3ff89e3923e23ca4f0c45905ae0d824eec08f0b8101f603e8a4e93b3021411a820293af04fc01d84d5034127566b18a4b1b0636143f4c36d1ad6352c6aa47e38fc61fa418c49d38a7218c24e8c1ab02f6148c528482d8fce262a1ddc999131d002e0a0882d00160714625400b8776002a3eccdf7115a37e20a0cc030282301238fc71f149626ac71e42c1858229322a9c5530fb229224e7ce79074d1d5e3ab8a4c939b184c2ef865e93970a0c12949c588f211f40ac88d2937305d402649b782ee26d627084ba936700bc06349b189c211e24d6c02f098a269e09f8196934b1a6c37886e8934305d44bb413b837a04ea4cfc639094d267618c8393132f185c2c8839693232f840818bde9307184c30b8318834b25dc01781a50331172e52488f70b950136026897692fb2944439895e92ef00bc3d24227844e0a4c2a541f783ee07cc32b496f8cba088432b495f94a227f43bd4957959215c24a9ca4b1356165c1c982dc927f138c25d40a9933202a22a4c5df0a9124be4c1897d0ecd24960c0890f850609aa467ca49133a1c82371ca4b1356165c29e42e18e420b843c9467185b21ef2293ca470bca149a15cc2b90dc519be338866f14b9153e0bb826a812f025c18d437386e60c6a112c9f9127d047e52789fd0bca1dfa036c06d11960fd4528811f0fba09b4332822504fe153a3e6c50906fd1b2e152829b0a95153e52589ab148e165c370869f0862) (ReplayFast.packedGroup 6 0x1f4a1cacba317260e5242dc6cf10b51576367855c82f32e8c0bc441197462e4c20844bd97462e4c25e45d39746174a2d2cba3172616923eccba317261f621c3cba3070d0e265d18388878f21a436783c68b032e4c2c0482f972620ba005cb930016320464a453f90d214fa2aac8690aa92f0e3678d9097832e4c63f4bbf972631f25dec6cf1b252eee288866097731ff45dc47a5894e15a2020c0410f491d2e19e80f08e93109c1f7432d87fa0cb2019c7490e9500ae019802a826b04d43d446e3925a1b8a5dcc8f91442183c4f148e59442183c3b9440388d62394096c467025a11aa1decb930d9e2e8c1de87d3172e100a5dac8ad127d2ece11c8c96976332dc641868a975f19043c94a699332292426b8a68975b2944435889485bb165c14e82dc975708fc52d4ba98b2e26ac3724ba7807a0e5a349c69308012e9601d8ba4952b1c5c4a38a948657135c4c342b394920c6c22c82b306552e9609a8ba189aa065a5cfc9991276261a083c10701460c6a5cec4590cd52e6e04982029733292426a8322972f35845578d6290d339844518e628d9f29346c58a4f10d236321d2cca50d9d0a5652483a5052a2b9c3d74b95848e090c18d4b9398e6079463a4b9188120fc25c7c17b149616545854a8988de2a242354b8d8b7a1c725c5c82514911fe629a87f896df29244848b6e9713221c2048b7a970f021438e4b858a721d6a5c1ca811c212e06350869496ff09fc13649d9827e276233ec865149d19ee5f08bdf0cfa19ec52e4b7d884e0fca5bdc42707ed2c2e5858568878b2e8c1e288d49083165c496884096f326bc6b74b778cd21eca4a1c4c512851db63b68cc096eb1fbc3fa831893df116411e89e6878b0f141c489ef17992dce52683f307de242c43d857096e3293447b857096df15ec3d74b6d811e1f125b5c41f07fe0fca203c2c30d4e2a2423743fd87fa101a3e5c02f0f95010e01a804303292da601e803b0f5d2d9e2ca8b378c1a22ca599cd770c6a35e2440c401196a332242bcd77110235e234bc6930d42100434a8a031aae214c3408d9310ae368c42f8db515ca37145998a1a8adb076c138414d829a04aa200ccd50ad90ea666a8833194a0ea465c883b199a2154200855d135e217c6b78ae51b0622346c98b370d2d1a5666a869496cb3354200483999aa20e25b1ccd507510ef666a83bc8807335420143c799aa0f1a5b0c8af01512aee3028aba96bf181447f88f2939f1ad43ca86e4861726ac185421d99aa32444198ca3075225444e74211843a084438e48d79aaa35c4340883d1b26215c6d1885f1b6a2b946e2888d161a235c34b46819ae21a0225bca5110d612da5aeca51143a21cc3b34b5b8c061de43b94b59827a122c2364b578dbe36b24a8ccb90d9e1bfc4a84a5f84d6159452f494b89ae252c45684668e871d0c566895496ab165c3ca863896a735dc4278d78916b22d43cc8a46871735dc6bc838b06e5075e0eb81e70ead22de03e88b694fb29f45264b51800a0c725a7c085019d2d3611982009697178432b4a7d94fa12523dfca4d11861efa53dc14f14f529de11b823114b5026604c8ad68e17292c1b08a7706b91c26384870b06312d266bb85cf1af12d1e52584eb00a20d5a45dc8fd11752c8607d8a3a931b13b424e898c952b294443d87669467294449d8a171641222e3dd88d90fa90e7e445839f0cf2314a1cfc39f18d519e662e8c5f152a312a305c60b116519ce0bb874e888f19cc33c831c83bb07742238a32952f2a5c0fc4b45807a067a5a1c043004e067a5a0ca4910421eca59fc5e515252cf6144879104d52cee3e48593063118562f2896e87f30fe420683ff14b514f616d82d90a791846308861506312bb65258051084e0d5a0e1c1c3037e296a564c5c30cbd1f3e527877f15da1f3a0ffcac900df01bc0ff80b6967314d40c08272966f368c70f8db51c222cd66e28b33961a2a02598cc3b0cea319c63481c51896106a597c28904fe243437245658aca09aa596c7b71256102e2058a489657166c1344b2987261b82593c7e7149522c60ed88b0964b28641cc87910c061dca3fbcdc11b861b7c6d687f69647248c2ccc43107e5014e2cc8053148d0b6e16d8a4e807f0e5c459803e90f721ec52747bf8f7e20a2203c40714b5149e523892d0a4d2c86435883695bb32ac1218cac807f00fc5244a9b90062014291483793d228e2419c837106632ac6568ca31536325a54fc8f710d623ca51cca510cc22b743ad414b8c2218541ce4137826e052a443cbcb17460e222a9cd771af20db442e8a48809311ac0ce81970092179a21ac5530869112e22584348da3112c443456d8da215b2445c39f18d910d651c888a882f28e470342c1882e0b0421a8d5e9407105c6ad49af882e356221fcdd3087d228e5018a4e89db13b44d78a4a8c4b228c0fd445783521892229c45308ae2a7a587c59b04d928be3018a2e945714d40c088b08a6326a4298493d8fde24f2332c6b50cc9207e43b881e860b0c145874a138fea28aa4bbc04b12ed22064268635109e2202495ca131499089649582248f131e24524466b8cd629221d9c08f076519d60a086748a0b170c2f185048ef71dec5284b1f81961834304839c963b2014401831896371f044cc8792963327b43a94b1793fa1d4a58ac445088e0c5a589c9e914a115be2b78a4e9623)))) (q (q (ReplayFast.packedGroup 6 0x2f7e110831c8ddf2f842238bde8ddb1bb43778a5c98f32b8c4fa420b84161e9a628c78b0c8d133e0b48c50821f2924267810e981f0e2420d4b0b9ade2a766c18bbe91fb292c2c788fd0dc21a74585455b953a156c65a8581000a303a634c03b0812031a5eccb7d04f22f6208ecbe1023a2f7a3dcc7fb0f712d6e37e8b5a98cf291c2cb87990a4d1d2e19b874a9867320c645868715392f3e3e4886c975736dc6e24ba394022e8a0e7cc5d039e317a4f7c69918022f0c3668d630da51a5664184bd17022ecc34a49e793de08ec4f346078c0e2f3a342ccab195a1a145d54c0588b213e25decc0518b92bfe6d5821c83bb31740ee8c5e8bfb0c7424885fc911706340b18afe8a9306a40b1854890732934481888a826f10f40f08136858320e41604b6396c60b0241dc839107514fe5b1883a880b14fc20243e38a7e0f8a42dcbbd10b52f065de8da4977f2ef46d1439f873e2f025b2cccf16c92e3e6348bbe878f20bc1e3421d801608725b3c7e5186515f62be8a48933b2c744ce4b3798ce294246fc8df14991bc63788a4c9593219c5644a95952a2942371c6e314952cbe0b18b8e8fe71fcc5b341d783e2075a339c5350ce5115e0c68456945709f4597493f887205b4262893e931b076c515431385fe0c4a14ac7f3166d099e1338294927b135c4c6486d90da24f21dbc2db076d041e0398106805705d40154c7791ee278a622c39916ea2622537ca47148203ca536ca4701fa29b232dc5870cb51fb603f87ec8d232f845ef8c450d2122c62f28a6e85a737146d58db4812b0b4c3de407b812a01ea3ecc1691161059e0b58167062d1a563ec86948933126470c4c75996a1a4a639cdab075110066d58db0872b0e5420047978f5e2b9c3cb4c718a2211ba637c6090c1a0c6240dc92317c5202e40d880b0a891e8e3d18ba298db16043434c6b85e617e2633ca0d13ca1d6a2d4ca170fe2248c2d4480f8b16152a3d4c8f90c0a1ea21dcc3b9087d2036407880c96632cc45df4bc39b022f0a1a1c5e706852e960b88ba498cb186c58e4c6388120cba630ca51184628e21dac2db0769316e5e6838898b31354204803b05e616cc22c832e98af0e4c2f68544910f272c443410f821e0c8a5ffc5e708dd0eee49d83ba89ff160427f8c5e950f2f845ef8bff0d21237e3dd88df16e111be2378a8708d131560e6831a98a30a0c1394c4f8076135420489ff065d31363dd88430f5d31266148a4a988f0d141c544ff987613fa350c6a10d293116002844698871fac1344417882e3842350c7230d4121a66bb8d7916a621a2557c2f31495295e5e18aaf14ad31066b58c00987f09fc2584c3d8b3609ca61cc4d70a8930de09f84d30a12119a61ac503090e11a254eca9d047232d2619c92713062a7a5d0c03b174130c64438389179a03a44d04c2f8372312a616c1cd032930ae08b8aa298530c244dc4c2789ae2a2227fc58107f613fc62e4c259426308e4a285230df20e722d2c8ad0b4a3022610c39d183f0e4c3924c1d89160efc1a34c1b84f209c2499c4d512653056524803b081230546094c19999a2d924abc957115d305e4568bba982b227c4ff4c13949200ec5ea4c1198ce2efa57ac98915ea2612607c9591505303660482b8981705c40a642938b360a4a604c8ad08e628e42888464906f294449d8836980f0fac6e64c058a76317a601c1c713cd30066bf8bc297ff0d142234bfd8836160246ac38911aa1be45e64bfb807a00ec3c9420b8416080a5fcc36505dd15f6484857c8933126470d4bf78b0232325fac72517e7252c4c44bf183b62042391c5810d15154e6bb8d790aa6216452e455b953a32d42c08a07039515562ad87230aa92fbe6ab8d6a97db1a2c5c04beb9afe2f0c6cf4125821604940ce46f193d21bc2539c16914e52fa65628be7800a2a0a5f2c13908b12ec662e8c5f03960cec0ee4a9d991a325c54e8c9f1761238e6d8842c8f9b3324200407b80f61e9a1fec50914b501560298054846f076c281823710210cb6524832d07fa1f32196ca4905e60cb22d2c4d7131d126e2d286948933126424d831a8afb129c2be47d794961244471831d094e2b8c3dd87d6868f032401a834701952f8e47b87f111e52f7628889dc96970db46a54041948e292c0208597125a2d2a5edc40d06fd2f662068a5a8fa71b4c3e94bd78812352a5eaca4908120c92593cb2714912b3e50b84b692a70e7431845ff9496291c2cb8acf125a2f542ff895297ab176c2a545498a4615225e9c9df15dd22de527892d116d2f46218892307dd27d652788c713e92f3e3878ac8979307943888268978f23f445c4ac98bc62b225e2c86111c101060208a4a977330ec1fd4ba392621dc240fc86117711be62e185488de31f042e041dd8de21be418e4133826607723dcc7b9103d145628a875a958b32ac5ca8cac8f532c7449188f2808317b4020429382661ea2110c22105261b922bec7890afa17524d2c9a503390af60a387a0857304fc367429d857a0ae2020ca4b0b2e24b414e8952805b00b402047ad8fe21ae45b3445b9496116c56287ac9727014c07a4869909a0c72346c68d0aa91b3e28889e908cd1a5e43486cf0a86389c343868b196a1a5a46acba311a9235e367886911ad0876367886904390fee5c98ba307f50ea636788690751286e4348a1a8e3f21a438f47d38d9e) (q (ReplayFast.packedGroup 6 0x27a44af853914920c5452582f31825043e09f843d12ae30242328c1503c6286429c85030a1209b40ac8a491826102401d807f05e6043c0678a4b1482319a1a9cca114f90cfe45684ed106e27a429c895f0e2a1c4c18986bb17910436528810d0806293c15c895f0e22330464b8c3b07420e7c57e8c83191e328c6258c53021a2edc1e2841b171e254460c8c8b193e156c3e68a03001620cc16087130e2a079472789fd0832389c0958dcd09da1b7c1a98e010b6630dc54485431b32121c23b8a4f15fa0ae44af8711021a13b420c89fd03ca1c543898353151212246cc85431c1a30dc7008b751982325c61d83a1073e320c6478ca31896314c5db83c508362e3c4a88c191916327c2ad87cd1406002c41982c11c9e389c0958dcd0dbe1b34429855d093a14e45c2898f073a0f1c1a4833f190e150c6608c9718760e841cf8c8f1946312c6298bb7078a106c5c789511832322c64f855b0f9a280c6aa8681177e218c5728a1b15022c346e28dab1b690f1e3668c971ac201dc597884310262ec45418d4b0b020f1a24ec4ed04da19941448159194e291c2f28597175224b431c8227116d11de5258d6309ce35bc41e89d50aba2efc4318ae514362a045868dc51b6e367c1df8c011ad635546a584090076290c62c44039492305401d8171112d0efe1c5896315b50d4e49d8313170a1992198ca4b1ac60db462043239b9a35bc6c18bbf10c62b9438f8a81161a37146d58db4862b284438887130e2a07944fe87b904da148c1c98c57051216544c98b290dca18e439885b50b122b8c57d410d949e0ae44af871513fa04ac276810d106e1d6c2d9839d062a293c095841915fa0ae44af8711021a20dc61d83a11896314c64b839f1906323c6518a8909122f6c005883319823064160871513fa1d6c1ce8945072636642a185b31c021c4c7278e271b9a13b436f8b75184a263c5238bcd08e20e2420d8b8f1916327c2ad87cd14060c8c4cd89950af616542ba862712562034597835306aa157c11286e50c7216d2191cd631ade20f44ea855d177e218c5728a1b15022c346e28dab1b690c565248c13081200ec5d289ff05e60c8c03f8a4b165e033c63380fb0c69043615c895f0e222bf4389871503ca1064276853915f227cc134866504da0a2408683131492304c204803b13fe0bcc03f8a4b11fa033c63387b90206148c2ca8b2f0f7e2ca431c86470e621cac2e385fc86272dd4324410d8b6630dc544813f090e0cc4086815902ea13b463383bf115210841ff83f307ea0d2406284ef0fd613d403f8315019e00ec189433194960cc45b5870d12c6029c63d85e6866304fc5448c3702b22aac49c833100fe1c740528aa308060ffc21b80cf006a041a20ccab7095212b424e8a510572257c0f2871104d10e8e24886f70d510cb63c786b511c904b64908a010f361dc2095cc9d149e04b41f6812b14921354609412d9466293c09f84ed14a2326c50b89fd025a32745198a4f027e294450b84ed0fe20cb464e87f11466293c09f8a51142e13b4282898f09ae302464e8a33149e2bf409f8c35186e13b45288c9b1982325c61d83a1073e320c6478ca31896314c47b85a9179a0e2420d8b8f12a230646458c9f0ab61f34501800b10660b0452385050fe2285c4fe8e4f1c02389c36f82b9151225f43ad8d99021a12240f28bc9073a09b435d87ad0c1a056413c88a90a8a292c6b18be3084e2b6c1a58995133635bc4908855150a27542ae8bbf10c62b6c6b18a4b1b32291c52083ff1b5636d46e286d10e3e2a0421f8dc11b62367c20c8c01170235ac3458d550b02352c5d888df144d0cb62d284ed14a2326c3f88a1713fa30dc19684d70a8a263c35d871504d61a8c0ac846f194e32ba196cc37027e294450b89fd151230344be875b03ca1c541ce826d02b2329c6548a46825b292426a8c09151204b4606810d12fa1d6c0f287150e260e741d18a4909aa23e43d4860d148e09b43ff827902b20cb452543a3974a3052095ca33027e294450b84ed0fe232c43f888f707d60f941f68a33027e13b45288a1713fa14142d4898f148e135c6048a89181a11d423b897d170a1ef40f2839d12ca0c7c3d6829500a604ac12c83a300ca179a658c5a50fe213b4528852d07b2055450b89fd1962135c4c787150d4611bc60e8cae996314b41ec8155027e294450b89fd1512303460e897d170a291c38a8ca9073904ae09f8049025601ec18b4caf948e184c40d4ca98c2e206a653c8a907fe3072650c7bb105132765278ab714a214d40bb8bc9098a0ae44be4b3595ca2cd264dca1d0e2227f44fd8753115a144415c813f098a135452486b50fe22fd24c7c98f0a8a1ae41ce4c998b3609a255ec59b04d124364868abc98f700d40ca4bdb997225445038c7a91732a0c0018ac489ff14245ed4405948e2f2c27f43a7880a0e9a2c7c7f11442262214bca4b1172163c14b4b35966a1c7a64ac78115c61622472c77911c9324e51086191035322652588490ad2087e10f87ae990f352c631c03b18c532162ca860a8d971914365892a99030aa452a857098ff231c2df892a853b0a743a0456d9b8210fa13ec27d0ad931f60bb8564988f280c6b749ef988e2d22373cb9b032905ce34d8740826705cc09944199ac6292c6ab89ef1ad6352c1b68c00852f0a5c37343e387c6106263dc1cb1821) (ReplayFast.packedGroup 6 0x150c6a58e0113fa1b7c7138d6107420e7c6478e4f1b9a330400587dd03ca257c6d58afb00fa221452a8e0d1b321a3c1d4449d827e2944053816909aa29cc0d38271149e07940f1895f12ae1b3a10dcafd149d055605384ad02aa12a424e8a490fe20f6429c852d14a228cc4358a4f027e13ac4fe8a4b18ee086c2778a5113fa066c0d485050e2a184c28086a3148e22b460e846e89df0e743ad8ab31819104634a841109dd127624e8861149d127605381691466293c5288a1709aa04fc1fa8c0d034e12744be44f58d9a3532256c4ad10c2293a277c6ff170112b60538169149e13ac525891f14a2285c4fe84ad14922f8c487821b148e2f24309839d0c6112b65198a51142e04fc053816909aa29cc60681a712fa12760f2827088ef13141fa447397e62612003c553000e2b6a224cb110f25106662d841a8807292c6b086cd0fa50fd609f819c878f25345038bbc87232fec066438f87fe10841fa435187fe1d1a19fc3ff11a50cf6262813f14490c8e52489090af615020c7c41b07120f14095cbcd021f284c5db40a7814e29444328a4e821b0a2413640a7814e2942085ca490fce15f2053c10d149e10640958477021622b461d83a1073e002c57e8c83191e20cc64b8ca31c9e27f426b8e271b9a13b436f8c4b18a60cfc09f843b087a13542248d4b014e1c543898b750a8a263c35d85391791029e4e986311432330408784d709a6135457e813f1c9e27f4276832313a611cc4e98cc1027e373427681e30b361fac017826b03320a24053818f063e274c6a58c3b07420e7c0058c83191e20cc29f8c971946389c36f8c4b18a6319c3f386cd105a30a43588d6100ee21546cc855d072230644d78d6f1b062efc1c78d9f180235ac6aa87cd078e106c1c488d5179a100c18c418f949624e461489a116d6291c1a8870d0bca0fcc39f80c3049207e2087c53f176e0f146cc841b171e0f1c4a887cd183235544d786811ae22efc41e885b071e367c23981e30b36043c3668c011ad635841a483551341043e5258d63127235ac4d08c01067a35da085cc3b07420e7c0058a4f15fa320c6478833192e328c72789fd021a135c08584191c4e04ac27686df1896314c0878e01186e04fc26a8d4b031e2edc1e2841b171e322c4a88c9f1076156c5b289af06462bbc24e85110f1e1ad450c846f1312167c3a18e0d05fe1f9c3fa8a4b1842139c2f1873f1b3212b413181fb1022114c0478ab1047e000c01a87571546294a256ca4b0a86320c6e68b6b0d0a234c0e785810d161a4c6d588d6893b04345278419021e13546a58c9718760e841cf8afd1906323c6518c4b18a6063c5db83c508362e3c4a88c8b193e156c5b289af19821f346aa8681001620cc41d8d71107a216c2a18e011c9e389c0958dcd0dbe36645df886315ca286c5408b0d1b8a36ac6da4477821a1354524447383f609a403f87ea88071f2437143c79906325c5c788bd0ab50e4665c8be717b50e3e70088631b6e2cd2191c1e50e2a1c4c5ba8545131e14e4332418f949e27f408684d7083213b40c787110d6a2864303876713121fd41ce43158bca1e020c7ccc1021a135c527841909da0c5429c818f0a7205540868a4f0832043c26a8d4b18760e841cf800b15fa320c64788330a7e04fc61a8543186e380464b8ca31c9e27f4713812b1b9a13b436f8c4b18a6274c3518e0d128a251c612846f148e2f34244848b08e20e245ed841b18322e3c645832309aa242457e8c831c9e135c36f8c970fce1b3462b8ac90c52233c170884917622a0c6cc85811b561a5a191ca4b1ac60c8c52384270a72393c6e686df192e09541d58d99067a36ac6bb821c86470efc6cc8afe862b0434276831503ca1c543898bc90cca2dd42524315821a293c20c810f09aa352c61d83a1073e002c57e8c83191e20cc660853f121204fc61b8e01192e328c4fe84d70216389c09584ed1896314c577851108de12245ed8c19135e0c542768c670fce151435d866504d6078c1448159115201b41ff842107e60d2406284ef09ea0e441c7431594960c542738e0d19822bf42a18c831c9e373436f8c9703c6078449c8b6b0d0a234c0e78c111916327c65a87cd1b3236ac46b43158cca09b40fd881108a60a240478ab100061d0c3ab418f8e2a1c4c5ba898e821f13b449d883713d214e44af87150e260c4c35d8bc8821b293c0868a51021e30ec1d0839f0016293c57e8c83191e20cc64b8ca31c9e04342398e191c1a1064713812b1b9a1b7c6258c53067e380409f843b1b3230242328a190a721444660895f17921fac18a8a4f021a11cc20c833f15fa04fc232851112be1c543898b7509da10ec604853917921aec2a289950fd628640f2826d198214242818a111b32380461d83a1190627f44568b371c9e389c0958c4b18a6063c4848c5f126e25642da8352831f3044645815918760e841cf8c83191e11cc70c8e0d1b9a1b7c005807f0e3a029456d83c702b20a2427686df18ce063c26e834916d62f620c7cc3b07420e7c0058c8f1066325c6518c4b18a635840c78bcd0712106c5c78c8b12a2327c60c855b05821f3442a8a030aba0c8a1e3ca4b1ac61c341a58b6b150a0bcc6a58c72862b2edc03f83c518d2106c6a58b8f0a7e322c4a88c9f1832156c4d787cd1b56235a087ca4908e61064276810f115a29444fe8b37106e))) (q (q (ReplayFast.packedGroup 6 0x79c0d681d90a2229f430f8a50975f088440745f98b3609a2027c2ff0fe21f9c2fc8a4a806300c40274ba3948e165c49687990bca152a563c711158d2d6e52187290cd5141e2838a4a96a705d42b24b51992a293a59cc2890f1e09aa59ac39d14a12cb6188897696531f14414808f018d27864f0831a964b1fac1344b1983ca1d9a58bc59b04e12c462f281f69617293c2ee88c713fa219463c8afa93ab1a7c0a78738820b08f40824573949a15c44ea857282fb249c0be46ef96b22a8442146a3965a0b2c192465983ce07644c886ef148d0ab63518a5085470ab4151865885d30c642c882e893270e7c61d83a08793293452788c90791145e5278a5113fa145a105c409132507ae0f5820a91cf1de44734353949a24241a94af18e222c92027c011009d127624e8a4895c73224524481b90c2206a4e6c70715c5182e0b1860a8bc321842f0457d8afa291a359c6b31909228663f8a4c865b1bf4196487f8f222d6a330ca510eea2bc433042b185e20ac23f6c87f1399196632c8a468ebb0c2445044a98eba12a20efc1df0fd9219e3cf8ba28c0f219c30347ab8f56292a580c01d0032072a57fc023003e072a409cd4d1026352a576c03d018d025e236809703390206181830912320c0c49c87eb029900960688025010123961b0804506ad1fde4728a50887f1fdc21f47bf8f7e2942571ca19145d2b4602c819e95930b2c2374ab789062a3423f4aab8a6a31f2551c23302c9025e0bf809682232a8c61581110bcd2a4e123871c80cb291c213805100c9233e21c8535060e233a3d2ca4b13561e92305c7f50732182a13dc8611925041613d8105053d2a3e09f89a7151e065232bc99900762922081c6570206198a542ca51143a21cc3718af713f50ac616c82b08ccf22b43334a839432287a539c9990c5d273638a89cc94e3292c27082d906ad2126424831a81230c6c1618090944f00dc07e80c88a0f247c2834a2586de29da50dc08f01190bae1758a5c92a316f40ff8139040117ae09f85ea82fb1f9454f404f82fa013a485cc8b194a2542205c90b081528062f382bd863616f415e49e789ae0672324c5030c9104ce099882293ab0a6c151892a9327242c640497d84921d02215c07f107d070e2158421038525be5238bcd1322174a487c4390bce250a201cd4b08051e761bc879c862b293c491831491fb232452748e7827e01aa0cbc13f032d239638887668b5323fc43985a891bf078c3ee48d783ca1f7246ac52d0a66296a34ac865149d1a4e0ed89ea897b2edc5238bcd13221a521cac3c50282314c608841b0b0230cc64184bd072a2ecc34948cf898a26da316c01900360074316445796ea115c18c48cd95ba1a42426ca4f1282239a424c5e705ae120a421c13d091611a22f0c7e518ed14a642c85e089ff156c0ff44c1898214a427f483f827e07ea1bec491011e1f521b9c37d06e5090e09e824303f101be042806e882b021420a47ff924614323dfc5370cc11ef62ae885e8f73281c440471f86ca0dac38f47a985ae0d941b1450d92de14323b8c5bd06ea29da395c27711991c7e12289e68ac327b42b0412f825e0b5c18d44b794a21c1c50e84b683ff16f40ff831a88c3118422e82008cb31964568854a8def02fc0fc46e394a21c4458b4119830214d425d41138226046418d469794a21c1c58c468f952e07ea342cb0114a11a0603f82028c9309140fc46358862109c5494245848a090418d4629824e04a43d045fd820210da2f0c85d14b916d604280cc8b4b2e5410041ff810a07fa2c4c94114a915fe2f0877e8afb1e441e1457b85b61dfa04cca4701f602622adc2330ab5037e06b80df0e15156e09e82008a8301442138aed10960d8a277c93b14e113a650c8a5089c735845258855107e35dc6bc8b531ade21344d78a83095b32d45b244a98eb22d445ca449d92122eba23ac8ad13090f8650c8945128e31121ddc3ff019d0ea64d78b0a82df00ec20480c8824b179439f40a7875229440538865149d029e276812514a2286438880a7149e20dc27584e915fa257c4fd8a4b0a2222b44a28947027e11bc4a58c370572122c24484d514921f9c5fa8c4502de181c1578a3d010a07e411e8a3711a50ea627180a6835f166c59c4125814e138c2758a4b024a05a452883a914921f9c2a284d7035e0fd21d4ca510cfa127210ec01b00320074157421b9b06216a0aac7e707750496528812510ca293a092ca51014e05a4527812513d220dc4af853903ca09a2092c0a709c6293c36f8e2709d635845258e4f02aa37340b48cc1038a325c61d83a1073e380424e8a491a96150c36683a90a7236ac10e85390436127405384eb149605a409f812514a2293c4fe84e903ca078c4af86a30c6230344568c3508de11d4244848b0a5a29243f38137027e0d0400c8085147a07e411e810714b60ffc1a380cf121215fc01788cf062e212c21b83e107ba1ef210ec271185e314c6088e0d043a36621d4c49d1492029c2758a4b0d9a150c6a58e0109c6293c36f8e271ac2393c6e681691982071464b8c3b07420e7c4878bcb071219d460884a9075236ac7068d99043912a62758a4b02d2243c523892d0bca294413481e515f6220c4af43a992d6294410d8c83014e071461d8169121e2f2c1c486751822322c2758a4b09c6293c523892d0bca127452487e70d9a) (ReplayFast.packedGroup 6 0x7fc598838917960fcc07589a10b3503b620482f316f9018613680dd01da1af4592803b00c2033a074c0b503fe2cc41c48bcb0c8618ec1d08197016a2cc41c48bcb0c7615240eb8b3107122f2c509839d01d2190431586430742221c6258c53182224dc4ac8a4b13561f9c2cb879903c6166c3f5826b18620f0416a85d9125a293a0cbc1d9142618ec0cb85490739065e50c87631356292c21387790ec204fc5dd8a7f107e0fcc060807f09461fac0cb41d98fba09a41368c4b01ba314c6088b2518ba24dc4ac8189030e01fc52680cf149e1d5c0ec8afd14fd075e614859a81d3095c1308763187a26ac62440b58c760bb45248a13016a28642a4839d13f6293a05ac2ed149202d4598862b0c8618ec1d080e91426079452681d70d5e293a0ebc53903ca0e7431889fd149d03a644386f11896314c6088b01126e256452781d7092a1d5c5d8851106760adc09f85e881a3293431f87b705960ae205ac0d11496165c05a87f90f2a18ac3198a4f125a179433140d1919e02d61768a49002200540ff8b3107122f2c31586430c760e8405a87790ec21d943298a4b084e0c0c45886f11896314c09f88af18222c0457f893712b21804279851108a6239c5a1846e816b2cc41c48bcb0c8618ec1d085691896314c6088c5f058e02d417a8600816b00041768a4903fe2cc432086430c760e842d480d101d22cc41c48bcb0c76190c32082ed000229242d480d1002200541d084d71332265409f80b509da26ac4d48a4b05b222bc231870b149a312c3ed8c5308b6304205ac2ed1492266409f84d715ce2cc41c48bcb0c76190c32081ff07420bac1da82cb056e02d43d787d50b820b942888bb100d611b43808c1106822b821dac63b0c8619040008a490b5203444cc813f132a135c57386550a7209b413c80ed050e0fbc1f980d307fe10341da4655949a2924509862b0c8618ec39284730a221edc52785210d52271c3d140e98de20e245e580010b5215a46258c531822256449b813f0caa004400a84ed1356268c4d48a4b084e0b64457846306ae1c2c5268c4b01d2314c1388c11064a1f6c22d46558a8a1f9c5258655064a13cc45680d30e4a14e42644655942609a429c85491841194e50987e711561484527460192b224dc24a8a4e89e729342798495149d15a60b484be89e70e245e5851113da0ae453f80b316f5116e5d882e31072277c52e43b591a62a22175ca4d15fa293a068ca4900020bfc18180d10162292c4d5854509ae26644ca813f08ce14441da880d0f6e1c6c3d58aef123a24d417543b59492292c4d585450b2e1e0c3c284f3149a30ac406845b0ad20ed22d4c549072514964fb8bd288c7292c21388b0864b05a40c58c4b18ba3092176c6430c760e8426a8a4d0576005444e8c4b18a630444ab893712b2293c15c849483ff285c0ff8641132e0e7419082b30b52293a159ca4908122e9401d84d513fe0c9415d87eb028507fe42981ff1246293a0ffcb310c82265c1768389179618ac32183a111e60bfc3fe88030fe22924204803b03fe2924525838917960fac44e8c4b18a630445808aff149200ec20481df08c60c0415944638fd6050a0ffc1ff0e12118c52641ff83b61a4c3a787d91896314c3df8c110a2231745808aff03fe062c36a430181f62d3a176c6410c761fb4176839d100a1802176cacf142e2cc4315864307122f2c1d08bb90db2314c6088c5d18be0b1c176863b0fda2c7454d87990d3a160c52742ed91e624a432989170caa1bec31783010a4a297417686c70d820e6a176c51f05da1d6a36cc62b0c66190c6258799149e248c2f288f30cc62a6c36c8582977321cc52749978d7220144cb4acf959e18ac3cc8633124e165c33185e5149d2b3e4678a4a8997292401d84cb08120bec36a48cb92163062231cacf14a1117e22f846317a9137e20788ca89b7136c26f8a5a8efb2ee434545798af21c823bbc7770efa2972251c2ff09ae128c3174c4d85ae122455b485390e6293a41ec83d10a62e5c6b744938926291a620c3c508351ace30386b298671794617c92d0cc530ae6268a48845b228c1164ab9944229ca430c86115712ff60e58c4b17f930966298c108cfb0e241e28bcd0c0a2eda28ac67d0a2904c621e8130965329342b8840b16512d6e06486d516b530360bb8bc884eb09d41408a5a84df0794388826e867f103419f41d383a631ea604c1db04d92fd65288a190fed2c4648f87c90efd26760c68a470f3226744918b1097e7328c65c4a738fe229ca5f6cbb917d92f9e5258d610d9a31021e1ca470f320f0a5f1cc5d18be1bd437d8a5c973f26ac583494187322dd45cf47758e221dd2458ca4b05b22d1a116c69f045a22c243aca1914a11ffe52387910bca1ffa277ca1909dd00ce18e80330bba1d122bfc7910bca2502250c8750afd0cae45684a106552f7e22c82d706b92f6e288806a97b32dd44c347638ec61d943924b4d9496358c1c588548b931724523417f827e05fa43cc13d1699050e09f8ba0826304c40a146af90f21aba290c947073a14843574bb38e2222c20dec1bd0331025615b809496870adc18d4ad1968613e402f8ad0872f20141cb437394960c6c1b982d70ba124365aa8bde8fc7291c3ca861912191ace18c87e30d6529f620480ce8c8b291c496857c85431d0415087388c3f291c2cb864483b3)) (q (ReplayFast.packedGroup 6 0x75e5ba81d6912f1ad44c245618ac2320c48546b79aaa1ada38dc0530e3506860b681a08c7b023c31e8640910f208c49f487f949e24b408f487b881e0fca438c8ff06491a666ab869890df291c49186190c2b1e4430a48698caa1c8c5618bbc80f7078c03d47a989d6014421387a890b72d244348a4906da292a1c5c38b16662afa429ca49063611643d5483d98760f123d5c4090f55206640b881913b91c0662587009057144c2b5480d953a1be45cb8d6a8fff19545c04365948e109c536403180620c5a01fc805007d0ca6524836506511fe61e98dcc8fdb30645bc47e59876194a3e6c39d13e1118e5258017002a24e423143fd8a060ff233cc439151115e652484a70af217521e2c3c518222e3c33c8c408f7f1c8c63a47ab806e19aa3cbc03709fd1e1663688810d161e0e11c870e8eff0714608477985fe1fc41fb477191ea23ca13ec16904f91d9622282d913611d8e2708ab68ec3014c323474f97f6269a38dc0510dc10e8e46286ed07450de638d83790b791c9e60c82b28e3728943b8470f992e1c8a384c78f0e7115ae52d8a770ad51c1e1618bf887130e246088b8f0cf2303a380c14118a62e3c61d8c0e8dfb30ec32942a3905e0a8a0bcc14102f11be66c28bbe8db336145e046d59b0a216a369ca0310791b165018d708d7b26bc41e46b7935e35c2357ccb716c91a2e65b87cc8d0f264c647467d93263242005c99300150e7e1cf8c8e8ceb0e7c00543fb87f61a1a32ac3fb0d15194e1fd8c8c878b0f1433a4389871219d2305c7ff149d17664f08a4a85ab0b54528414d8fd60532174c61105d116062ec8a4e8a4b149452844e98a6a303217bc871162100c617b803089570bfc25542ed90de0bb225bc5df0e1e20aa250ca4f1246128220dc8ad163110160c6860a865b19b406743258fca278a151c83311962d8a081ca170fe2261a05ac9ab0c9d0186456893b0d4d00ce61d83a1073e00cc030853f1076330405a803300c214fc41d8325198229442048a190dfa30ec1d0839f00761ad41518b311922040c1d285610fb2312c20d84050b020c045de8b0b149902d66418c8f12162cc41c483c5179a2edc05a860314a21c445414325998209940a1406198760e841cf800b1066323c6418061149905061c4814085470e241e28bcd10fe2eda081cc91191a0e92030cafd149d00ce61d83a1073e002c1928061113a30ec1928a5107420e7c25b86af192220ec6258325149630ec1968a5108120e94081878f0e0e0bcc63583f307e2291c5e58431149e21ec1c489fd0bca2cc420d878105be32342c081dd18be256449b82a30d8a00ca030cc83191e20cc41d890b16620e241e28bcd176e018430184e914a21c4450f44b796620e241e28bcd139a2eda202ca47179628bc1c48bb71662106c2028c8c865b0c9461d83a1073e0cb41928c3b07420e7c00584b71906323c419883b12162cc41c483c50cfa2f345db806114a2287456386b702850cb65e5838916621abc648883b12160e946418c8d17960e241968bb7080a106c44e8c4a8ac3325c37f8bf2896f0c9461d803b14a2287437e83a1073e0cb45db8b21078a293459884b7175a1abc64888ad10760e9426a813f191a226c3538bfc86530b0c194432598760e841cf800b1496330429f86af0ca620cc5988c8f07120f146418bcd17962edc0ed86550d260bcc2b483251896314c6088c5d15fe256449b856114a2288c01d8409060200e45268a1310d627b4630456180760f145db838917962e242048a51060200e45268a4f10f624242b046af80163244419468188e2033a32accc10a7e194c13f84b08ca7325c005883510661bfc6418c8e8c872194527440388062922255c4ed09561512320c6a51716032a31dc47101720232315c79714910a6e14d82a70e7d1806254824a812f025c2f9c0e508cd0f6e28983da8bb7008400c85bd010a076c38e45d98bca248c3bf45a987fe17f2198c33114ae30022a4c1e512bd13ce525837106c10116022805d01e1136643d8a5081ef291c23880f6894730045e18b970da5116e20e84d8885f10bc27383da87870aec23343b58f321a742c142f5948e248c1e142ed8e2a1be2175c147091611f20a6c919029a0c5a172c53504d10b564fe85230ecd0ace6b18a4b107a21545a589ae81f303f402380f883ff0dc451241d98e3e1a020ebcb1b149103a607e8035019d01860308a50816b18ac3198a4f0b2e1e64619406180c2293c4328a4c80c32cc41d080b500c203a46258c531822256449b8a4f0c8618ec2628a4d092210e406841af8b2e30ba092c9fd024903a61c48bcb165a03a20cbc16d098a2ed2074c283035d01860cb806101d202d4598838917960e842b48c4b18a630445268959126e14e4321863b03ae0e245e5831f02ea30a40178271149630c44d582fd1846292455989a683af075c3938495149d075e0eb8a4f092a144441f41d7818201fc3f583170672225c26b85490566284c5ba839d0c5d065e03085390c7615240818a4914260e744fd8a4e820709940a140eb862e0c8403f839d177620fa074c06103ca14e405a863b0b360c7c2a4839d0ece27f4527406181d2018405a8a4908120f04075406187422cc41c48bcb03fe02d40748a49081201843158c6b1496133c6258c5318220acc2cb879500fe17cc52780fb125a2ef42ed810281d7) (ReplayFast.packedGroup 6 0x247c5e24b8f8bba1cea5c5c2ff0651196626b832887f72af432c83fa971329145aa4b6593ce2d143c44ac98bce2b2204bc4c5027e025c4a14b559552212232cc659177921a66258c0f0efa196443442f5948e0bd41da8982871b1e641c64b4f9ac20ec2596c7d5165a24aa5a4c36f0bf922c638088bc90fb2eac458887c87e3174c1f84b438e5609aa599c23b04890fc65e58a470e460fc43be4b1b8bce11a2567c2cb15112afe5f58ab31701002e343800a8cfb1dfc33e4abd923a23d647a870f0d152ace4c28825158922464808890943f35845258a1510be13d627a83b08f2b2b943ca4075920236c4586842d00e922465728b0d0f3d218e34c895686b3029c1ac46d590c62d5c36a479f970622443cf495b80a600fa198cd6106611e7e41388350f3d1e56480888d161a209c5c18835143d1bce4d58b548a0f124437983a288270a243ca826c8617141c1854075970601d470e84128aab014c58d44139126104c2aa44a392b613d4251456797d613d44ab45558aaa159c1d343c7895a0f1c3c14a8b99061bf21edc4e705020f6a007c01702e2003a3bfc70102821dfa209ce21082520d670f84128d8b355c36245559c4e1552413ce27104d159e71385668437086c41a46d58daa20d22aec55d1069217e10d885e942b1b5442f48638daa218a1d2cbf70749128e2518da092b730046d044698a22256c23443818702294237ec6fd1565280e55f8a5091cf1bf447346a392561a8a022c045149527de5678a50821b1e3c086412d942a04b20f4c1e9181514c649885309343268452446fd907a1bf24f6cc190546280a2c3c7eb157904b64d4812c8aef320c5618a0717d90e5e30686b90aee161c1cb47c593ee0ef2188ca47062221fa381ca5113da1c0c54546a38d461f12598cbb108212cb61658c70861b0c344dbc4c5087226da3f2c93b0fc9239e0e288e694e72944539876695ef294450b893b0ecd075e0eb8a4886a7293443289e906a529ce57b87528e0b29344f48704848b261412249f793ee1f4a3f2ca1714e505e664f8c8b02f21f924fbc9851761257635f87f5130d1006200887c927f1d644ae46798cf2293a3d8c353149915be5278a3905aa1fec3e487b1110a15ba122c825048a2b6a187c535061d21de527892d10ee27da188c8310a4d0c3e0b4893f061e0c445954497899a119c23680e5092e0c6a0dfcac307f504160df8104963b05a40cf4b1b94962f7c18d467990e627f418a44c3898619e2575ca9b15d511ee118820080c728f407a806700c607e223cc47b156a11e23dfc9290f7e2a7258cc05b03292c4635d86b5187d123e276870a86b7123c5004045948e011c022835a876b1c4c1da48ff953a23fc4c28825158a22024a9c59b18850f0e0f1859b115e0f0a3c2cc83107a322c6258c3b18821e123dfcc83130a20940f88ac517621efa1c0c2ed12a508a66b08a4b18322de41148a9d1102264c1c04783895a1e0c35743318662367a573c8a305592b8609e848b05790d4e2488352959f148c4af4abf873a0b52559cab318760fea16eca4b05ba291a55dc5e316a12ace47a8785992e327c44083c70f092a2e52889fd10ca1d4a032ca470506019249fc535127d2a0628188d493f3014c5d343db884a14cc1ed499d9c4e26724edcc0f18822f344ed8bb690c3182443049b18c1a2182298c9f90a610cc619889b094c32f343288bb69477260c40d479f8d1a0e9a3c6cc19188d1a0e0648a3b14c1115e16d8456875b0eb418e44139c4e1a0a1a6c78d0f3e297208ec11d069a19ea197c36708260cba52bc84b086d28be45689fa944b0b6455b4a2398ca2a2c58e4179838a05e24cec8931339287e34683e294073584525885509ea1af24fbc7c9023d27865248d4b13c127c66338bb6933b209c70f83e30d061a32448ca81112121f66db8dc6906b36d443e46758cea20d2417c82f106920ce33a88328017002c4194871905e20ca413ce4f104d1a36727868c8cbf023c32f4293943a2942007c00f052500fe306803e874723041d144fb90e22922249c493148d0de626284fa83ff07fc1bc47ab8f5629223d4c2f30f51194e0b1817b13390fee32983fa85ef0bdc5274929925226ba329c3c50ca515ee2bd8480908326ac4204913899a11b23b8c08702c905e60bc8c108e6f244c3b847358e6e1cd45a849e38aba218a4d8ca491a9626c22bdc8a30af62ada390c03d0e4127866aa8be71b3d276e4358aba88d30b2c23449cd9a9629245258d610d9a0ea24e3cbb712dd26c66aa8be68d43325c35045478d6a151a4d0c2f9134126be6b08a4b188e08a24d0c03b09aa0aec5ea43319aae35ac1984993995a1d646554985804600841c541ad835a06ec42d41f183ce07c442d48258032006c1c54229953a13d4406421f8452087a30ac615148d0fc657f8690840f20941f84205840e08143b949578946367a3bfcc530efd24d652482f306d61eaa482cd9b15391b6660086d890e3241442287208c1f183c50e88709253311c47f480d9aaa203248ecbf718d92036362880c90e321cc4384919915a1aec259898489f7135426b84fb1491225e27684e1112d245e26b84c50c5d124e3ca84928cf3179c33c47e58e021f92321c64313b523fe54e87e90df123d611c888091cf320c3c248cb81f616d2458c6df115736b46d844498d4a0334320803d0891))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc28889df138611b43348ab10326134c004874714ed083e2a4892b16522db43a9863d031220fc0808a81179107d652385310cd20d3c4ef854912562ca44508ad303122dd4174827104d214cc107824e809304b4526890718be317437d86f514a2240c2858adf1212102c4328959126e12442c681a7160201240428b6d03ea072c29d89df000a19a449f89a90f46291c16a8725115a2ffa024ca5110ca04fc5e280cb018e01c40c9818900921444367841b107d01263ad88ad009111963ad89df0cd226a43d1872505aa291a112c291010a2db40e5851113be2044334841b13521e8c3cd8a470bce08942378a4b056e30a42cd4025949200ec0a180250522119403880ce88cb292426a8aff18ba072c01c82c305fe2e6455387db14960c764d58918804b292426a803b027e2bfc62e808500fe072c01c82c3004a1f6c5cc42918e3a07e4147c5110a91093e147824b049e0a4216ac6c10d862c445c7412d94a229344328959126e12442c6813f034e2f1409685490f6e15c404782cb0e3a11942b987bb0f6a0c745d8893f0b7e0e4c16a8a3888cb29445268865025a15245e28959126e12443db808f0e3a15c41658a49007613545d28409182a033c2e3807117790b562448c5f115a251c2358b7509ae263c27e84ed0d8e1b245258c4d0a3d04b628882e10a22163409f8bc5025a24cc26a83c3147e01ac0e5412d8a22163409f82d508ca04fc16a87cb14a229344f289df0a2221944ac893709222f1458082cb0c7e023c41f81f903ca076c619859b115a251c4de82b7016612a40e58bb10e7a28f403385e30bca2dd45238b2718561ebc525885115ae2f8c144825504ae04b4036446588ce2ad423242e1827e29244998a1b1342166a16ac51112b2293449b8491027e29445e28b0118ba064c26b82d5059618fc047883f03f207940ed8c33128e26f42548ab10e7a2ef42f18a3d073a2dd433b80cc85ab2944526851110ca16340d38bc505c21fd43f7858d18ba064c5288a4d0a2221945e2893712b22c0416a8865027e22b41ce846f0bce0cec0428a3d0eae170c06642e189ae31740c9813f126e2564580862f115a11bc2f384890676021451e8bb10eae033431b82e08b1b293441b8a51149a219452743af88ea02a20d3c53514a205dc5e4858d14a2233c52583af178a25645268937149e124409f8be7034e0ab40358bbc8b1b29445268865149d0ebe4678a4b126e293452883af14a22f9c61988ad03ca05dc61c87530a22050c09f833d098a025c52486cf007a0cec3f382cb12ce163261cca5103ca27f453941a7949e17745f38b508347068c0d3847e986729440f289fd0c6130c64328a4c985f124452388e116a210c42d54c1190e62942390cbe70e4130363888be70ea51c8629187528d17255c465840f0e41168e34d85a30e7519563458881119a1952605c00d002a326203cca4f10e6179403c49279496291c4938a4b0ffa291c4c182dc980b2f2c3bf88bd02820e7c4858a47095a1abc56e869107e32f2c1f841f782f607da196c32d018d2abe2048599925a2abc5914315949e179418a85990f011da6248876898032f1421587ea837f312c61d8c0f0e02320c3c28239037d2ff601d889f0fd50b7652589ab05b92fe638889108e9324e43a444df91ee137a2e2ca49161617125fbc40d06fd2fbe48486408eb31a6c3ac874082e7230c49f81730921286e5248bc5174a050c215817513420c5a463ca4d13de0e2c46382a90faa144450d45ab898e17742d580f281ab292c06a80fb18092e5e01e863701992c9e01e8637119522c617f8143009a2c9a0abc6370c550296052812902ae296a3fbca5113fa1fda3bac77514a11be6458888089eb2a7437c8b9709e92fb648589ec8eeb27f43ba4b9b94a21c444fe886b143a29ca045c08b173508b6116847e942b022c50a49fd93fa293a5f3c9fd149d00ce5248d4d06da00cc42a4a638b36298c18b4b318fd6050a54cc0191496116401b8409153213e21afca4b008e23941af84ed00b2017c0cc813f0d7628b40ca48939b322eaa295c8f707ed105e20b8893104e14ac1d34b19939a0f8a53ec03b14f9070601a81c11639290e4a681dc81d72f142cd80ea942b024c0fc48db9796291c6418abd1102174c466c9931199226e26b86571135225650c88948dff0f1445e8bc5190519d633a88330dfe320c1cf472982de290c39440c9806a2c6406448d991b2236c0ee4957810a03ec0654819903231a20dfcc3b037d1f163e981f10f89026612b80988fd324a45cb8a9c885f217c3f48a14851b0a3421746a9825a1aa2448cc9717d6255c4c281f116610f8e3de8890874f0f8c29c83a694b309e452c4bdf806a23941ea80c897a72fbc5a5c86316962faa5e2ca4f15fa29325e1c14b0a412f065098c6097571ef454e8baa977f135c3e541f783ee075a5ceca49081200ec1798b9c9773292c3f389ab0c721e92192c87314f20c923cac7bd0f292dce5548a4905e624d45aa885309da30e4194498190021fec4c0897b05a926767068e010a862e0c4ce452b8d1a150c41a407980f214aa3b4c43116e519be0f2876904d10eb633783ac80eb2b9403a4bb58f7a20345d5cae512022c34576ce0d0a861e7a569c08f0c6e2bb245fc2cb05510fee2f289fd117d06fe44081bf07f6220214bca4b135622ec5698296974f) (q (ReplayFast.packedGroup 6 0x21b4528411f823e29422c1c58314a116362cf8a50897312e452845238a4629422b9c94514a1153e57c8a508a6f270c528451f93be2942285c9e514a1132e4e48a508953270452844658e26294222fc71514a1116e38c8a50888721ac52844419276294221fca0d14a110b65088a5087af251c52843b58e2e29421d1cbeb05f70bec527439d978a078c21542af856e17a203ace0d00e9059e2d6846f015e035c0b382ae80eb36ac56c821b00e90df651e85b4869f36c421686df149d0d2e64186fd076230ec448403980720652192c89916390bee6d586df11c50bde01a8a8e85d313b444b893d0e4a2e2a16ac4090d05023652487f111ee0d142458843011a02a416585cb06f90aae45382a98d76050a153ca47167e293a152c9e9143224ec321424b8e2227f45278873149e291c30c824a853b0ed4308429b8d360a7214bca4f13fa1da4470425194ee1c720acc159148d093e5e285db0bcd092e523857f0c1508d629b8a50844b12240888682841f03f453241fb902a10fa0acc0fd14cd018e5828a50805b29440168873149d00b6031817705ca07840f1882314a227f429a8bc90a9e0a2450b892f15ee2bbc3b3841b0a22065c4a389451286131409f84c1119e121424384bb08ce249c0ac891511520cfc21083f9016617e4017802d0602243a0eecbc508be13fa099c235010a0092031c535149e13145288873143a1fdc456813300c6247c0bb89b51495018e5288a4f10e628743fb89fd098a22b409980630d6a1e3c09f8177136a25cc4bd8a4b134a0a5c5d38a4c83431c444fe8708826729440d0830714960fa43f182fb149204cc3888a4b13fa0bdc527878f143a12e434e8325104106861078a4f03f60684523830714960bec52483d7159a29445428b5d0c1e22b44ab82ad03ba250c07e8346841f1c4452841fb943a2942099c1df02650776156890e83431794527406380c6293a0b6c0cf0cda031a03cca4f00c72944031861d0c362874439839d13f5018e0b68a4700f21c444fe8a1d178a2a1409f84c5055a06840318a1d0bc22932031ca4b084e0144031890e82db26343888791024a27f450e82ad150a2f14262813f034210e40e78b9503f202144874079931a1c444fe816d148e21bc491879100f105b652484090076132c0b683011132275a0e7c4c5027e17cc4a141cb94a224ec3fb405980b20174067418f90ca293a0c3c3bf1125043e61d810f0dfd055e144878f162d048e625818e8243138c2568b188013048c5e28a51001228445068121177a02140ee8a4918ba29343dd81cb0312061c0e78a49149a1eec5088a0d18be317437a86fb0a2226fc4ef8a3d17c619a4066885102ae20e20e7c1cf11b2083a0e7cb2910ca293a0e5c12103ba048c5248a4d0f762f145288009142228345de808518be317437a86fb02b607945f3813f039629444328a4e83972bbc292851117c619a451e885110722e5c315412183f6293c62e8a510012286429c8269031209b462f86f5141a072c52686fb14221cbc28485030a220cec0e781d5126e25640918a49178a2bfc5808c310f6224ac04782a5054e1c7406380cd07fe09d452d824b050e04820fdca510396293428881e517ce093c57741cb867608940e58bc502ee26b404b84410886166c21541cb96020cec112813f14a2002450c82510556094462f8c5d0dea29440048a0d149a1bec508872f143204fc19d81cb024629245e2853905960adc0fd82a9138226ec4ef817516a619a413587d505120a6a155ca4f05aa317c62e86f514a200245068a4d0df628443978af9143204fc0918a490a720034008817516a62efc621826b03ca0a245f385250bba0a6c1508be30cd21cf436086c70faa0aac4c588070fc222c448d8a4685ab17a4154c0090a722cac2cd8c0084a329445268865149d093e5288865149d08965288c5f18ba1bd437d8009044a29345068a110e5e29440048123149229343e0853918ba2f9c1278aef165206245e441fb949a0aa45b6866903f60794292424f90ca293a112ca5113d22932107c8dd17c507d652785e509222bea091c123149d056e29c8a1904d1048e004853914a2286409181e113e5048e5288409178a317c62e8a4d0286048c1e089ff05e601fc525803b030e033c1018071161614ea091ca4d028607d45288865001228645088a0d08122f1429c8c5f18ba2e441f9815b02ea219462e85490b36034c059812282b709b40ad8959126e1bd41d1803b030e062c1078c5f18ba075429c8511138226ec4ef845b00d608045f1853b069629dc558420f96521a8c165808f18261ec4634412383160ae2090c121024609420fac009142e29420e2ca1714a100260048a4e834f11b42358511117d04b65e28c330eb6144441f40e598662f6c3ad40258e3a00940fc404980e228f438e80258a2207943a940098b1a04fc5288bc5149a2194096840b004a04b45288a4d10ca256449b84910b1a04fc5e28c5f18ba1bd437d8b01120e240c56f850b044a04b45268909081600240428071019500260968a4d120e317c62e86fb0dea2944481850b10ca069c4ac81cb0a76001449f8465038a25640e58005127e01240728c5f18ba14ec0968a4d0df61bd45288adf0816219449b84910b1a073c0ea8aff128a251c0fa890714a2240c2858adf10ca2f1410788ad120e240c28589090816) (ReplayFast.packedGroup 6 0x46e7008a4d09b2293c03181c51b9a150c04f8e0d179605040088bc519060e7c419800919821b7c6cc8dab016610246a5853f024e00441ff840d149e027c05980d309b21f742a485110235049e62587011216306435e81090f2a203455e8c3b181d01c604f8011149e291c52680b3018a034c26c8b23081a0ffc03887dd0a921444589811a80e32f2c0a08011178a320c1cf88331982293c523809f155e352c29f80c5164629342058a49125a358c5258063038a37342a18e0d00121b7c6cc8dab000213646258701121630641598b790f7a04fc4678c3b181e247455e88ff076224043ca8b0d1c0210d420b8b130f82266417d89f70a9227745f58a130fea080c2248071118d046e09f8253160630d439541158a960274050c69b0dda1baa04ec8c3118a12441d689a30441018e26c80b3149e004404f8015002e034c52687050d0a042461b89a11c1a330452386df1b3236ac05e80c5000202dc5db809d148e1c143298a3b0a46066c031409d9b9a028412987d9050a09dc0dc81b5192e11fc08a809c814338045e58141178a320c1cf80090dbe312c380890b054630640df86d301422f5c5da411596d6234a084c719051e17aa05bc2ed1426280a04fc01117962f1464180091982293c52686df0e0a36646d580b301a6005c00a84d90a7214d41f583d11b9a1a1404f8c4b0e0202865e58141073e242c60c82a30a8638047068c3b027e303c55e86d3176a0f8c6a58929007613546278d630d4e16cc6338728813f14e4526870509b2004429a86851c020fac6e68bcb02822f14641839f1982293c36f8d991b5602cc04f81e503b6097c1568c9718760e2448582a3117a306444e821d027e352c2f486bd0f722ed204ec5431c022f146418c3b0139027e29c8a4d0e0a136400885350d0a0fac6e6852d0a66293c36f8d990166034c02b409d94962f2c0a0839f148e0e2448588bd183227b41f189af13e21952044c24f156d01f626a82b880af150c7008e0d179605045e28c83073e33045238dab1876227409f816904fa0e246a58c3504e2325c48582a3051209dc45e8c1915b61af45d58bb507c62de432a89cd1ac60c445db4011948e136400880558e0a052a008c4f1149e291c2f28705149a13645fa8aef07ae0044364864516a22cec44484b68023291c527801110ea01542768867149a13c438284d915de142c288852515fa2fd43c885e50166015c00884f100aa136452584eb001229345278afd19062f2c0a0839f0e02242c5238c4b1ac620cc43a8705054a150c7008e0d15de2fd42f286df1b3236ac2c886fb0c7e22245db86790be637343258be10ba624743c182c105660f8c4948c3b0729015e2be891b148e1a0c27685c90592297405382e1132a04fc1f0865f0d1d015652684f10e0a0a940598a4f15fa13640698aef0a22210c523879110ea142c5fa83d70a4a179405e80c5000208b42448055086224c4496891b0ba20d5c47280530bce1724042811500ae1a5412786bf0e7e1bec09f808880af136431982c905aa03343208a5d149200f44ca885d0c561e2444784b716e901563828bf507ae13c45778875148e1e4452785e5023e15f430a85f305be01f432e88c11112046c25b8521167608141db863305921f4422886888023291c3c884f1149a293c05e80c501a6136439784e10e8e153402984290b920d84472822d15fa179c08a84d901a6031405e80b709c2291c3828a4f0022005411586c1013a1a7c04f80a10eca11fc02b851d024e015428b852f032e2fd205bca470f2213c452785e50e0a008404280b7004213845238705149e02f406280d3002204241178021017a034c008876302920f241e5805700aa29ec11189d8845f1b0434f876508fe049c1e483cb079a015c28e80550a2e14bc27240b7816e16f4123873e845b08b4241422b845608bc3b2454d89b2034c0628a4d0e5e1d1c523879109e2293c2f28705017a0004538854d086218d408f86150be60b7c286807d0cba1d8c1db88c1068a039c3e8845102361d14176863315e229423a2c6890ea21a6c3a24747948e293c36488310c891cbe52788b514951a3662585d315150e9e34683a68e43006c54c42e5886223b41f9418383060b9238cc17704d1052e0a58bf4854b0a94528424b8496294214ec29d14a10a5e14b8a508b8b171452841f583ea2942030c06114a11c463888a50831f063c528435f86be294238bcc0d14a11c565fc8a508e271c84528470995d629420adc15b14a11c164fe8a508dfb225452840eb81d6294237dcbc314a10fee1fd8a508deb1f94528431194a20c44527435386a62942378c70514a119e633c8a508d9f21dc5284125824a2942298c53114a11b2643f8a508d8f1f34528410382062942255c4ab14a10bb61768a5081a3034452846c392822942274c4e914a109be1378a508a43148452844ef89de2942360cbb314a11a8e5858a508d2b2b1c528417d82fa2942341ca8314a119de34a8a5082ab055452843e187c22942336cbcf14a10ae615c8a508c87263c528463f9846294231ec6f114a118de5b38a508c3b3084528461b9792294230cc6cf14a10e6e1cd8a508a0b1414528460f95362942305ca9f14a1052e0a58a508be72bec52845dd952229422e3ca2d14a112962528a508b87283c52845bf940a29422dac91114a115162a28a508b3f))) (q (q (ReplayFast.packedGroup 6 0x293438284d90d0a293c1ee8007016602f4062805109e22fd41568b47134204fc2f587e71296151a028c007002214e4526870509b2293c1e880b3017a0314069846309d61a1444e8569134204fc0b481e50a921f9c2a0861903822d9415685e903260c02008c00700c6272c0698077018a018c0088007050601442138705149a293c05980bd09b213c443a8071055a210c5a384eb01460d8c08480e708dd04262388acb0fb215fa038c00700c601dc0288427018a02f40088a4d09b213ac1b18b470d4602cc069870510ea293c27882ad10862fd40018071109e11c418d8109037629243f3813f1296042c345410981da207c16a4071800e018c03b8051084e004452680b3017a031406984d909d612243d483631512292442584d70e9a1f9c3d9813f08d201c203bc0771356292a051ca4f116e30ba03bc0b3002201dc28885eb014601dc2888a4b016621d408480631139042652487e7027e1ad423940a380c6272c003407780c6293c26c807709b21c142788aee80ef15243ee40718e0a272c2788aee80c700444d08a4d00e2292c3518007149e02cc069800109b226ac3f380770146144415c85eb08de135c24685450fae2c4434d80628147292c4d5870515de27dc0f28b2f0d721654086899e8143292c4d58c4f00fa212c59789f680e301c443a80a11a962924038878f0022034c35a84f1000e109c70087051b3229346d58a4f016602f406284d90e0627ec3718511187604fc15c846f0bd6252c27e8843091211c405184ed11ca17a42298085026607e45ca8067024a095c07940a389fa312c3818c8300161a1c4fd86df0b1e0f846e68607176e20f4620890b1076028c004891c8147150c6b18e0d027e320c38283c705662de43ca8bab0f7e0e2c0998c96814301c40698007149a293c05984d901da0a4c03e86e280e336ac6cc8a4f149a1b7c6608bc519061a1c0388bb7107a242c60c82a301420acc6b1800700221a4c64b88bd1c02150c0518489091611c416a8d4b16f223fc08a8a4f016613640844115868e0f4c6e68e0d0f29028e00885431b32293c5268cc1178a320c3438071176e20f44858c19054602841598d63000e1a4c4c880b301a6000426c8a8909aa29246a581091b56293c36f87bd1c022f146418c97107a22f46608687121630645bc88ff12021b4454484d70146373470687948147312c36f81c50fe218bc1eb899d147615b45e6896f069636c2050c0710022001c05980d31356028420480ed1642083c3fe84c30bce0aa454484d70a8902865278a4d0d4633045e28c8318961a1c0388bb7107a242c60c82a3000e00443498c970012109c70086df1b3236ac05980c501a6005c000801509b229246a5874d0fce1af43de8c3b0f0a04fc1868c41101a1c8c48086d10142264c5c088631b6215b44ce40a1894e028426b868b0af217543d989f700062c6a050c2b90b662a242a4848904da11c413c8287067e0d1a04fc45f08ca183c5ba80ed149101c60038693149a02cc05e80d300e2004400b8015061a150c7068c4b178a320c34380091982001c2138e01149e293436f8d991b5602cc06984d9021a1e6459c8549179a144415c870108de210c26a819112160a8c2448d4b1876306423886bd181e157c55e8047101a179c3ca87f9060101c6038869f01460004526801113421a7408d8017002a0c3409f80b301a630dc0038705149e031426c811d0d76004409f89a10166034c61b8007084e293452780bd018a000426c811516fa141404f80a0823b045430d8b7d009e2bbc28281c518de14441c9831908e61b5c45940a3814e11fa038c001149e0044003869300c6268421380b3017a031406984d90bba01c404f80a31426148c2c140a380222f1426c813f149e0a4406980b3000e30d4213869300e20474051848908e217744d08c37018a000405083ff115209b456b81e5098e12e208ecc3708de2a240f784cd032209b413c828714b629041dd411b94260bb418c4115891612242388bc5084e0ffc06188a905220eac56b806714d502865e2813f0522028c244847116fa03a40e285e71406019c5c98294813f02140618b7d009e071450187f3052a0d7c02985e706ae2a2427685c680e304fc5e287050c36297c577858309721444263846f02b2179c04282470521018e1c986bb16721772008ca4d1626293c26c80110e0a13bc57781e50fb900465268b13000e1c1452780c5000213642778685038a2bbc4fb81e504da004420480ed05ca292c35188011115004652784d9149a2c4c277870515de07941368289000227dc34281c5000e031452487f50022102c1728b7d14961a8c445401194921fd44cc8a4d0f821ae4589870515de117c2328685087e10b40eb86f1190207cc46088c50141001e3828a4d149e000426c8a470bca004404f8063087e10b403885f3118223140038b1315de27dc2a4845f0fba09b41c982890b220452003c11b148e293452780b301a6005c000801509b2268409f80070076135462782b90b661a9c4fb8a130e51001e059801101a604fc61a8c3709b2293c04f81091342018c0e280c502360fcc7008a4d148e179403885f3118a3734216843f0a8638345e58141178a320c1cf88330012330436f8d991b56352c29f8c3b0712242c60c86bd0f2a27344068425000e2af408e8a9d070e2de45db8c671ac5) (ReplayFast.packedGroup 6 0x4946d64285951e119c01e82cb0f5e211c422834d024a293a03ac2610bce11a403a832303d501d65db83c50dfe242c60c86bd050a07b403a813f0382227452482610fce29340b482af068222641a28b450b8901d62cd89b300ea102c440828b17d101d644e8d4b1b32203435b8e010eba35841d88beb00e90a165e2889d1a96320c61d83a1073e20cc660853f0d7a04fc0e0830f0a863804655816511020d0435b880d055e01d42cd8beb0eba2d3a13dcbef072109de35a84fc84c3135c05482f70bcd086e42f821b0dbe2412129cc3b0821092e29c84af08e9087e6418ac50b7a1a820cfc21f12161e345d540599006067c0da40298a721f72013c05909f200a401380ce845710c44918a6c843f0a8c03886cd10a9077649182a6837b125c52d416b8ae60f5c0b5419f8336058c0dc416b94f2003a093c16b0379042652587fd1356293c2cb830a81b731d40048722818f19644c4409986560b5c55b409193122bd423a8c26811b0ebc4c4400f81b602340078109027e024400780c7149628841b28a4d1036293a048c5bd012207945e283b508b629344ec8201171a110c47b831b0a22023c1a285c30d7e196c24a8a4e8123031c525802d001e0244084808d149a049c5e284ed0d6a163c26b80db1442225c4568aa5149e09ec04c831b16b22b9c1754127811a003c2de80c7149628842218bc503b6045460b8126813302644ec412789fe2e3428880851711042617080c7149629241798409007619ac1b38369027e13540ca8bd50d6a24d45e280db011a003c0168509089a04240ed800e8213276418d822b038e20aa06dc0db0fe22f140638a4b001e023449a81db09fd036e3f88805100608d451088ef05fe023400780c7149614445dd8a45115a2aa405b88528123031c016800f011a02445258a4900760bcc49a81dd149a0794084409188822ae2046c6b5178a28840638a4b012222b406d8a4f05ae003c093808d1499049e5258a4905e613541944091818e292c0108023173a293c00780c714962f145108c4d01b615cc1eb844109ba139c2768c11091200b43f8858f09ae02a409f8a890a2214243ed82cb01c629345b8881d0c1628ec4528431148e00942d48a76811b1fc4525860b103610c4523808d061217ea046c43b149622bc2fb807f03be10ac38e83eb07d2142409381ff06c1003e2788a210e0a29342218aef0a2218c44568b9b018e092c046800f081200ec26a862d06020242007ca4d144213c4382844317362bbc28882e111ee04fc1298631115a067c23382cb001e1aec4b2874e801f092c0468a4d173613c4382844315de14445108697027e18c4456819f08da122423884670596293c12982e10c1624841eb857314761cdc47b80c71496109c2858525005a003c4b08995093e1e1c3b98acb02921ddc16382c512aa0d1c372873f07fe087c45485aa833f02345278a4d14421c14278863107ae15cc221869715de14441708a3b027e092c0638a4b084e22b40cf84690f76122423882610006011c0ac83ab098e095c39e893f01a509862f38453010a095c0fc806701e5067e26b808d149e2934510870509e218c41eb857308861a5c577851105c228ec129860b0496031c52584270a1622b4292802d0d6a003e47b8bfb0f6604fc525858f05ce13b424f87870ee60e7424e82c506fa1cfc3a084c70d3e0564007893906e502365268a2109e21c14221869717362bbc28882e111ee04fc1298a4f0c6222b41a2848b0dde11a4054808d05162fec24887d5011e2854130819e84a7293c510870509e218c41eb844315de23ac0da8a230bc622242f94237948e2f344c88394818f293c52687fd1442247c60888f30f86207c2f08a491342050c01d87eb00fe031a117c177028508b636f8a4e84572dcc52840e5831e2f14072422395e624b41fd421d8d6a1bca107c827074d01a647b887a809301a402440db89c20ba206ac0db01a9081641e88da83e7173459641eb8e0a0e020ebcbc503d5072e5e28a62837f155c52841bb978a18920dcc7050a0106d63828708834310bc50f419791ce1a320c9c51514a106460d08a50829721d40e541498a5a2fda093c513051904763828bf4822b2f145f84109838a2eb2073c1e30f4d034e5e28810818b2d2c19840bd97a60cc205bcbc50bb501de5e2823680c72f3406e8bca80232f146418686800f293452780110a721c0c641800109b230ec4d083a1073e14d4003890b071201dc1e24007949a293c00885390e06320c61d83a1073e20cc00384d913420fac6e68d991b5602cc06980170002005452587e70d9a1c14342813f1ac2380436f80a10a86352c706883b10aa0f8c4e68c19198213c45fa8547055a252a028c4f10559001e00880630a5a14cc29a8539149a1c1426c8685149e1c0c0048cc11906014462586871c020fac6e683d1000e1b7c6cc8dab0166034c00b8001002a30ec4d083a1184a242c1518c190146352c35e80bd176a02dc20c8abc817b1a1c1d08c25121630647008bb7183a31045448abd09aa352c5da40a389aa313c01d85b30602116203bcbcd016e2eda038c90b05461c9a031ca4d149e004429c80070e0a136434283d107ba02cc05e80c501a62fd454a86e30a721c0c38284f1055a210c35a89a1027e17ac15c846f1296122427e8471068e181c5ba826306be114a028c0110a72)) (q (ReplayFast.packedGroup 6 0x6c4138412188b21c7c5c3410f871204ac1e241058552292206bc02300361ce439d81e50b4902be64183b1017a2fac5c0898503e225445d8870e80f304fc26b80a903a6179a03ac55d16ae278a032cc4b097a290c5c04031826e00c2028cd990745012e01a8ac917f5003e0248875178a293444e8a49027e063c0258079001e1fc40b5876b0ede261c6198bbb177e0e740358074809729340c7804910ea293c025839d0a221b8a025ca4f178a2934024806504c614cc296813f031e21d40e0889d1492014418f875d005e1f2c52584530cda08d405780210fee012c28886e280972f1409f8201107e023c18f8a4d113a29243ae8a4b0cda08d409f87cb099a05a40178199024e22b437d8167148e04a4520804b03861562057cbc5027e1c1419282ad00d50146527804900ca098c5e2813f10ea04dc18b8051149e293409f818f009221d40e08021055e144437140518e0a02bc028806a815f2f1409f81c1158a012403282630e0a293c7068a4d0dbe36ac6cc85330a5a14d46e6887502d222746a585431c02320c61d83a1073e20cc1a0832502762a8c0b282410476133464b8a5b09e2001c5f983ff055a20ec41f85e9018202c45db83f70dfe107c0904075915e0982032cdcd00ca012443a8bc5149a04fc0c787170a220e743fb83d7115a1c140e08169026e2274524807500921f64526818f00aa05a459e88750e2e14441ce87f709e204dc44e8a4f0e2a17940a281f50be6220c442888904ce14842c2866280eb09cc035883f0bce0984047846908de12dc0878b75005e02fc5fd8317110602c418a4065978a22746a58c8318760e841cf8833179a0e24485883b00921f6464b88bd148e133c09b8875149a063c38b8511073a221c5248e01149e36ac36f8057113a012443a8a4d031e1fdc45687170a22292403a826114961f9c2a3405780ca281c5258d6109c612b43668b7917563662024c89d026e05a452680490a72253c60580d703ca063c0e28705033a2bba024cbc5113a352c6418c3b07420e7c4198cc10a7e293409f81c102d2063c02b8a47179a272c25f838912161c1460c86bd061e14b40578021010a041402486490842070c46a84cd07e902be299852d149a04fc0c781e50e0a1d4c2888c33115a291c0e0889d1a96292470085e700ea11a45258d610d9a1f9c5bc80af0b3625dc1f6822d1b3237346d58baa833b05a45238b3d03b6079452785e50b6a05140fa85f311a223c444188850c550516218892d14961d7449c859b000e0fba06bc5390fb902be09f81c10bce11bc24b889d1492098452682af015e0d0444c83250b5a0514314816517f629040f68bee80932f140428049004a019c53a405780ae292c3ae827d0e0a325c1878a4d027e070444e8d4b149230ec06b80e5033a15cc1eb8a3b149d06766e68d63178a320c1d0839f1066330429f8e0100422b6450380850c922fcc60c82b316f206742cd84631b322f2c1c488bd110236ac5da419d978a2b6400f8dcd14961f7429685331b56061a06bca4d0e0a015c525875d01ae13ac09f818f038205a42f38075033a1f741388dcd07da0f942c082db08fe06cc1ab419d978a09f452580751b3233046418c97187615a45e58389117a358c44e8d4b07420e7c4858c1916f223fc0388e0d061e29342a18e01045a36ac1f140d7831e22b4457807f025901d63ae84eb0e0a29340c7813703c6106c2cd8939000e0b6404a87710681015e5e2827d0e0a325c1878a4d027e063c44e8d4b190630ec1d0839f1066330429f81691492150c7008d9900ea15a41388bcb05120e2448588bd18321af402b8ad91586281c072806b110215cc1eb8511101a1c4c706863713c6164c6e68ae5176a1e7c6d68b0d0a4e21f45db87ff10c5015e5e2889d1a96320c61d83a1073e20cc660853f00ea15a45e583891216306435e816904e21f743828a490fce36641878a4d027e063c0d285110ea62e144e888ad0ae618dc6e68285007a0a345e28a4d027e063c38287dd061e05a41388cc1190630ec1d0839f0ad22f2c1c4890b183222746a588330a7e1af40d28511170a22b40e085e700ae117406b81a30339015e5e28a4d045a063c38287dd061e05a41388cc1190630ec1d0839f0ad22f2c1c4890b183222746a588330a7e1af40d28511170a22b4299852d00ad0a361a08899068a279c2e24285827e07042f387dd0a6614b40b482710ad20c3c526818f021e08b402b41a5913a29243668705149a063c0b48d4b1c020e7414288ad115e1d9c18f875d034a148c6b083ed0cda2de41168dcd1b5a2eaa142c39d027e07042f3889d14921f9c526813704c211bc087803d005e0c5c1578341068a1712087c169027e0c940cc80d7034501d65e2827d0e0a227452487e71b321b3464b830f149a04fc0c78d4b190630ec1d0839f1066330429f81c10a860794619841b0ea615cc1eb85110c6e373403a8bc5149a2274524813f031e09f438281e50ea6142c288852508361f9c6cc830f010a28f40fc8bef048e0a145e2813f149a063c13e870503ca1d4c288808503f2091c11e81c10042192451e8a0715b222745248c330ae60f5c31b8dcd0a1614940b48cc11c02320c26b84cd09a6043c1ff88d51685043e6a58c3b07420e7c419853f192e2fcc60c86bd14921f9c06780cb007a07ac27d8789021e211c440834d176a) (ReplayFast.packedGroup 6 0x245c1bc86430ae61aec35c866f16721c4c05dc705149e1a8c16985e3110622142c440ab897a08da002c0c5178a081c526818f106e04fc4d5852d0a66042c3f380bb015603142968533021602ec10387e7149a063c41b813f13561c1428885030ea628e438b845f115a15cc59a83930c860de440c80bf178a320c64b80090592312c61d83a1184a22f43438561018a14b4299810b01762edc6208783149a081c0c785110e2e330451c85730e0a1d4c23282ed106e36643f389ab08be190c40c8d4b101a26544cd839306f22cd42ca800b05821b4c45685431c023834002848915120b2c15b8261149e1a8c0d18dcd11ee2dc43548c5116d109866cc89a70fd6227c2d381a2817f02fc23882c90b2a1f9c2998bc51356293401e80350aea0c6c042895712c6190419f8c2b04c102fe465835118aa0652055c0d3107e01ac05584d709aa133448b837904ee22b435d8c1b017e0ffc080842106a2307401e803508de1e2418d80e314ad02fe10387e71356190c22f870511aa092439e85e3149d02ae1ce813f0f9622bc2368c1d067e02fc055819484c32f1454482cb027e063c20783d9034e17045b483b30c8e10cc3cc86230c41042e0c7813f1492268417084d5007610245988511060201fc51c80610be102ee1038a4d031e20dc5e28d9919060b246258687001230ec1d08c250ac204fc70089ab0e0a325c3f38909017614443a98a390e2e2f04232845f115a15cc6608bcd05da0c641c986430546306460786d30b2a1eb41bc87231166373431382e30b820b2c40b846b1a96122440688b900ea2e04572869904c22bb205dca4d1212081c3f3818f178a04fc4d580d3107e01ac53f808f018202ec08586bb1232129404680d1032a121424385e70156296c02f842111fa10da085cbc5107e030406987e713561c140a189a709ae09dc321827108be0a243ac810b0bae2ab2130c291161903165e28c830592312c343800918760e846128561040e29340c788371c02098c12f8c331982050c2b983d7054630645248d4b0d7a0bb45278dab0dbe03141528dcd176a3662062cbc5040e29340c7883704be050c5248a4f0a6614b436f8c830592312c343800918760e84612856104c6330460c86cd1a9630cc2b983d705da0a8c1308dab0d7a1c140f2877b0a22380417a82d3110a220c0628d990c6e37345da42f5978a050c52487e7027e26ac1c98643011a0de44f38c1d134e0cfc05586f6818b2edc5268705031e07943bd8d990a6614b410382c904c63304619857307ae2f1441b825f0286292417687e71a96320c6258687001230ec1d08c250ac23064288841b1c02264464b8bcd097a1a6406282910da22bb458681fb1b9a0ef41ec8993129a30740548a5485db325c5e28c830012312c61d83a1184a22f447a878505d7303c173cbb702362f32164ca4d031e0b2429c8837058a0122169c18f0e0a2aec52742c9858a272a0f3c9e103cd0a96527891f0ffa063c4d8856f10c22cd2141c41d052504865e28120840f08bc103426f896a0c5a103ca4d0a6a081c0c08283124a09bc38282a5001d081e16481bb1499073e47b820680df2f141c18ac1130a0e2c12283fd08e201ba0ddc535031e2f14382802d02ee13a40dd8a4f0a6a05dc59c84e91492063c382833d007a233c52587e7135625b449782e6837729cc3a986310a2222b426082d3098a04fc23b8097073a073c0428649004a06ec0e580ab0976001c1c784da85d32f146418c4b0d0e00241d08c250ac2325c45e8c190f06330462086b3176d0b9e3a185c485cb2f14042870504ce2a4c39d42d3806a0cf2164c1851359060e009801703c2060a0c7c18f14990b1e29c82e4858b049400742b997022334208406599062edc5238991179a1df4032429d949e1b3c14e88b4852b21d41eb863082531f9c5258dab149e36640948baa851b063452385910519025e0bb8096846f218c1dc41b1979a08dc1d881b0852714241bf42918ace1b143f48400851f276c528428d85ea2942142cb1f14a109ce28c8a5084cf07940ed873884c31af435b8166848f29346cc880d033901460288a4c83cf100458641b19906218c0d88bea80cb091c0f38064848f2edc5e68c4b097a15dc5de421d91fe157210dc7ed11fd07de5db839483db2ccc1c541d386ea011c21184f882f326640bc41c38bce1c1a0cec19d149d065e641877d032e0ec455f80bc838329241f78431084e137c0fb41b7976e20f207cc42701f106ce5d78a4683632acc24d416b949a05ac51084430fed068e5268a4f1b561b7c1f141798076135c44d8be5064d04ce042883f055a293a092ca4d10ea1104589877480af2f143c78a4d149e2bcc08e816b024a291c0d18a4909e21bf443a813f0e0a04cc2b986e30a22105407d8085004a019c41f82570ac6014c56b8c83179a05041cf88711a96281c64b8bf3107637347008dab15862b6419d873f0bc62cd41cc840517722edc0bc8056824b293c526887515e62f1404284f1027e02dc3c88705024a091c01241af8d6a17943c887e7043a2e7c4d584a70d3a21043e487c70c2224340d741a59a962b6c1d441a380761024180419d8dbe0b4a0b4c80d13c5059e5278dab0435059636c86d4828b04fc54b883e8277293411a86fc825335e44048128826f292c3f387a4825714e413641299af2201c4634127836e)))) (q (q (ReplayFast.packedGroup 6 0x63c382802b1492003400c82ff009e1fc43fa809f16d6005c577840d0a222c4c0108875023a22b4033828904f20a1c12b825b1152034c026813f01d611b409a84cd0d3e25f452d4067800a292c006802b149200643f8801705fe26e43f58c3c804300145258019005629243f8800d002e043200cc18f149a081c0028a4b00562924213800d178a1c14079813f177e052400c802100ae021407d86490b0e000400b81c501ca00941eb896112ca019c11e8167090a05a40f78473016202cc5278a3b15ae0a1c1fc4169978a05240c780850056292410380f3027e1c140028a4b001a2efc02b8587002e0714012823d15b2352c64b8c83001230ec1d081031896309445e839f0ac2281c256867510760acc4cc8d99198222040b48d6307622de447f8001004200647008a4d04da01ac09982870a12148c122812317d6087c06241678292063c5e280850056292410380f3027e1c140028a4b001a2efc02b8587002e07140128067149a03944b2896107ae000407d8bef0676040c45784d71332109c0468a890a2207bc16582bf04da293c2b88b27051228ec46187af0ec203d2062c4010fa603120a4c20700562924079813f177e135c006818f02920034079802b149204fc5df88af1332135c0b380f3000a292c16c813f09ae2934213803500860d7c0ca80b100be0d620b3c31b0bce0adc54441498b361fac2c3866502b605fc08e87170bce2584288808c82070b144e540f3840e03cc35a85451352268c526818f10ea1c5c2858511023a22b42788525000a292c006816b002e1e3c02b802b14921c14614813f0fd60c5c2cd81cb026a034c047869f0e821d543348a5d107224fc0018b1b051503ce07980051496109c0068a4d031e2f1438286bb0cca09ac0f281e104f20a1c614813f021a2bbc49c88af05b2001c2888b1306be2ba404a831b067e02142368649099a0fe2079c0051496109c103800d00562924526818f178a1c142a284ed020622b42a7813f021a0c0c16c8007002e0d7c1b08ae90ce2025418d840d07fe0b2c2388085168209ec0128649070a19fc31f8067047a296c14380f28207081c0028a4b005600345248103002e04366148952802f005c00387488217292458987c1190100365268a4f0dbe36ac5e2807f03c60c840158d4b149200146b18a4b040e063c64180090e0a325c38e800d0b7e21d40e2854f085a04ac0ad8c4b198200446e68279050e1aec0058d991c1a14fc2a1883f0a221424577806f08ca027c42a87bd18760e8461288bd0ac230645bc88ff033a1e545868e0108961f044cc8313082e268c02883b11102035665689930dba1d7c3348c80801b293c382800d198213c4156839c801b01fc0f180d5001a00ac5248a4d031e1c1409684cf0ae60f5c17640d580fe078c0158a49149a063c382812d099e15cc1eb870105ce20f2006ca4f0e0a003427882ad073900360158d4b000a358c1d88207149a063c41b8e01001a005452786df1b562f146418b0f002209e4143856100e230645bc81a101aa0e0c56083fd0739035636c819d0da22bb42b68db117d63662015c0051496063c38280ed02d60714015800d002a0c840f1807f161e06d415480d5005614441ce40d58ea628e42328573166a0a1c525842708120bcc05080d502421a9406784f918de27e2015c02b149d028628484d1029100ae5268005149603b451981c502d600ac01d813f09aa0a0c45780a10e0a079415683c2814309b462182f105762a2419788a8800b001429c81c50142292405a81af000a14e41038875038a0284524810b178a00ec20483010716330464182c918961a1c0048c3b074230942b08c190546353435e80ed1ac22de40b38a4f12d625a464b88bd1b9a38344d58a4d03c601fc08680e91b3222ec5f48229110206741d881aa835f1fac0a141ab961a01440b7c44b082d02d600382f9172102865268a4f0dbe36ac0028207021625ac43a8cc1178a320c1648c4b0d0e002461d83a1184a158460c81c51b9a153c29c8e0d031e02d43368e010a8604fc5df8d9900c2005400b800708761d245f68795139a0aec0504061949e25ac21f842d10ea14e44d5818f0e0a17e42cd810d1802144457789f70b2a23ec31c86e10a0e0182085c207000a293405dc54f0a7226ac0c78a4f02161aec4bf86650cde2ce42a48143149202ec33683928217063c2a2882d10021fec4fb851105c102fe0d581a90ae61ab203ec409000e199c17c87df0a7901863988b50800b081c526818f059226ac4c8813f000a042c3f380bf0f9608dc0cd80ab00c2352c1908163166222bc38982bb00f90186164820702161f9c4d58643000a293409f80bf0f9608dc1c9861d183e066c4c88a4f0156352c409806110162942030c061165e15d423880ed18de05ba0cdc17b03361872055ca4f0dbe1a8c6d58bc51906312c0058687001230ec1d08c250ac220ec6cc818f106e380438282e90d7a02ac660816b09e2015c0d7878f1b9a0ab45e68bb504c2181c0fb40ab9b56293c36f8d99178a320c625800b0d0e002461d83a1184a158441d82e90d7a1ef40c788371c020bb41238bb50da2373457682a50c6e02aa130c7e71356307c30e83930c8622b42ca80790dc908de0d581a9031a00042b986c70b3628a413440c583f61b4457640bf840e042c3f38005149a063c4d584d709aa) (q (ReplayFast.packedGroup 6 0xbcc524800d07aa0bfc5e28c830d0e063c29c8705192e00f400c82650d7630043f58cc10a220c8403f8c190ea628e4074890b17e611942b98b3517d21c0441e8a610cb5006601e8019000a292c00182f314920bfc5e28c830d0e003429c8a4d0056330460c890b0e0220f45e68bb7142607ac2328020805700145258c2900060c0c0ab8a4d001a14e40c78837009a166c1798a4907aa14cc2968427027e1c14278825d0e2e14441ce80d3127204d434f81910e82131c015403d80320e2c1038a4d031e003429c8837000a292c0018d9907da37341798d4b0a8638347008d6316f22a740d1402b81f208fc124803f037900860c78705023615cc09689170182269a00cc207149a063c0068539106e2f140028a4b1852000c181859b1b320fb46e682f31a9614cc29685431c1a320c3438e011ac6325c503805712c62fcc660806f18322de454e81a280272c343cf4003949a003429c818f106e001452589b9009a04fc3828013005600f40018019010a01fc18d80670fd60c5c1388157026a13c438b869f0a221d040698497047e092446a4019802600ac01e80051496081c526818f001a14e441b852d0a6600842138bc519061a1c7008d63107e14442818717077e33040278005149600f41038a4d031e003429c8bc50a6614b441f8503077e14440108013084e358c5e0801908e20364520837109f100665e2883f0a220064066404f979a1c042b080711832013c00c80cf08120f646a58dcd045a2de46d5818680cf001c04a404f949611c407f8a4105ae1c342794003800a292c526818f001a14e429685330042109c5e280fd008e0eac02780051496109c07e8a4d031e003429c852d0a66008401a8a531372013409f808f00ce001c338806b01fa001452580470abe000c526818f0e0a000416c867106be0b2c3fa87d50a4605cc527406b85962f74069406780fe1fac568404f907e28d42888bc0807b00ac0028a4b084e29340068539031e20dc4dc804d027e1c140f2825f0b361dec00380950a222b44299852d178a04fc18d808503f2192411e88d511a6244a015c00d0a6614b40028a4b084e293429c818f137201345e2813f0e0a05740b0810103a60ffc02781e50b3630cc3bd89a105b2001c33880950cce14440158b7b0ef20b2c18d803d11ee18ac3c9808506f602a40fc8107086d013e1ff80051496074c009800d0a6614b42138a4d0a7226e4026803f004101360c78705115a22bc03f812c807f081c526818f001a14e441b8bc502020e0c09f80051ac6292c01580190a2201ac18d85e71692038c23740198076352c01e818f106e2f146cc85431c1a320c6258687001638040048705192e1d4c51c871708ca117c2b98cc106320e4c29f885518760bb4091810f0762247439183a517d61abc5bc880d02ca1004368879f161a07ec6e687d3132e0eac4ad84bc80270034299852d000a292c2138a4d031e14e45e2813f0e0a09e412a802100260004003843b056219c404a82cb003205740e983ff06361de4099806b12ae293c291851110522dbc464837b0bf900660098207149a063c0068539000a292c21d8007012a11c433882cb05620b64000852d0a6609540108279084e00fc205804d010a2774061831b0a222f7c06984ed09ba066c052801913890136526818f001a14e429688a9002610ec0028a4b05b214cc12a802104f22f14382883f025a140c1eb870d003211fa01fc471000a292c526818f001a14e429685330042109c5e2813f0e0a2dec3bc88f706be0c6c042813301ca255c14286490a462dbc479870d06f61742009ca4d031e003429c883704f214cc296800514961c14026807f073a04b428188ad007e29340068255178a293c36f8321040e063c29c88370e0a01fc0968b3507ae22b46d5839d0a06144409f802500260014525852d0a66008412e8cc104f2109c64186871c02358c0a8801902a604040e983ff146e09340158bc100762f346a587010ac201c460c8b79030e3734603839700f6180201fc04f0642081c526818f001a14e441b8705178a01fc09685730726095452786df166a22b46d5839d0a0614440028a4b0a5a14cc010825d1982109c64186871c02358c08081d307fe28dc0158bc100762f346a587010ac201c460c8b79030e3734603803f00f6014c18d836f09f1013e45483fd0e1a1204266847f0a2e2a2416b851b05a20b3c01d84090d0101360028a4b149a063c00685390a5a14cc12a8021178a09641448427137204fc38288af062e0ce409a869f003204040e983ff005600f401d804d010a04cc03580e505ca255c012845f0a2215cc263807316ea2f041c985fd01ea1c6c1bb89610f1101360028a4b03a6003412a8259149a0c6c097836f16921c2c07180a680570404526818f000a292c0678a530602023c18d85e703e623f45a44021949200ec20481210cd500661038a4d031e003429c88370a5a22a434f825504f214cc0028a4b084e1c1400c85110a060ff43a9870d099a117c5448b750596037c2388021010a277418d803514a500862388705031e003429c875308be28e42b98393149a133434f8259051204fc5f785c101062c9c53e84cd0f260fd44b081d50dd100661448bc5027e1c1403580d3015211b426680a514b609243a0873b08be131c5ba864309da212452785e502b100360028a4b149a) (ReplayFast.packedGroup 6 0x1d4440803d15aa1ac435c86bb0916380409c801b031e199460d815b0a5a00940d480190e261c8c2888b81040202bc12280c4804b063c59a86431472144405440058006005c00a8a4b185204e40c78705000a2bbc0f284f108ca117c01880250e0a063c57781e509e200c45e2800315ba325c641868717e6330460c882f16c60054159802b0036007c24c8e01149636647068c290272358c01188ad009a22bc5c281c5025601fc1ce8a4f1b56373407682790c92142436f81a50f2900960258b750e0a063c0028aef09e22f140018add192e320c0068c4b0d0e2fcc6608c19105e2d8c00a82b30056366409c8d63001200bc26b85b318760b2c1d08c25117a22044948075178a2b7464b8c8318961a1c5f98705031e2bbc2788cc1183200241d08c25117a2204494845f0036007c24c8e011c1a008c5278dab033a1b7c368888d041e20d45c18b0d0ada37346d881c5103a02f451c8025043e048c59a402f978a000c56e8c97190600343438bf30e0a063c0028aef09e2330460c882f16c6005415981e50056005c00d801f093238045258d99185204e42138d63068a1514276802f00fe080c0458a4f1b56021c36f87bd05b627d42cf885b009e352c01d84d50329013e52786df1b56325c5e28c830d0e2fcc2788cc1183211947068b79153a0674368888d041e20d45c18b0d0ada37346d881c514762fac5e686f90761012e5e28a491342102401d80a105e60c5c0ec866a80630a1c299826c805f063c18b8939000e19c415882cb1902082c2954005800600ac00b848b002a292c6148511073a0c5c45789a101520014232845f095214dc5ec40058a2200545258c29000600340158017073a0c5c4d0848b115e02a409c84690dde0b6400389390a16147c21383450062325c5e28c8300062b74417800d0d0e2fcc0158511002a292c614839d115e1bbc6a5883b002e0c5c4d0848b01522d6409c84691272001c33882d90002142c28f8e011b32358c29c8005005e1e3c3cc878b0f3633045e6855318321c0442a8b79117a2a74440807507622fac20086d115da2c346e687f1168213dc294848e805f0f5c2698003001a00ac24580a9027200545258427068a00bc5ba89710ef20ffc025869f08fe013c02986e50b3a08ec120870c809f000c0118bc50e0a013c34f80030046006c0c78bc504862e5439680b90b3a118432f86e504aa19341d5404f8e7a131c2ef80ef01ea095431d404b80062f1438280d70e821c6c1c684c71292090a018c74909922d042a2802f09da26a43c5852906c100be382854509da268c4d4835708fe0d84029869f0e820a8437585cf059a2dda015c003003e006c0c7870509d22bbc2888b13121d00560068015045e0cf401781ba802b000c018803d0fce2f1409c89ab068a063c382848b002a071447b804f178a000c56e8c9719060034625868717e6002461d83a1184a22f42568015038a00c401e87e7051e036c0b58cc10e462e04362882f05821b4c47b86cd1c021aec35c82a91a961a640b286d900560134025801502d633045e2800315ba325c0048c83001a312c61d81c5006200f43f3828f0e462e041548d990d9a0e8461288bd01b6352c34c8beb0d0e2fcc25682911c0220bc16086d30d8a05943688aed03f6100c36c802b009a1ac435c88f7002e122c1a28991031e023c03f81f3062e24e400080070ce206e41c98637059625945e68a55077a09cc5db404b978a04e400f818f0e0a009409680930ae625940cc87130a22012a027c379011a11d404881a70a220b2c2538aef103a2da40f286e6805730a420184a308021b445768d9903f500565e2800315ba325c641800d18961a1c5f9800918760e8461288bd095a00c401581431a96013c35a8cc111021adc41782c10d7a005c00a85391b9a00f43668e01149e36ac36f8bab1b31013e01581431a96000c0068017002a14e401e89ab132202fc0cd80aa8057000c018800d002e005429c8dcd1c1a00f400d801f0932380464b8bc519062b744178c4b0d0e2fcc0048c3b0742309445e84ad058226ac13286bb198202fc440819b1b321b4c00c872317021b1427a81a2802f07840b88130802b37340068003006200f436687e71c02325c5e28c8315ba20bc625868717e6002461d83a1184a22f425682c1135600ac6a586bd002a135c2a286bb0d6a19bc59c8cc11816220435b803f021a35841d881650db22b946cc804e802b000c018802b1a9600f43f389ab068a063c0308015000e10ec00b85af0b66144416580b1039e293c571829680c3003400181390f9600f43f389ab1322166c52786650cda1514030819b0155013e0f3899c807f063c003843b00d900ae5e28139016a00aa01ecbc5027229244d08ba5005724cc01d84d5062e166c015819480632f1400181391356063c3828b1314661a14220814b15de14e40f2846508be13a430d89f30cca17b4327854502ea292426b8657016a065418b802b80fe022a006c18f001a20dc00740218062001c158400d8a72040a001c18f149a003429c8837001e000a00cc2eb1881001629c870513a618bc3fa852280072f14641800b040e00340028a4b00060bcc181852d0a6630a41f38d4b0b36006401082650fd6330403d853f16990086010853f1982015c01540219ac62f145a6885512c601ba00cc005149630a400183030b36))) (q (q (ReplayFast.packedGroup 6 0x5041cf80250e02158460c82a30012325c45e8c4b040a1b4c0028a4d0e0a063c00b8aef1626150c7068a470f32380452781a30b6a1fa434882530d8900be382818f002e1d9c1eb802d0812000c5238799149a293c15385e5008210c417983f7000e00cc18f8b3503d600ba019cba50e0a063c00b8aef0a220e7418b402f8cbe282a016c705031e005c0018a470f3207143b3857307ae260c0ee8a4e805738044ce853915d900a600b8a4d0006291c0c78705038a05f43b386130c2e2cd2012ca4d0e0a063c00b8aef1626003a010cb791755005e5268003148e063c0f284f108ca117c52780170d9e1b243518b3b004216fc41b8048804329340018a470f322e8c4d58393044218e4111401789e22f140f280250fba14cc00b8a490142292c1798003148e063c09384eb004201fc38e871f06ba13e416d8431023d00960128e011496005c524836d05e610246b180331a9a00145268a4f0dbe36ac2788cc1178a320c0018bcb02820e7c52387010552158460c8b79002a00a44918dcd17563662014c003148e1e645258017126a29241798a4f0bca29340c787050f9e1e0416d88c900520d1434d82e50386214a014c18f0006291c52785e50e0a1e0400b8a490812292c1798bc5000a009415480151ac635342788cc119062f2c0a0839f0e02158460c8b790a621e64700836d0066293436f8dab08ca14340fa88f111a2089c2c58d990b622eac04e8dcd166e15cc4c140158006291c52785310f321794526818f0e0a14e421f82c7062a23144608014804b292c00b8a4905e610240018a47149e179427881e5149a063c38284410d0a2cdc29c802902b610b409582c7062a0a2446288c10d76005600a8003148e1c1434d86ed0b46268c2d040179496005c179802b031a00042b984090006291c52785e508be11940f28005149a050c598803b17fa300403f89090a2200940b685c3058e189c2a8402b802e10240018a4708ca0794526802b0a72056c0e280b502362ff2015c005149e000c5238a4d08ca28ec6e6818f106e3804525801706da358c36f8dab09e233045e28c83179605041cf8c3b00920bb41c48d99033d005e0028a4d149e1b7c6d584f1198211945e28c8300062f2c0a0839f148e002464b8d4b002e110426585731c0228ec6e6802b002e110427880488057312c380811b117a15840388bb7183208145da8d98803f358c5258bc51906000c5e58141073e325c45e85610435005e6a5845f08ca00145258a4d149e1b7c0018a470bca36ac2788cc1178a320c5e58141073e002464b80170002001c1818523003e13c40f28a4d031e16fc41b8048803f312c3808799051a046c45e856100e238346e68bb7040a306435b801f0a7207046cc8e010fd2150c3ca4017800a005c0e28024802f001427881e5005600140c787050a722e142888016805700942548b251ac6352c2788cc1178a320c0018bcb02820e7c0f287dd0e02158460c8b79000a38340388c97117a19945238a4f0a62312c13682891b9a063c5268705166e117c2328b75149617946d5807f0e3a366447f821d033a2c342258417133a0bec4cc83130f82268c015818f01a900ae44083b110c601445c08d771af226140d681f110b22a1c2d183f106a62eda00fc005149a293c36f8dab031e20dc700801e804b063c51c8511002f07945e2842b002d007e6cc8bb4802f063c51c851108be11945ba8a4d0e0a18bc26b87eb027e05fc07287cb0bce2d82009ca87161a174c0cb8400801b293436c816517d62b942008012800b00140c289ac800b00b40028535001a12cc22285f8801b0014527800d0a6a293400b84e1060e000c52385e50a6a1e64382818111be17e446b8b15000e0b6418289d50232115423f4017802e0c1c5278003148e14d43cc800717a2007c0f28718803f000c5238a4f0bca063c382892f00da21344ba81b2802f166c38c4015813a203c0fa400d800a060c0018a47149e179429a8799031e1c14525892d16a20b7c006869b0a1a260400a818111be17e446b8b15000e01b200ac18f149626040018a47125a14d43cc85ff0b2e2e8c30f8137088e292405a840904dd00360018a470a6a1e6438282670e31001629a800500060a74523400594960c1c4db4003949a005452584271ac62f140018add192e320c0068c4b0d0e2fcc41783451322063c0048705005638346cc8005162628cc342814b15de373429c876d03ca027c13680ed18322d8c4f98a491a960acc4cc87c10216082c4848069176e24e45278dab107a12d436f87bd117a03740318881187601940d887c5069e091c0fd816e800b00545258c290006001435d86b50d6200f400b843b009a166c29c8268802f005c382897916ea25fc22f8630802f005c143853304d5005e5e2800315ba325c641800d18961a1c5f980050d6a330460c882f16c600541598a4b005636646b182a91a962de40048c3b0742309445e88ff00ea220401e86b1002e122c00d801f093238047068c2902720d140c78705004a07940f1859b15de24e400080070ce214442348393003202a43918b81017a1004368888d041e20d45c18b0d03f637343e988f70b9607c42dd85b7115615b2012cbc500062b7464b8c83001a312c3438bf3000a1ad46608c19105e2d8c00a82b3149600ac6cc8d630552352c5bc800918760e8461288bd11fe) (ReplayFast.packedGroup 6 0x1fc36d87a6802b000c002827f148e248c527400d800600140b58a31148e248c5274005800a0034524840908820aa4355802c801b005437a40058006007c0b581db000a0fa41f689eb0cca291c30286130c2e2cd401e86ab14910016001801f02d6005400281db001a0f941ef89eb148e18143098617166a18bc08484d7007a0ca400b400d8006005400f816b016e29342218005178a076c00e83d307d627ac33282691812291c14086050c26185c00d8b350c5e0e6c48b8109027e2d4c27680c9001a10ec4578c0100fe144438e8b8d16120824017401d8006005400f816b000a076c00e80230052000c0b5801f003a008c00a80b7149a110c00281db09da26ac52583db004a184c30b8b350c5e01dc09f89170f9600dc0068033115e00e41384025800626ac276816b148e00945184029827e00fc001816b178a001400a813f00ee293422181db115a0f5c2b98983148e1a4c51881df162200c41ec852d094a1fac01b8c1d151200a4046403f8c5e0e6c5df86b10d762c441388a471306000401c814c807b000c002801502d6076c3328b35073613b431784d713d6291c0848c09050209a4526844300ee04fc5a98037006500e603f81d6806f032401a83ff081a30b2019c003016e2f140ed800d087622bc600807f0f4e14445c68211161200be16b8478801b000c2f38b55001a02a2011c003002a2934221800502d62d7c304860d148e2cd451886bb073613b44d58024803b2924204802c8037005452482a9014210244748a4d0886001401785110046292400d801d0f56017416a40238066000c00a8a49055202dc00285e7012213b44d58a4b0bb2008c00b403380062f140ed82cb058627745c6402f8006292405b8bc503b6156c112802f00062f140ed855b14922a84161879716b500be04884ed13561c842ec402d8006292405b803d027e135401d80388053144416582b7103a2e32012c003149605d405b8a47008a077c2f388af144a1faa00fc003149a110c00288f311f205ac30587c3003e0a242588a4913422ff200fc00302d600540028a4d0c162924154844311e623e43e1801f14920aa40018a4905e624d405b8015000a179c00b8329018e13b404c401f803e28c4513889d000602dc52585e7178a076c15589ab115a2f1c2528091080e0b2c18d84ff171a0d142888b6d0922293a00fca4d000a182c524889d05520b7200bc00314920bcc05b803d10a500560b58aab000500160028c11149d00163f887fd1496001427380031492076c0a18ba5027e05d40254013827e012a002c7fd000a1fc45244005900a00145278803140500160028058801b14445844005949622b40028409000602dc5258c4d0fe20bfc0ed8bc50cd600dc27f824f16aa144454681bf053223ac2bd4005800602dc6268bc503b60dac1b4836708b213fc127808916aa04f428482bd05b60ccc19a88a30a2615ac05684a101e1000e6cc8005149a1c140c7801715de2c4c7008bc51906000c5e58141073e325c33a8a470012009462587010f3222f42b08e0d0a8600545248d4b107600b43b3857307ae046c5db80130052165c4d586cd1b9a0a6c61d8c0510d21af40068005004a005452480131356000c52385970e0a063c00b802d0ece22b4577851100ae09dc03c89ce801b330410282b90d6e1a6400640138e0a063c00b802d0ece0f5c00a8a490006291c52685730026373451d8a4e80272f1464b8c8300062f2c0128701117a05041cf8561002a352c33a883b1ac600cc009803f1982358c382818f002e00b43b383d7002a29240018a47004a29342b9811b176e352c5e28c83179605041cf87010ac2325c45e8aef0a161494017804112e226a44d1801f0cf620343be86ae8083358c0178025000a1ad40c78003148e015402b8a4b0e0a005c016876707ae00545248a4d0ae6046c5db8d4b0f32312c5e28c83192e31144aa85b9180a27bc1d4403f800a1c140c78017005a29345778b130a86383470081a28067215435e8ab3095900be01280050d6a015c382818f002e00b43b383d7002a29240018a47149a15cc08d8bb7115a352c3cc8c4b15de2c4c2888bc51906325c26b896116b225541c58c050751007e382818f002e00b43b38003148e009400286b507ae00545248a4d0ae6046c5db8bc51796312c577850b0a4a00242a289a9134619ec61d83948027358c0028705031e005c016876707ae00545248003148e0094526857302362edc6a58aef1626150c7068bc519062f2c0a0839f0e02158464b88bd189638040048c19040a007c0388b79076201d40068ae5130a07c4009802a805b00145268705031e005c577813f0a2214e443a8033005a2efc05d8bc5000a2934382818f002e2bbc589853910ea00546a58c9700062f2c0a0867519060e7c01287010ac220ec6608c190d7a07146e685431c1a380400f802e806700546a58c9700062f2c0a08675178a320c1cf80250e02158441d800510ea330460c86bd038a373429c8a49149a1c140c7801715de2c4c2a18e0d148e1e64700803f0fce007c017ca4f1b561b7c3ca402d8bf2166c6004015804a1c140c7801715de144420482a9005a00bc29c8875016a005417e83c1180217e2017c025005a37345268705031e005c5778b130006291c2888767115a15cc1eb86ef005e01543288cc1176e2f1464180031796)) (q (ReplayFast.packedGroup 6 0x9433283db016e2f1400080810856142403f801b03da14442fa82f31a9607a418480131b32312c641800b0d0e00245278a4d0dbe2bcc6d585431c1a12ac1a489991ac630ec70083a1184a242c41d8b4d0f2a2a745bc8c19198221d43714005800e000c16b81db178a0004040842b00fe006c2888a4f149a2bcc002826d10ea1b8a003c5bd006a001c00181db178a0004040842b0a22293c5268af310ea1b8a003c26d03ae0f3c067805b0226005a002c0030412083423c4001800a000c0068bc51b3200946258c830d0e02dc03b81db001236ac4678a4f149a1b7c00385431c1a0004209866516d60074014801f000a000c4678023000200745b581db1b56293c52686df000e104c1ed80b7178a04fc0108d4b0812135401d859900620fcc0ba80150006135421d82d90576318c1b58337011100560a68bfd00fe180c2fa8015065a065424985c909ba07442aa4021800a000c0118bcb119e21d40008b6b03b600943328dab149e293436f800708262f146cc83db03d202dc03b8009027e2bcc11c8027004205d412d802d000600340ba802518962f14641800b0d0e1dfc485883b07b602dc03b81db0012001c09f82390312062c0e68c3b181e247425686bd005e000c03b81cd049e2f140ed813f02be02b423d801514a61444047807f13ba18f44578ace805f1c342b581c903aa0c6c5d48c4d1ac610ec5bc8c01030e113c700402d802e057c118847b002a0a7c288808f00fe02e4088811712560c5c45783f31402232416c82b7189a0cdc177401f998215945bf826d0a1e2f2c13a870d002e1dfc0e481d103aa242c18d8ba9187630646268d6300e2303c21d8abd180224a42278e010f29007620684d30525005e00183db016e01dc0ed8bc5027e1c342b588d3099a1e741ad400180062f146cc83db016e01dc0048dab119e293c52686df000e04fc11c80250a7214b401480011982008c13280311a96009c0104001978a320c0128c4b0d0e00740018bc507b607a405b8c2904fe2c44009801f003600043f389ab049600b2000c00307b614b45e2801f003607fc11881e91852004c4678b11084e14e40ed8dab149e293436f8007027e13e406c804701c200045c685ef06420b5c00b83d109da032c3928a13166900765e5877f1216306429c8d99001236ac4678a4f149a1b7c00385431c1a00740068bc51906312c3438bcb0efe242c60c82a31b3200245278a4d0dbe36ac2cb87e71356055461d8e01181e2af43698bb51a9610240a182ab18ce01f45fe401d9ac601c400e8c3b181d00765278a4d15e62af4623801d106e3802013c985071600bc0e38ada8043320c625868717961dfc48586b5004200346258c8300161a1c5e5877f121620ec5278a4d0dbe2bcc6d58a6918763804607891d095a1af45d58b7900aa22d46b140218b1a0034641800b1076293c52686df1b5609dc6b18855006605ec0b186c3004e38040104033801a320c005883b10aa293c52686df15e636ac09d82351c022eac5bc8705052a009a018c13f174100a600183db03d202dc03b81db027e29245ce804b081208cc24581470f42300c504401f800607a41ed8c2900262c44213852d00ee04fc527807f115e0c5c16c8001003e000c07e803514a6023c296853900ee293457989ab06f20654068803700be073446480c30bf9007e47281d309ba073446a8a7714b1000600181e918520c5c16c8001115e0f6c00988cf162214e45e28c83001602dc0ed8dab149e293436f8007049e02242768725033611040148e0118320b0401883d10166028c0488d4b0fce007a018c005000607a4614831705b222bc04484dd016e01dc09f8b7b012a0ffc18d8a01038e235200fc00d149e293436f8af31ac60acc5bc8128800f000c0068005004a312c5238bcd06ca007c51884270d261dfc33e8cc1162205d412c81710a7214b40048bc500ee0f6c0098c831b3200c4019807f115e0c5c16c808909da13743928a41088203c43a58e0106aa35dc6b1819f157a271c00380c316f500ce0018365049e0f6c03b81db178a05d4523842700362e3416b803300060b5c26e84f3189a1f9c18e403394de084410a809b115e11f2018c00301020f9c03f809b01cd00be001882515c20e2a012ca4f005e0094007402f931a000a012c00304fa015c0128999149210241798178804b000c220827d10ea00bc4ae8024805f000c13e844110ea29345898661076a116c579819309d6053c02b8aa308f2115c5ce4025800609f402b8aa31739008e0118a4c8027000c0ed80128047000c527802300ae13c4012827f000621d438282ad022a00b600182170432084c07c834280531a1c485811b036d009e0018c4b0472320c256811b176e20f448e8c3b1881009652784f115e621d44568bbb00062f1421e814500fe24e44dc88ae804719cc001401f89e2000c5278bc503b6015c1b2812510ea291c382813f18520ab44a8842b055e053200ec00d0fd2068a00dc00303b61c7200bc00306c213cc1b781ff07fa07f200ac251000500366e68005838a000c002816b03b6005413683d907d60fb400687df149d0036001816b03b6005413683ed07d614cc1ec800d000a000c5258017086229342218bc503b604fc0f481750fd622bc0258671012a0b2c00d881d0a2225441158a4e8037000c0ed8bc5004e2e3200bc00303b6) (ReplayFast.packedGroup 4 0x5000e293400086fd0005001e3888000800b19dc5264003949e29345e280050002000c00386b510ea003c4d58379017e04fc05b81db15e61c142788a2f0f1e0ab40a28879022a11b404782170912093c1708261008612dc07b4007949a000c0008005016e2bcc4c68535098a19cc0bb8a47167a1ad44968597175210e411783f5012e292429d85110d9500060018aab000600140ed8a4d149e2bcc4d58015000214e4095843f085a1a4c33282891456291c5d18b9f056a027439a4001800a29345278001017e19b408240018006002c000800d000e001452680131982005c5278af3106e150c05b8e010d4600444858c1900122af45f68015189638344d586df1b5636641f189cd10ae2eac5bc8d4d033630ec00c4017802a312c0048c2518760e8200ac27d0005004e00080030016001c0068a4d149e1b7c5798dab1b3200440048cc1187609f455583a1189630945f6890b0f7a3064494819d161a112c0158b13002614e441b4013800a000c4d581db0d2609b43328a4705122c1c399895e80172f14641400780023582002ca4b0003000c5e28001010201fc00d800507ce085c073400580062f14000808100fe006c11881db085614242fa813f000a000c00681db119e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000080900000000000000400a0085000001820200024000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000080900000000000000400a0085000001820200024000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000080900000000000000400a0085000001820200024000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 45, 53, 59, 60, 84, 86, 91, 101, 103, 114, 172, 175, 183, 230, 235] 0x840000000000080900000000000000400a0085000001820200024000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
