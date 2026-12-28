import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c64859)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11e80c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 2 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2c45782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744a88d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x120810)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2944a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x121892)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5388)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235464859)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d459835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10616d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbbd702de)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xcad8e240)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x128820)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc588af) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1422744681d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44680d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x101147) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10a163) (leaf 0xbfd782ee)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe7dc8250)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1722d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15629c51883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x107145) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb9d6c236)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd8daa248)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x20230440841)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc658523e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5602c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xdc5b124a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac668cb)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10115f) (leaf 0x11a804)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc4581300)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea35469855)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbcd722e2)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12589a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a844))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x124818)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63897)) (.fork (leaf 0x15e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x109147) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xc7d8830e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdd5b324a)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b859)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x122814)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2844e89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0x129822)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646b899)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xd159b244)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e88c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63d479873)) (.fork (leaf 0x1111a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x120890)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5563234)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcd593242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe6dc6250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb355f2bc)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2744681d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbc5712e0)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x10a16f) (leaf 0x12581a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e23c4580f) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1288a0)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b806)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69897)) (.fork (leaf 0x13e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104147) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6704e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc05792f0)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xdcdb2362)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0x104177) (leaf 0xe7dc838e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c678af)) (.fork (leaf 0x16629c51883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba35469855)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba56d236)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1d239434865)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd95ab248)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xca58d240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xe45c1380)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc59837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbf57723a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de3ac678cb)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb4561234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x123896)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xc4d82302)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x121812)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5250)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124898)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc8589310)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x122894)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1298a2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a040f4439f93da0e662db869a86db206c1b643978aa62b1c2aa43918cfe19f40f443798dde136429840818bc2253a00cc01901010dce0a6814b0d490dc60a5860486db20640f4436b8dfe074a1b4c531158e14ba12bc76304ad0d9e45d88a905cd05160a281f286cb28d43028ad70c050d561aa8a3e86c722cc51e417f82fe07ca1b0c19f03e50d6e51d87d115e61f3a1abc74b139a239216bc2d714790d561ee83c8869f28dc33d89ed0d350d3651d8287152e0a0a143c28714750d2e1828a3a867f28d437785e1067d0d0639f87ae867f28d422989650c090cee431817910d10ce651b89ef0d350cde0f381d6863716cc31a43178436164c2ee858a862b1d7c431431190d62bc4434430f8fc21f6c0f9430d87e60f02185c3f513f628da17bc87105ed0bf615482ab03bd0b5e16b884105ef21d40f942f58c7e2b4c31c42f193c6274c1e442eb8e92245447342e18ffe200c0f442d98faa28ea16bca3d107a05fc42042d59db63baa139c2731a350b4e1398d1885a309cc68b42cf84e63452166cc2b18690b2e6158c32859330ac61842c7985630ba162cc2b185909161228c268587091461242c1848a308a15fc24518410af61228c1e8497092c60442bb8496301a15cc24b18090ade1258c02856b092c60042b380162fe2158c263174d0abe1318ba4854f098c5d142a584c62e82151c2491709094e1298b748543094c5b9425584aa2d9a132c25516c908ee5ab826504762d2214fc2651689095e5188256847328b411c40f9945a03e203eca3100f901be516806e853b15bc2b88a4a84fb1d1c48a88e884f71d1c48a877884f334b43b18d2e84e7343c0008d1084d728d43058ab10c11097e5be8b7f049f12a451e424b97fa086c5ff4245983616e460e4233981629fc6064231986e30e4097c12f0bb228d2116cbeb17d229dc5e040c7818e2f52005c00b17ca2f54117800b04c2098c5f2822d172e2e9c5dc800b04c609245f2822d17ce2f345e78bc1176a2e941358b94845f2eac53a8bac845b2f545c68a6b171d002e139823104c62ea41308b9b04be2e2c1298b7b049e08bc1198245049608b40058ee91dce2c2a005c00b163108b61168b268497092c5984245848a2cfa119c233169d08be1178b5e849f093c5b6423184c60984124825304aa2ef45df8bad174e2e5c5cc8b8f170e2dd45b38279047608c45a38b4916862cdc0668b3484f32d5c2a38b5284e7098c130824917a22f4c5e0826717722e9c5cc826b970a2df45328b7e84cf2f045d58a6f175909961328b3303ee2cd2132c231166d098e5ce821f173d0986124825f171109261308263049208ec1188b5916b62d4c5a38b4916862cdc0658b3484c709545b4426184a62dda12fc25f04aa093c5b5425f84a62de212acb6100062d8a129cb6f04222dc2127c22f04922d72117c233045e2d32119c24504662cf2122c24b048a2cba125c24b049e3b9c7728b08849f002c58b424b845a2c92124c22f04762d2a117c233045e2cea119c24504662cb2122c24504923b947718b068493002c58a4245845a2c8a11dc22f04622ce2117c233045e2caa119c23304763b8c7708b048477002c5894233845a2c82118c22f165208c41198edf1dba2c02119c00b161d08c61168b1c845f08bc1188ee11dbe2c0a118c00b162108be58f822d94622c6a005ca2d161900260048aaf001508a60048aad0015089e0048aab001508960048aa90015088e0048aa10015001e0048a95001500160028a5b000d087e0028a57000d000e0028a55000d00060008a530005086e0008a51000508460008a4f000507de0008a4d000507ce5198a2f148d07b65188a2d148907a65178a331485077e5168a311481076e510800a83ab280400541c7932a002a0e2c993001506864c8800a833f1ddc00341958eea001a0c7c773000d06063b8800682ff1dbc003417d8eda001a0bdc76b000d05e63b4800682eb1d9c00341718eca001a0b4c7370005059639a800282c31ccc001415f8e62000a0aec72f0005056e393800a82a71614001414d8b06000a0a5c57f0005051e2688006828b133c0034143899a001a0a0c4cb000d04c626480068253131c003411d898a001a08dc4c3000d04662608006822f12fc0034115891a000a089c48b000504462448002821f1214003410d8906001a082c481000d03ee23f800681e711f400340e588f6001a071c479000d038623b800681b711d400340d988e6001a06bc43f0005035621e8002819f10e400140cd886e000a065c43500050326003843100090316003842d000902de0038429000902d60018427000102a600184250001025600184230001024e001842100010246001841f0001023e001841d0001023620c80088117104c004408988060022043c3af00110216131800481070984002407b84be001203cc229000101d6113800080db0894000406984460002033c21f0011018e08d800480c30464002405b822e001202cc1150009015e089800480ab0394000405381c60002028c08b000900c60438004805f0214002402d80b60012015c059000900a60298004804f0144002402580620002011c02f000100860168000803f00ac000401d8052000200dc0270001005e0028025000d00560028023000d004e0028021000d0046002801d000d003e002801b000d0036000800f0005) (ReplayFast.packedGroup 6 0x28e22c1c229144916063d98a3884ff09fc51d457f937628fa2bec9bf147d15ee0048a288af326dc51f4543938228fa22cc9bd147d0f0e1e18a3e8573084424942a78012106a12aca350bae2594304422f92de0f84472403f807e28e422c8a34813b0ae404e8bf317d215a45f5409d8a860a9c5ea822f054e2f542a1809d04aa2f1c5d782a50932097c150826509920a7c5a08a5f168508be5e08bc5045e095204ecbab013a2eb22bbc20503b900766ea801d1bad05460a88a3488bf28fc4f6867b08bd02ae05680ab03bd15d637584a70a6915ce17d88a305cd0f2e22983ca80df093c037457198d6192c63643238646077a2b7c0090835153617a864703e5152e4bd8549929e2bd44a344c989922d52153c2a717b912a62548eae8a8f12a47564543854e2f7a12fc25f1701126624c8b908a7f28f43a588b5107914f63d88a388a5f061c540818a871f0e841c78a488a4328f417d8a390e96211228dce8912fa3a2a28accb90d6232ea288cdd510ee375a287c65702ee07cc00281ec8a0f33d41048cf28a03331c6648cb9197632bc5488ca689fb360c3f18d8489f71a6c51b44f985c629b4176448f861e123c0f944f7815e0772278c10b0e1e28da276c87310de292a274c801100a0c361868a3e867328dc25d8338824b0e74092837a89cb1e3422587ae89a317742f181e88413082438e8a36899f07ac0e94307860a0c1c266c4bb0aa5132e1e08a3e888316dc31a42cd825a074a159c97b06350abe07b8114854728d407b81f502a10a1651c80e5021a1eb2133c2851475098e2f885f303d109860fb8440849717b42f381e881ef03dc2cf8a34849328e43bf895d0f6d0916405880703d108ce4ae845c818f360c14d8d84801708cc26582cd048a094c60c824b055e0a8c005824904c2098c5fc8be917f62eac13380c7175a2fac27d8b7e818f2e145cc80c7175a2fac29e8b8e818f2e9c5ca8ba517762f340638be085470a8c5da82b3045a2f22157c2b3045a0abc5e68be300162fea265c231188508ce62b8c55099631141198c468997094c60a82c305960aee1188c4084a70aec26582a717c6094c1578bce89972fdc1538bdd17aa2fd45f58a7917d10a9e1298bcb1792099c12ac23b1761094e11d82a3176d08ee15384cb099a094c12a84c90475133612f8b82899712645c944c996a611c45a844c79a02001c68144c59a76001469e44c39a9228e42618d4904e2352a261ca3b0f06352a260ce0b119e383225fca391d0225c473f44a99d560f8475444a19d9608a476642b19da6002476a42af85462eec158849904c22e5a151c2af0942097c15144a189322e520d2c1a5146d12665c684bd171d12466be8d911b26360c6c28d77153635b21a7ca370b6e1c3c1a7448f8e8a1eda246c8b11156292a245c19503e512264af894c890f150429a44858b7212f434c81a48907135426b81e889031dfc23fc95d129911f63f18a3888f70c6c0f444798c7211de08781f288eb23a457588ea88e720ec51e445f947e26dc57e89be835b06b451b445d92922b644a843c7878e28fa221c7130aa510fe51f89eb136d10f63038a3488771dfc51c43e193a20f8451f44398aae046421bc56303e510d6057830505cd10ce4e689c0886328d4078816302ad028e3c9879703d1027e04f80a303bd0e1619a833303bd0dfe1bf838514910a2651d88cf051110be3f887fb03e510b651e884115d6210a08cc5570232154a215c1d303ba2a4c3714429907a28f2213c1b1035501660d281a900b210960d981ec883b15e42bd8a4a87db244c488891503e615cc2ba8a4a86d3397448c8e5e86cf222444581f2830b194c5254115830a298c0c44039893614c201bc6610cbe292a01ac78503d1008626d889e803f18f455b863a803b221c44081f2803700dc51a8a39006a00ac01c8003003e008400d801d03ee04544b2836907da0d3451c8367146a0da4212896503e610742138a3906ce1cec3c387ae884f07a424d8a3c884b128c51e43ed94720d9c1f684a314790a0e1418a3a884731c46424421997206dc65d4373957215721b1c86d1586219a08ac037006a00e4001801f003a07dc08a415f86e628da08ac8cf147228d44b2836306d205fc1b58365022a10840bf8a3902be0c4408b81f30e761e1c3d744218b2a07a220fc8451479045625b8115062110762d9897b07c51066089814d03d10d6e18f835482d31d844c3835a82bf28e40af81690f5d0e7e4368ac510d50dc651b8719096a19fc1cf415382a60dc220bc5950b1510463f68410882b045c0948558844b3a4c1128e9488271d7c48144118ace23521b5c6ef06d5103e0f987451089101e4628310880b26ec57289c08807175c4a644019b4e36f21fbce190446386a1fac98312a50f7e75a83de87db0e9451c81f30e8a28f21f3c6a5146d0f9651d839d05050f8e0b881811211089e1138ebe87bf089c75e43db9226244452543d78f121eba1d4c31907510f46389872103a10f161e28558830328e40c081950f590f2e37784d90a6505c651c817102ea1eb21e2cab70ab505fe0a0817f03e50e7e1cf8a36875f135424943ad94760e74142436986c60de41b5836882ff28e40bf818f0f590eae336858a875328fc1f98354873327d41cc417f828205fa1d3c6450c92292a1d2ca390f5e2bcc3d642279d72089c75d43a38d06)) (q (ReplayFast.packedGroup 6 0x1a76720869b9caa39a234cc30509f11a5e26484c1044e141c15d83df05611a56071810d0aa91a3e35681f28d1b0ba454c82e48d13326465746858d0a2bb4344468b94721f843424689947611944c182d88d0f14f457385808d0b28ec23289830b3505a62378168828b12ec434833b028a1562330ca39061e07cc3a382488cbf0bdc0f9875510d919760e88a8903ad196e228853d021e10f232cc55d1586155a329ca3912ba1d2c07dc58501f6168a207ca3d05ae0bdc252840e8ca3113c2b185368c9f0bdc0f987450b5518a64ae86288c9b15842588558824b0e0c092464b947a1d2c4f084288c8728e4229896f0b0918de25b82b8871b0e341bd46339166114c25386f90a6118c62eb85ef099e28d2316ca370b6e12ec4fa84fa8c57043407d85328c530c8c30540a5947a278429f40a1814202940ef41a7834e2a0c0d440df83d2179413040dd81be03745244627939a0f841e34625895e15842af4623889209822f2c5e90bca07a208cc1190aae043419146218406077230fc40d0b3605d423c45db8bbe176c0f4461b8896098230cc0eb0212166230bc11b0286156230ac5db082d131651e874b0989184625185610a69183627988a50946158437785348c1723b43a381f28c131ba42f086e2891f123c51c43e787ce2b542e0450f814e143a255c0e703bd0c8e48a81f2864312ac108421386420c8a018c03103d9080610082131491048e01d80a5024600ca083c1070b31059e198832f03bd058e0b1816703d9143e10181eb0242077213bc4eb057109d613a827703bd131e3ad85ae898b28f4451842889871fc451c44bf9aba35ca15fcd5d1af10a8615082be895332fc66944a1997e336224ccc951955104664a8cb0858b0b1464242318462318a205cc4b18c510261188c5c87ff312c62e43fd87f6131c66a43fb8756131466043ab8756130c65643ab875612fc64b43ab858a128464342c5857a0b1463942bd84620af462f4231856a08c46264223915e088c208431382e6143a10ec5e5043616cc2cb83aa81ff087407f425d8626097216ac3ff07f9090e1ff82428587102c1fd425b8816096a11fc409047d01c62048070847708ec161426584762f64132849917e10ad611d82b505aa2f6a112c2250951132626484a88c0f396c73746059cb239ba301ce5b1cd9180672c8e6c8bff38cc72345fd9c6639122fdcdf7059d17e66e98de68bef37446f345f59b4e36fa2f9cda91b79179e6c08d948bc736046cb45d984f235a2139ccdf04e5175667082728ba332dc66545cf996e33322e6cc8d1941002e0058c7e8597002c63e42c397b20ad211dc2c304762eca161cbaf178d0ac676082b085773b04763409d813a319a14fc09d18c9002e04e800b18d1094e14f8c4e813b173415d82cb058602741298c168b9b0a7c6294547853e3142158cec50561089e75b822689533a9425445079d42151a112ce7d0449132673d822485a339e416844c19cee0b42167ce09059d0b2670382c887ef38141fb84c11c250fde1fb8e2084f334ac13c42c79a520b1a160cd2705810afe69182be84e733c413942b799de0ada152cced05490a8667482a0898f32f4262cca90987324c25fcc83094331bc162cc5b057b08c462442b597de0992118c49904620b1415e8c0f17da0ad2118c231187512665eb82d5975e2f0a12fcb4304bd0b4e5a0825e85630b4c15884a11da10ac61588ed885a70b5416984a11d9d0b4e1588ed6844b089474884bf1d0d08961128e9a85a30b4474784bf1d090b461128e98859f0b3c2608e16859f0fdc71242c98592130470a42c987ee388a13cc2c9059e09e469c42cf898a351a164c4c31aa90b1e16382c904f234da164c4c51a890b1e2618d5285830b0416382791a690b1e2628d428583130c6a842bf857e0b0413c8d32858313146a042bf8986353a139c273057e141c67f42bf898e343215bc2d3056e141c67e42b7898e342a152c2d1054a141c67d42a5898e3422150c2cf0542141c67c42a1898e341a14fc29f0592027460982c0853f08c461f426584ca0b1c15f82b7182109961188c3c84bf0a9424c825f0542099414f84c8830b21cc437818505ed0d2e3c4878f0efe0d2c171405980b228da073c21b026a041c073459f83ca03d40c44493947a273429042118422125c249449f8422127c249405d8422017c02e4433919e2234174431d84360c7407680e6884f28d44af859f0c15105e10d8416883b10cc51f4103946e040c21343ed9222244c20e83ec8097011c024804b1476260c31a403989be00e20b4c16914750ebe10883ae842f082410b427b800a09ea20dcbeb0ad22fa2004c39b00120c0c20d45cb8a662afc29c45c983a62a2c0eb43c9879228fa0a9c1531469171e1e48a3e87830f0451f45c58d4628da2e1c69f146d17063508a368b7f1a7451b45bd800e1caa2ddc60d146916be00087388b5b00143bc440d8f9e28ea114c2290819134e10f84d28b57210c51e45a9907e28f203ec4bd00f908ae000822a8b4f210451e45a5844623522d1c7b7147116863da8a388b371f4c51d45998436039a2c8c21100b900ce0fb803282b3056451a415582aa28d20abc1571469162e10d858a834f069c51b41a9835228da110c007044106ae0d58a3685030a0451d458f8c1228d22c6c60b146916263d68a388b0f181451a45858f5e) (ReplayFast.packedGroup 6 0x17fe08680e30ab516463458a3a859f164451f42c1859e17fa152c2a50581097e12f8c788d97027463d45ff8fae17fa163c7d71c8509e616386cb04f235aa3dac2c71acd1d4e1638d648dff02c442a41f983f21bfc51a473589b21f4a399c1e7014e04e43104097812e1d4a367c7b5147d18c63c386ce8c3317ac31842778cde127413b45ed823e1862272c4e51471169e3c685ec862f02d418b418f8b4e28f20bec17d147a063c39a87328d0f1a1c51c487b87c2268c1e342398e9a08e211bc74d145a08da11ac74d145a08d2205c2d308151e163c28a3690ef1d2c4ae858488b327bc22c4861889e168242fc9cd147d21763a58a388f6728fc40089eb0f650b266fa82c890af200c25b831090ab02cc0ef484f900228fa426c5970b1517b623385ec909324543ac8906908b1c9c0f948438c8e18ea420c7590d7207ca41fc2090cb916461e18591107520f60f3818690770c9419381de85df0c1417748398162164218bc0950122199c18b481f88aa16122fec74b0c85151e2a385fc852b0a5440f8a48858b0af4162842302d631623eccddf07ef1f646f983f6834f069c51b4831802a003c51b820500b120b629a8ab10a6d20a632381f282df05bc11048278cf219dc0f4482193b6160a40fcd830532361214acd851b060a543c5ca3b09fa28e223ecd831536361214cc47d053228ea01ac78b00691e0e093812b03bd09c61388a3b0f0628e240eca3508a61bfc2c34051830601440c4481b946e329428a8caf19851e8651a84530f411a763eb869c892312443cc44258362109240bc0a70f55205651f83f30791204651b873b02890e661cc8a3684cb0e041324501999214046528cae901b0c8c485441d93d6107204fc1df013e00ca405c7d71c81030e06180bf0305201e25181f28ff719ec4f789c28e9b1d3451c47f78e2213ea3f9c04f07c91fc64868ad3120d1fae37780eb14691fa633889d313851f9e4738acd11d91f963af88668b5f1d7c2d747718eb2219a34bc9eb138515e62d180fb031e07ca21bc8b314790e364f6857882ef0df41c6417398d631b40b9817703d904062b0843680c3060c030818681d303a408085988bbf13bc2ef84690c3517ee45788b91495176651e87350b51146e28d86968a8f1dc42fd43f78ee20fda169c2d30a8d0a8636582a085831b2c16042c78d960b1a14fc6cb0bb1097e169829e84a70b4c129423184be0b4c118409d85a602721d5c2d304be0eaa204c25f05a610221fec2d304be0ff21fdc25f05a60fec66942c585a6097c16242bd85a6097c15e42b585a6097c15a422d85a6097c11645cd80161732264c51b0991089628d822485a3146c16844c18a3613022ffce270bfd17f671385fc85931dc416442cf8ee237e416747d99c4e38ba3ebce271c611f5626f84e303d11f4e37587b88fa304cc09b81de8bdb135c2f686228f9f04f409f81de8f97108466347c992aa256c52547bd818a118421c475783e60c8c3ab89088f731c4c2f586e28b4f16a457385a68f6f203440781e88f6b27b43d9c9cd0afd16ee51a85bb159a10f2206ca3b08de261c20647b19972070465d47af947e19ec4f785788f5b12cc43347ab83ce17223d4c127099d15a65f5856917d11e9e5d584dd17591e8e09c820303b11e8637c85868ebb39743ae8e5e8f3b081404c81d68f37097c16982bd0ae2108a222c8c1113d01ae035842884c3116c22282608f3335bc6c987979aee1e566ab8d608f23363c6ab84be8f1f0f7408a47858b7e2b7427d477b8ef61e040f441a18342071c48547798cee1dde05381e70b911dd63bf894c8edf25744a842cb8ec60a22005c2d305961dd462c87730ede002a3bac29f00151dce0b58c4485a7302c07b8c0c84bf28e412f845705a51b2e3658a388ee337f43948dfa8edf094c04e464f8c9e28f23b6c09902561d4a3b5c4670c351da6187842f06991d9e2b88c468ecb03d40a8404182ea063c435401b8082006c019475d925a07ca393c72712151d560c7817510c91a8e51a86470bae1a8a18bc1e90b6a0c5a3a9c0490e9f00ec019473d81c204142aa40cd819a032c2a9473b8ab2036c2a9460b947207cc3058747032a168a39cca3f13de15fa39bc5650ace292a39acabf083d1cce0c7817d0b51118e0f9846308711cc62b084af0ab10ebe25a83ae8e5f082c0e8472d9476260c237840c8e5714f40be85848e5322ec51c472782f6240a2b6c3cf079915ae2b6856b14951ace51c830f0d651ac635885a28e4b27ac382472389761a9a390c29103d91c7e1f0805d00be06440c3426586fa292211dce511cc908b611d822d04c91c766b08d7682d731ac0b58c6c8e1b06142d28a4a8e0b0bdc1b183110eb212c40f9470390ea12c4434423d947a1d3c516823c8d431a842c746b7888216dc35b4701917e292a37dcc9119311bd607a81828ddb32e435e8cba86cf37541b38dd68db7107c0a084288d9f1cfc2d7426984de09a40ef459b9476166c57682d88d9734743a68d1e8d8b1d2c47746c183de078c52446b98b6e25ec22086b781c218f2359c1f3091e1d14358cab50b41092651c874b04911abe2c581e88d5b37346f1463f821e038c31f4251818a02dc07184788457094411546a98d520bdc43446ab840a0742354cac50966197a352c58701e61632342c68514751a8e12a86a1959610f234fc97b0881))) (q (q (ReplayFast.packedGroup 6 0x1a6e64d8ca5103632bc4a442a599ae0a921fec3fd0541146e300880b0d36146a27bc1e509ed1cbe057872e9443113c29e4a138e96273436d49199cba246472f4a118b6a2132360c56d0d8118a64f0862882df05bc2c74a0989620c42501c09903ce15da500c8a30f12227a24ec9df13b2292a0a0c95d13c20294290849d11fe05024ffc1e913fb12dc13b47e9943627ac3f443eb87d627ee1e985c693d31cfc2d749e58896161a420c9f5108221fa334c6670cd207a2203c0b705ee12c420349e3919e15ca4eec875031d03be077859893af0e8c3dc49d1889a158c2e549c7893613422c5c5b10b15197e465865e938b233c46284f88a9b07cc230854c93831d641b149bf8202172a4dec74b08e51eb643a87ac936719e44d946ab815e1aaa4ddca350c8e113421e49a398b2268a4dcc729114a0b924dbc76112d126ce25c889089ef082c27b49a38812268a4d8c2f7094610b24d7c7fd0d5126b639488a505cd07ee0fd81dc898f1d0c263464b894e192a4d5c8b30e9616124d3ca3b0f4e28da4d2c95d0efe254a34bc8010d2d268e211876705891e466b78d631aee1e424d0c8cd0af5267e1ed890c88c71cc423143af89360eba4cec74b0851266e3a4892e933321f416b46578cae07ca4cbc7430bb1265638989629327119c0f449919972070465d47bd82021ef4230893f9586157231cc0eb0b31036e06d81050c7124ee10f81f288af14e451c4151905a14dc22b81508c6320043af86308adb0fac2b647a78ec2232c283c4bb13ea21921efc50707bd0f3e51f83cf07d6171a1eac3cf07aa2922248c93b127e1242303c93f0c0d0b1664087a705891e6e64087a70f35146e49f851a8beb24ec2fa440192761002118c7a704610eae3d38c81075510263d3840887fb1e9c64083fc87f71e9c64083fa857b1e9c15e422d8f4e08b2211cc810845173664085cc801732040058c8d1945089e49f822687bf24fc1ef498f9276368a4c6cc811915262e6408c88931324ec6d243f58bd6257450d877f07e9260645984570a61192e459864a92ff25144a086e28b370c3c2cd497d85ee0e7a444c71308ce22224bac305015e0b8a076c0ed0b3125a64fa887e8e5b232c39640ab81560b8a4b1c4d9119619342314961884232924acc14d11c925266628c910931128625082a4868b0f841a2874b11d9250e38886650c11018e031818a91d71d2c475447d9ada11f46b7493f9d6227dc759493b947a36644028d9a8a0332d428047f38fe628ea2beca3f143615f229cc535156614e2086ca39050a043457a85a0838307040de81ec820f03b408347cb946e329c65987ca91e728fc47983c09273202c72a440392ca100a49ac5eb0a9524be48a88ec925b12a415047f182ea06543f8492b840a02bc32e492987ba06220bcc179033e1fc209bc8ff129904ce099813705f92496182809b05cd248615682e2923f03bc073491d94760e74136827e92371e9c5ea85690579245e21281ac856b1e9c15a49098ea635ea483ca3d1166129c23948ff8f0e1e340f448fd849e060a47bc95d11d923ce55183c691e319b433781e8856b15a415a48eb947a228c20f45a9849e16a2473c94f15f22532471c97b129902b61c883a3015a28da470c5f10b1523764848af112151cf623082b305ea07a425b873c906b03dc07a88e4827704d409d82fc8d970bfc17982e68c5b28dc38c862c863b28fc1948814859b079416641a5854a330c66b405580aa0692085c10b06390a9636582a485431b2c15042b78d960ada2eac6cb0ba909ce3658272906725c451c46079c920b1c72a86070a360da473440ad84060742023c0ad008e00ca37dc1e50c411a7651c88d507061cac2298a348be722cc22985308aff28fc4e988010afd12466b08d7d0922178c6d285f31b7217dc6e685471bc61804164869d0a3512466be84908a2b331c28085150df505060a08835106615e246dc46709c5210e23288428cc731ac3318c6c91b320dc41a88e491ab25c451c46a78e3216dc35348d39b06361406387208d2f273434b48d1818a0324327465f8e06197a463c6e50de2292a461c4650c8e18e216bc2d7147922f622381e8917700140f9486d85ee21b4259831085af201c16b480988ce202243eca3d10e221f2418c3230eb2243203bc077106106be0da81af149119d62f785d70ba2079451a46738ce619d40f448b99b0610bc6c2468584121c3c19b425184a21a12032c1b300ca20f2457c32d15621842365cce503f2338a04ec6cb013a188c630409d813a31e2311cc6b18da2a3c62c44e389c6188a453c59d0e962392450c1e5015e04b42bb4029820a07ca013c029004e056244ec75b08d207a244dc78912f625744a9435b86b628fa44cc4eb09de07a244aca3b009e0c1413f48938746270a448c49b057121964318afb10c9223609c81dc82d7311c2058a3518ea31dc0b58c5907fd222e05381eb03a522261258634910f1c4426c8558910b286c1318711110713643714881918a233c173487f8b6e25ec481470b8e1615942ae487d8e921762436c2f703e61d64436446b88d611a413f485583ce029c0e948098e321102196c4a30ac214da195c32b065a1bfa3ebc3e1030517460e98a7103b1173e2e885cf197232ec6598ca715223292299c8a31012227a094c533025214c23e9c1e703b91a2e1f089cd1029) (ReplayFast.packedGroup 6 0x226419d811905c2112c091c0d70b09046625d873b13ea0512042c33512de09b44fa861509761c441da82ad02760bf408c88a70176249417388cf062a21b444c873a80f701ec0428266823307dc4fa84bb13c202ec17388cf06220c5441b81e91132209c31b40f98e6628da060c7ff147225bc47287e70b2a0b8444c844b0b0a162406b81188177013409180330176030407c416d810a0a6414d8425149208040f681f102d918c63fe88d914710a764728419085107d64888913053903e603080f90305053e0fa814f0305154e238804f0aa5066e1ad819b0c611c0e3b1876104cd18c61ee83470229133603d8085051108862ca88e482db05b4110433b8e22133204cc099067504d609a810901dd18363b18862877f139c377860d13a20c8a055c3050155002600484d90dde27444e683be8b43176417b43e79472114c4b288ff0b090efe3a6880105ee1762004ca390012200446c43bd809e0c1444a87e305150cee09c820b0fa5070e3a685788013200450d8009146e27343fd41b5946e12ec38883e70372070c3e9820d04c9002619d83bf0276286c4b283b9077a0aa4155874d0b4209b41ce837b100205dc1c0834701ce1fa405081150d9606d40d78201001116864e688e501ee12ac0fb863107450cee13688010e9a13e446783050e6628dc4f784bb0e221c0c19d881103e613d422886950d1a22d42d089330b1116f60db85bc86fb0e041be8347035e045253eccc3056d29de45d81c094cb28dc4fa8a6487cf0f9c51b490795f6241a42ecd910be91ade42e858485b30b6451d4313946e16dc35b84fb0b8a046c53b43018dda1ec418942e985e60c041744a7b83ca28aa53cc3dd07850b5e53c82d69113128c444447f91fe11fa53cc7450bb11d960fa876494ef1c9c0f9494b8f12287c4a54a5590d22bb443348d9943e13cc50042d9861e0b62348c3e113a60f0a052c9e1014a148434888d8859b0cd419982cc82d328ec465816889c727844ee440d94761d84465840c88db11b427142cd8dfe0b324eec4a513b915e636d8579083d125e43a8497031d259e4b3891111d90bbe1018a548137026c177488b825a222a53ac7b51af51196230832285b3119416c46af825a21522f2c5e50d5d29162518a4492c71a5c4b14847894621d442349ed825207ca15fcd631aae0afa257c44f050a14da220c5e503d211b43878440869f1c4c51b834f0b6e1adc4f684af10890ac61f089cd0785089e11382b08d3716dc34d4a738dfe0fea538c49b085129be3de899891fb10b441cc3e111f906460c8883894db2a941e14a05845a0ffa4fdcd911319047e15482ab0dfe047a4f9c3e913f5263e0938a0489ef048427b49619aae0afa34dc9f50ec2240a27ecc911932104434d44bf9b9e378a1d5c9f313410afe15f8a29131e13f46b784be854332441d5892d12c20a82535cac10b5526ce43a886a93130fa41e983c889bf137c4d94313862631aa444c1f305ee134a2eac093011e222213cc5d504f109ce1398278853f175414f42bb84e60a7a113c227057517d64c485f4942726246dd498d931236e212fc25f1319027604e898c856f337415b498b98ee262a4ebca1b13ad224e50d88928aff15fc51f46738ce628fa4cec99d1479236e5098a3c898f1ffc26343eb87d628fa1a2c9710689192e2f488da820f0c9c083410d8c9628f2072c0e50219177e3c085de8c2b19dc2da861481f303dc07c4a69946e19e425c870f0731299e230855694cb16d43fb419980be060a0c6c19903192986387884094b703dc52d453b916614ec216844f05ed1fde51b84bb0fed1c8e4fa85b50e45297e46e814b08e929761ee83c292c70fb419184a30a71208638889628df722dc41043f79d3e0fda1fdc1210df50a861fd82a08d2f1bcc37383da8c0f330c25043f79b9e378c16482c10c0e0fdc6ef8dc11b9116b617b83230b5a07ca1d1c3a30d2d1ef606287bc94b725743a588e494b3168457a858894af0f7441d83c294ab07940ec4a53897627d439885590e760c8c4868759020129460f281d8948f233c39e4a01918a280249fc4b109a51dc6080893f08711a3e4fa868f05ee1dc237ac3dd0de924a60f28a3f07ba24a45238a3f016202cc41d85c703260f0c0ec812705f9293e7248e3506d2146a526c8ff13d207a2523c65d03a6064c093812b05fa23ca522c8750b55108e2118410940b04ac17e472d840a1972339ca051396150a2bfc6730afd008650c8789118a0082051ca3b01461cb22d4c5a90305290e4f387c8948327d43af887e8b5b1d643a485ac8e5b28ec3b0872c82af28dc4fa84bb0e3216dc3c2415582ae29740aa416b82d6262a4c7cd8f131d12d63c1857684ef12d413b4a338e8a1f6c2d04a3192ba239a254c4a9054128be4ae88e2823f1e0c0e94107823e041a508c2c71ca907860f081dc8953289425446678cce284234dc69b0842330a515c331065e28aa3b6c26f0ed9118e66d82b686e7118c0808372902b059c40a492981ea24a2516cc7513150c4e1898c6c94571bfc0e94a299b1a263a14ec29d064525461ff8422832306440c543af8cf20eba4a6c94d15b625423b7c95d0ede2b6c4a64a278846326a512c423093111ee125847a9447126c47f42919b060a446c247918f22263a4cec9cd133925263a588f690371adc422465798d631b40b9821f0cad)) (q (ReplayFast.packedGroup 6 0x28e400488b308a613644b7874b047208f40c087e68107109414981ae801328e400487fd11b100d62ca80348013002451f89cd048220040df8733146d011e378819a801328e44b7874b073a00241948333066a02840428305003624942b9813b05fa029402380fd08aa09742c483a5077a1fcc0418256810b0024199833501420e740428733146d021651c874b12de185404282ad05fa03fc0fb88cf149a19e41be408589f21a3446782fb019a03fa004c09900121ccc51b40098e2228e44b7874b00120e740428a390e9625bc4fa86150bc20ab407f88cf06fa19e447f8a4d09de098430d825908d61d8c13b408589f20ac404288cf11ca141c07f80f70456030407388b5070d02163a5896f0e2212ec4fa84f90562233c3f3850701fe23e40b280850b7d0e1e05082e486fb1c4425d89f51472029c2b984e5149a13ac108825908a203942c480e30ab90de6374859d0b190afe3b182888523196c51c40c794520afc14880c7132224b21a3c7fd13aa21cc475431593621d720ddc7cd03750b6e323858e8587274c207403790e600da14cca39116617f451c427793ea1eb208cc119146d096e2b6826484b30bdc4e081f2847320ac41283788247278411c40cd8ffe28e43a5896f0e22185425d82e111320334091833a849b136411e424781d209340f64243897628da100c0f701cd05be39f85ae81730e74136813b06f60e040bb82a907ba049448f835507d60fc417e80a1009a00cc3658455035e0804132816d055e02e40b7424194721d2c45989410c8508fe4cd81f2847b1bbc4df423992de229a11bc55b1592155211ac8b308a60e920f8c6ef1105070e4b7859506ad06fe51f867b08b100260df8009034d06fe0048a1b147d066e458819a83771d8c1d641b989e623140dc403790de0bdc2288036837300d429941a7947e200420e419b940e272c2c1417f947222cc1f3416d949206bc0f8818682c313b41b1414f881e0bdc53541458b721fda09ac0a70272080c0bb86c11119045617089fe81f31ac451c40dd837e06ec0f640bb865227ca052c13b05560ab419a83b5070a029405d407b8ff2292a036c61503d101a622685cb020a16ea01bc037087901162df85c315c228da00dc26d0d3100260048045003601a41ee82ad063e136437789d10e9a0e74136813b06f6235451c85f31166114c1e5858902fe04040ba83630616171a034c3dd063e0f0a00dc06d055a01a402284d90dde2744004874d073a09b4155813b12be006c03682ad075e1c4426c874d00f5006e07c832907760e14026801b119e232c06e40f98e9a16841f083c906161c1417b8ac310ce1d640f981011472128c29d401b85ee01340fb8a3704da0c4442b84bd0962069c19181f30b5a06c40d98475000a130c0f68595003607a416d85af0f760f9206ec4cd123a095c11c823f04b101ee3778a391166190c1f3867712fd01b6022806d09b21bbc4e8874d0ffa23141df87e70c4e0c2c382406d808a01ec194826d066a01b4055839d12be136437789d10e9a03e44e888cf1196037207cc0f90e121c5c08a88af10ea12c445b88ad06220f6c41287e6822b0c8c3f38627061607cc2d687050eaa20ac412848681f3136437789d10c9a0c8c3f388e90c4e1654185870505c220ac412844706f1037626682ed0e5208e4308824104b6095c14481f3098616b203dc26d008a136437789d100121d344af84cb05620c2c03d82ed119e03e448a88e50e0a04042ca80dd05c103e63a687e681bb111c2e5407b93a21d34394861106461f9a022c009073a18c4136807b063e0f740928a3901ba0aac15482ad02760dec4b285e1068e051403d839d063e09b406e813b06f60d1c15582a9055a28e400480450956066c0fb8277062e2932022c39d0c6209b403d83dd1472037409d831f05520dec1a380090e221e9c4fa84bb12ca0ab4022831f07ba0f241ce826d02760dec1c08177055204d41af898907de0bf4050804d0d96247452488cf01f224044314045810e233c266823d0482096c12b891d008a013417e80ef0b7216fc3c28114828b28dc48f835b09560fc405081f7009a00cc365845506fa1ba44fe85870b26293208ac1c10229021e4fa87a709761c444318763112a046433b80870e09046625d89f510c61c44532808710d903e62df87850372045206ec07b07ba0c7c00483c2810f28e422886950e761a1c0b08898810b23943f3859502f6226439d81c280f703e4318826d0f4e27d430a84bb0e2200243a6839d147225bc042807b0e9a18c413680f9010a0aa411b839d147225bc15680ff119e22fc46682430712185438880dd04da0e74156813b06f6029c4f083e1147225bc07f88cf13ea1e9c30a84bb05ce15cc17c84e5149a13ac33c849f0c6e053c41b838706c6021c16540dd91ca1f9c4b38913118e029c08c407b899613e44678303060a0bfc432875f11321cec19d85590aa601ec381814505c2112c06b86870b0a209411a824105860f0c14c874d07a60f6406e87e711f60c8c0b683f88387185c0f9416d843e05b20a2c4bb0e7627d40a241198bc228e44b7874d05ce15cc29f81c309ca1e1c4a0841911321b8a07fc9f50f4e185425d871110ca0c543b18899112a0462042ca3912de09b44fa861509761c443a6806d066a028411b824701fe021427c80ab0d1a233c17d88650ebe) (q (ReplayFast.packedGroup 6 0x28d43778a3907e217cc12783dd030603dc19f449f947e286c0d3402d947e286c40087ae80571e342248876804f009c1a6802d00550a0e45288c50506227a24bc76f1471125646784bb110d1226574853c890f232c19d411b8b8a046c27d447793ee27ac479439b8b12060423b4235846a28e2103c4610c8e0bd2073c2070736039a236c801147911ae25284d2886b09c43c4877f086a28ea22ec9f70b8d116625d88c50e2213cc2ac4229927603020f7c1ef04510c4e51b89f50625115619a82fc88871e0c267443f92f2251a21ec793098d10ce51f8a6d078d10ae0e48186883b175c0a94405946a176c2c3435b83ca0772094c9f706b500a62e5812900510fe645989db12d61bcc2c143f189b218ca1f7c46f130e0c6a0feca3903fa168a1f5ca3f06da10fa0d7c2b5035d0b163cd82c514690f9652e8a3e87af10843768a3687970f742cf43bf819202dc44440df83d2119c06f425f84be31ac04e8253188e31145468c6c877b28dc4fc83f8806f00dc51a4141828228f20b2c09102c90b5e51e88b305ad01a60348a34829f053c51e43bb8cf62212063c0c714750c5618a8a3c875f295c51f43ad895e28e21d5c7fd1401096e377825a874b0c7c4bd840281f303e451c4155825a055205dc0bb147d0e361948480871317a4236438193e628fa1beca4514790d8624b8a3c868f277451e430b89c628f2183c7ff13d10c0e40087e885ff101451f42fb868e28f204cc6fd01310afe35e8a76855f1c6c1d5429b9006137a148c80313f90a3639484328517175c24441518a6a07e40a842838f1228e2066c495019909de4b08a3884cb27544ed8a4a835f268c0d7423f92be08fa130ca43121909760fc86ef03ad088e43c88bf044500ae0158158824b0c7c092425b83f21e8a12bc0c9018a25ec418424d820207cc258855a8483119c2778442847328d42c987a0845709b44ba420d9476260c2cd420194720c3c3bf8a210cc107f6559858083e31ff446c41bf92ba28e20ddc917146d06e61b088ec836b257422e416b945a15c40b541af98b228d4622857112a1066e43482bf10cd05fe18589ef078105ce3a085ae82df0a340d7416d849e01820b2c5b30bc9058651c874b147225741eb41558bde054e4bd88e6829b32643e58cb50a2904ee4c3869a826b22d451c411988a625bc30740ff947e0f7418c83c281fb22cc42340f98fc22182077c155146900e64598038819b12b415c40c182e615c451a40b9947e19ec1c640219152204c01040ad8eca28d2050c1e70f39021e46783050c9901ee22885ba800f09b4003404d893617ca003c007048228fc4f58801139a150a00dc7f500f50026229843c800f001c377801b00120c7c1ce85e1024a04e41bd88d51472114c459833f007205340bf88ff0e7e1d1414887d513d9010614d8720800f030400381390036002418f839d0bc20aac154812506f6235451c80410dd21994336866f146e011c0fb844b03be08042c3404180120e7418f813906f628e41c088d502ee001c15482ab0bc20ab400d83dd0082247c0ef80a103ee1b2c05680b906aa0f3c53183f102d9010600483dd073a0c7c09c837b14722354092800705520aac2f082ad003628dc388867b0ef219e41e488ff061603340438471009a186c02081de810f03fc08c86e50de228dc0668009063e0f7400d867b07920c2c33c839d02720dec51c877911fe12ec46a85e1000e0ab40438925060a0bec077876301fa2252077c36310ca233407784ed104e1fe407c4087946e04d4004831f073a04e41bd88d5000e0ab44678a37010d04d637286f1019a002418f83dd003619ec1e4830b0cf20e7409c837b14721de447f88d5000e0aa415585e1055a04d446680ef104e010439f81df014201340198573103d04d625d87110aa6218c19d87630f9a247208cc0a70fa61b2c0fe820d04ca022415789e5008d03fe25d839d01fe233c18385530376218a07fc2830516232c30640ad8d021a0c05688ff02dd03e639f80f881fb177c3ad882681df28e4225861b08d61a1c3b187f902c1033600d867914721de400382ad09de2932003c01b000e19bc33685e1147223fc02384ef08ce186a023c2e11499001e51c80070012006c12080cc800f00241ee813900360c7c120839d0bc205dc1bd83c309f223541c089a90cf626d4340868305fe0c0c51c8a3711fe011c2b6825b12a605b4003897312ee093c276818e819b0f7418f83c30d021a0c0dc40418436293200dc0c100120c7c120839d0bc2049409c837b00820e74004831f02720dec2f08241019a006c37489430c12029c51b82090d9610ac0f180ef055a1fa41e780e704c903be05386cb063e13e4181813480371ccc00d82ad019a00240f3839d063e04e41bd8a39146e299405384bb13ea1b2c3fb85b901de0bf40da81f70a5e127c5264041947222cc37784530072235418f83cb03e209342a085450e221a743a28a37127a23fc2c48153008213a41f140e786060fc42b7401b80120f741ce831f02720dec46a801b09f20f0c46788010e660462066c00909de03342758a39149a1ccc53240cd87ba0c7c1568801078503063fe88d9147102ae17e80aa814b10042fb409992da1bea042c59511c9002604280090dde28e4459896f0e96114c2c484d90c5604a41e582410df608fc4ea823d04b21fbc4f88736810b) (ReplayFast.packedGroup 6 0x3dc02a84750b2a0f841d8899b11da040c11e8743053622f202ac1890382109402a8a3703e627d412b4061802e004c51a843101e2058c085824f094628e40308323068901be419895f086101a636486ef0d9a10c4419897b129d00963de86d30d861c440348a37020603c40d883b10311006600c871309ea02bc3de4019819e029c0128a370032001400a8a3d00de16e401781b700aa07ca037c0a7015e28f400c8005016202cc0b381f3094612c408084f500de28e429c86c30de61b3419e815912c501be4bd88dc80b3158c36886c7099a1dc202ac4a3022900be05780b1039a06b40d5807d076201fc038842a804b00640028a3d019e029c057810709ea07240dd81f309ea02bc38887bc803328f405780b10166059c05380cf020e13d40e4802f03da00640dd89f504ae000c0f94019805e07b40018a3d016202cc0b380af070a029c00e81cd09ea015401281a909ea0734067801d014e02cc05880af005e07b402a80250006059c1c283b10856093c0378073003201f40d685b912f601d44858323096201620d4c1ab035216e425e897b00ea242c19184a300b106ee25181150d7a12ec388833d0e62128c08a86bb119a1ad43e481b308ea03dc0c483e1129228e20d9c69707b618440ed86fa80b319344668058804b28dc0018a3d02ce06dc0c382570049015651b802f03da000c51e80b10166059c0578385014e033c08381cd039227dc0d981b7030e01543138949147106ce4f889f703da000c05780a7039a13d40d581a90b7212f44bd88dd0646128c03a805880ab0bf41da805300aa01f40c1807f00e301c40374187922a0c8c08084b1077d016648a8101067a1a5c29c8a38805f28f40678107039a0724007818713ee27d451b8059084a00bc1308a38830f02bc27a80b10166059c10f81870e2625ec3de880c830f061c0d985b7146d061e2dc821f147a02bc0678107039a13d40e481870b72003c0e6802f0b6e06ea0c3c18703160f841d880f700a60bac0d586ff0e220a6c2da800103e61dc422d81e884c3061c0c583e114b505ae4d58a3882bb1b243668548819b09c424b40758da61b542a48a38804b25ec46e87130c5e1dc200ec5eb003a02cc058832b02ce28fc50d854b14710076083897b0bd6033c64885cd18b2097c64e85cf09ea02cc05880a7015e2f045ea8569056a1c4c0d782d30f7a318400e816b029a13f415b8279004a1b7450f86cd1436282c50a83131bd628fc74f8421070a39c403a84b7068228f203ac0751ce210844bd8e490bd60da471a856107da298446e8ca70b6612646d5847f094235643da8dc1092101d632c846f00ea35bc6488e3513ea329c6d5849909421ed46bd85e30f3210044c685f90a8e293c1648de31b82373203ac25703e628f42e58611156628e2012c0af09ea1c4c3de80b1016625ec2f58159019a02bc27a87130f7a02c44bd85eb043616cc1f782b30dfe009446e8a3b08e201d4191808704fe0dbc2a58a38819b0b7404784b702ba1b1c1f58385019a0cf4130415d8152023c0ac8713016202cc4bd85eb09ea1b8c4eb8113147e0e144a7895b02ba159419242dd815e056406784f50e261ef405880b312f617ac0e482dd0bd60e142a58a3885bb28fc4f5834f04ae1dc40f9810108ce19341f5836d03d222fc363854300021d7c1f089c90dfe2434481805307b6184c16e43419006224219ec567117e1562130c6e70d2e0982066c75903e6040410980cc85bb16f40c440cf819e1b7436b82dd0a9628e2192c56702020fb43ac826184c2253a16ec0cf0ce228fc19a83330dfd0a0e2f88666819f02cc05880cf070a28fc4e789eb0af9033e067873484272164429855882bb029c27a845682b327c438b89771341033e0838213019e0b7451e40cf8426056449b80b10166286c51f8167142a282c36a86df015e029c375810709ea28f414885750b9622b4067828302ba208c41781e9109a297c47a88f906c50b764f0899b02010a0e4f0899b094e23b41ed877101b20c8c35f81148427257451c41598dbe238a083c10702b228fc19283270dfd056605881070166084c51c8a1b126901e619e83430305009603c802503bd041e51c810705ba0f940838159147609b450d8934832f22cc1a0415982b2286c08382dd07c90566083827102d209b42f5843e820f041c51e414588a6161a083c10706060fc408380f505060514057849f09ea07241e583dd036e060c1278801022a1c4c3de8258822b158443a893e820f051405983f1093e073c08a83f1028a127c14180b3039e041c17e83e4822b0f2c1aa83e5032e03b417e410b82b2260451c41078436042c08380ed0b7225ec2ea841302290a0e4fb89eb06a905160a2849f07e228dc1ee84c7146e199437580b3039e0a443fb85b901da1bfc17e800107760f0a0a2c0b307e2127c0e783dd0506286c36e83e50b8e0bf44fb81448507072424f83dd07e203d40c1824f079628dc38880af0166029c0e784f5095a13d414144ad897612bc26384ad146e12bc26144ad899e16e407682fd078619ec2e088110d7a233c0f982ed026a12b2267ca3709761c443fb85bf0d8e1af40f98771020213320a2c14501d9133606c85ca898f27dc4f785c68987032406289f504b112be400880507c912b63288a3887e3072427a80a707e2127a255c4f5143e0a0e3fe828287e3))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc0364131947a091421641179436117a022c1170262011215ac2b5145a262c31180f8876b02bc10581d087432894303439393ee0fcc486438b88460694152842106a90e265ea856908110de609082ee86eb12c44d9437392de1b12027c04f0c6905be1bc8a348107020c14b8424810705bc041436d8e96228c2d14355994a28921a7ca37194e10846578a7c845b08b4516898b0c4628121a2c2b718c2262c0d78c471409043651e874b13c2241c08641ad8b9a06b2118c2b704610d066c9898c8677364c50943399b2617d2198cd911425041e3da810686571ed46be43258ea6041a152ccc50549097e12f8c9c8017097c005409d813a327218dc09d00150b16162841086330b1424c42ed858a326a15ac2b508150b4e15a82d2845b08b42054091812202d404a897b08f5098e4b782ec84c314bc13040df9132037a0cdca550335059605a8164836b098c51e417984da06d2084c10902f1042e0858a3e832f065c51c40ed864e03b2189c9eb08b9031e0638a3885b302dc16c40b9817228fa069c4710412034c2ab40d1841212f4068855c82b328540ac43078f0e0c1a184c78107110bb62ce83230e96278447742738efa11120d6c5cf035906ce0f581b2835b06b413942dd9306120215bc22d05a501f651b8ca7084201f2159c4bb13ea1a9a05cca1b01710a9e0f281d2805322cc01440e1863616cc31e80e110890a3e05b886c84f7296451c4279930e1102131c9e1137908f63a58a3883fb119c3898658805f28e43a58931128207f41368a3b06ea28e43f0830f05ee00ba114c2e101f9087e19483cc83eb0c241d082a683db28dc38c85b106710786138826d0819076e4618ad11085073e51a8093011e25bc2258404839b0ab440083c28393041c6ab8752836b09c40da8a3883831c4c50b89f1130a26820dec54f0aa218d20ddc28f02dd06de43b8a3881e311bc07841b3825a074a0d8c7190c4906be62c8571019d06b60a6846282e71e1c0b941ab8e521a320d4c1ff03c1068e1c58393149106260d78498807328e422986ef053200e447f41878dce1bcc52541798b7213c431a41638bd6287c44d4145866217b208ac43d1479042e1ee83190b8d041e2f185e708fa35ea081c29b008d03e615a83fe81e3232c2af40d7946628e206ac0f90fc2113c24440cf98c228b2066c305027628ea065c97b12a502ae11582a90155020650d893480ff28f43fe841e80fb32cc663400992ca002203bc789036901d64bd890a80e7043c320407184da0332037c663045101a6648842107f9018650683f880b3257c0404057939a252202ac32303ea299a029c32303e61d1c47b402d8ffa28f200ec75902f21fc413d4001800213d4057805309ea02bc00e80010059014e02a825713ee27ac2e38a3f00a60f0202ac7130f7a07cc51e82f7005e28e2029c3e1055a21f2017ca3d09461d2c459837d08e62014158402d8e261ef451b8a3d09d21a2c17b82d71471009603b8a36803b28f402c8001020e073c27a81c9016602c405380af05361c4425d807100aa27d4016802513ea02bc3888a3d053613d400e80610b6a2122016ca3b005a040444388cd005e1ecc4fa84bb0e220a6c1f082b1139a171c17e806f043618e42cc8a350fd6274402982f70fca07a2017c02f00ae28f40168101092a01a43d98711043629942da872304d20bf40db82ed0e5215d44cc80d90a6e093c03988e080af0cf40f4875f0e86219c17b887301b2172c373869700ad01ce07b818a805f12ec0808887119a1c4419e80d508b600bc06b81f30d9a1b9c37983bf0d76292c4b9895512a5015e3e488ec805b130c51e402589ea073c0008059016602bc0388711147a0a6c05884ab005a01543888a3d0536015c51e829b10fa009415889cd147e0bf410d899280af040424a805707c20ac44e6868b098e28fc2e387f700de0bf42cc86390bd6184c3f5842680af1ce40398a3d04361ef402b407385fa09a4176872914dd00b651d801d00c2086c43e802d05fa0ac202bc46705ee265c0f440558e2212ec19e8a3d05360cec32c87710e16233443e8871004a0f8415889cd13aa01542638a3f0b8e01bc17e859904c61f243f5805680e302bc0008a3d100a200451f817f0e2213d40388059147a000427480730b4e28e2039ca6505c101c612b887f0202084a037c5b903461fda036c145146901a6080845880c302bc4104059820e13d436886c7147a029c057867700b20b8401780530e92000433d8805147e05fc15884bb0dba01844ae8a3880c31bec4768923124e05ec39b88cd10c9016627a86d1147a02bc05386c700c213d40008a3d015e029c3638025020201640f984a30a7228e2030c827098600ba02bc0f701d6161a02ac5170a1a10b2029c5cb01961962017c1010ee2032c2e54025947a1d44438887d07c2131c1b1401d897628f42438373119611a444e887105c221aa00cc3e1098d004e224816a8003000451f8a1b034e28f2000c1c9039e041c067801d003201bc05880b302ce02bc1c280a7039a13d451e802500d2018402a8323030e18440de88ad00e2072427a81cf020e033c00e80a7016202cc0b38019147a07340578385004a01a40308055122a08f42238187037a004c02980570dfe00bc000806c80e306241d881030e221cc435a88cd036501b614d806c80ab01bc00b801108ea) (ReplayFast.packedGroup 6 0x3e46da83691c9212fc0268dc11b9103e651483ea815728e451a845312de065c4598531138e02aa04cca3d147222cc51a8453006a0cb44b7874b0b1208d451d829904e225044a2893d013202ac0fc86f701f2096c09c839d146e076410484bb13ea0abc529842f067a0b2c4cf40f981f228d2099c23f010a288c32840f98862095c11187ef13ce27c452540ab947222cc3a58a3512de114c298806d093616541f340359aae2f041698c91058a027462282b5029a0a7c6678463064a36ac2008a35147a08d46b78909147222cc22981611bd628ec14c82710e960da47248255193202bc4ba81331b820ab462c851106fa15c42eb80f907160acc1f58d610d5a35dc5148db51b92013473880ab006a074451b820910810ed671e8e690476089219dc4a308e500d651a80af0d560814055825d0069013616485f90582180419d4035946a25bc229804d006a0d9211dce4906d208ea12aca39146a114c51e82bd10021d2c45989cd108e165443e8254857b28e451e82990e9622cc4e683bf11fd02ae13680aa85430b5c51e429583f21bbc2e840dd85520aac3e883b48023004406e829481832f042b480c083db0c7c1e14103946e0c1c1508102839f07b451b40c19922311415a8c99146a073c15e80c0826704cc39740c1834a1ec4648838b034a0f5c06042a1904e2992037ca2904ee00541b6806f0541065e51c8787032d031e6b782a50e3a031a099c13312e90b1604e82c482a322cc251856102a10e861f483a113f502ae09e813f015510c64bd85d7116622bc414854d156e18ec08085b3105a109624d82728567333c1f481d5071632bc2128ca4809b138402641899ade35dc0c442738b4e011a0d0cc9104ee28a400a836d04e5061e4bd870f0bd616dc31e89f5148212ec40484d902b20cf441382b31036068435a86bb030e292c50587b881c303841708258885735bc48443a9875228fa0f6c67d03d90956414825483ab27ec0ea8015002226440d24427849620221c8c62d0b4e0e421cbcbc1072d10965e080f9071224ac622418999222f040638569031109ce32b827287132f041c4442388e211ea19cc79506710e86648801500220db44c88657074110764d881f287fb39241fe441b82d228e2209c00103ca12d21cbcbd50ad20622126c1f3049a12c426e883f072d0b5e17b82d6846b28e43a5896f046910462ca824487ff136438980f18962158407843f182d228e2180c30107fe0fc43b381ce8817257c2eb894e880b0dfc0d1837a87ff06c4180cca5195e28dc0d28301071506be16981ae801328d437c80088027004c05387aa87bf24e473883de87f3257c20e42d19ce21302112c2d1044a0fe21fec93906d20ff219dc2b90fb20cea1fec60107bd0cee508833a85db0a0c6da82ec87f30a0c11341b5845a1dcc0da43ed8bee1ab42a383fe87bf0ae419dce69044e130414142ed9b9213043ec8e691c7a0bb2163c2c70c050cc61638e568637202c30142ed9016395a162c31b0b9d002e00585ce85733a7c26442259d3e0892141ce9f07bd0a0612782b884c70cc451e40d581aa28e2118c3f9147906ee1f68a3c810706ec04141cf839e0b12076c12701d9073e15a82ec8013002451a41c7893a15ac1fe418d92f21dd205ac05d00be063202cc8c9142a1c5405a401380b2143c51e8a3705060a6c51c895d11fe004c08141b5846228b20b7c97b0bd6253a0adc4010bf1034e28f80d280b328f41408a3500b228540ad8a3880b301644bb8a3902b728d44af85e10dd2167435289e102de0c1c0e7826306e623c443a84a5038e244c349815b091a06d2140c73305010cc643a84a5061606d440281aa850328dc332862c81a3158406840c18cc6030200bc33105020cea00ac017002a0f921b6c0c907d50046007801107c9038e1b68a38818322ec06040d981c603642c443ff85923a7c28d43fd8d7e11aa1fcc8a300fd046e08d81f287e3108c0d8401b803624d20dbcca7036e28da101c20300020772092c26d024902a627380a8820b28f440081048153287405443e994ea07521e6cd61079906de51381b687b7289c2114117822e28fa1e6c32b07990f4e0008cce8777205451f4341864623ba054c81301510a1e1a28286858720044e1428798b22f545e0856908120eea139ca37194e108425441d58f2e0d020dbccaf036310840d2416588a21a8a0a3c7fd081d01ee51a882900f607ca0a1c20704b104161618a3c80e723fc0db401b94721c3c5058a1512f616dc4fa813b02ca0acc039810508e21c9c48581f303aa051c35a814312061d8c485807112220f6c45f84d9010e17ec143801b0b49041650a8a0b056616dc2f5870f12f619040ad89f509b21c9c48581a103e6075438081b080e728e403988b3147901ce2308a1502ca0acc2db85eb0e1e25ec320815b13ea242c0ea8a0b147a195452581050bd61c3c4bd85b700e622fc386407381c601ca027c471009d05965208a390cf219dc41388ff0c95025604a8164816b25dc4f8857a815322a413940a3815202d4051421f87d20f4c10f43ef89b210e21f6c8b313390eee5ea841b07750fae45c8a3887cb234c3c5433990ba0a0419c43b9877213e20d7c2b5035e311a1a2cc5906890f364fd8341050311f46bb426784ce2a6414043cb825a07940ee43bf947a203c53843bb944e1d9c1764245946a)) (q (ReplayFast.packedGroup 6 0xa6738816f07ee00a46da8c471236068202cca3912ba0ffc1004057802e00e426c87130f7a28e42d385eb12f636ac6ab8bc105a63244162809d003601f414f803501320d3c1928401147a07c46f58ca7195e2f54288802b146e10841b48e49072e01643038d6f1ac20f346bb85f900d236d41fb84bf1ce20b241608dc10c0237243ec812d1422015c07a838302520544070406998b215a46538a3717821e44514801506da195c2188c4700d100e600b8a39003628dc01a816312f601c400040298bd625ec51c88b312ba114c37780390b2a16cc20b811907c61b64014400192ea263c000405992f628e451e830711661d2c4ae877f0612016412480d504021f7c3ee87c705ee0df4251880308e611ec383826480af38d41da402b802e28e450d8a3d11660c1c01583a2809f0f4c1fd40218c02008200dca3d0036005c01a8187009a07940908202809b28e4026878d0205013651c895d009900866b783691c92075406386ad004101360b58449020500861648db51272372473487d900de089200dc03509ee0c1400b897b0bd61c3c2db804f0e1e17ac35c897b00e228e400d8969136e21043b1827f06de28f43a588b305ee128c1be847307c2073200ec0f7107100060f280010aed005e01a8a3912ba008400e812b024e005c51e874b116601340f2811f08660f8451e830d065e059c41a86ff0cba0644127847315f610a2026c035003a0484010801703ca049c08f80ff0bde28dc38c8a3d146e28e43a5843307c2257447680270f1a24bc31686b903e625641144027947228f4459874b12ba194c2d182f7032a201c2394017806a079400e8127023e04b473881210bde008451c895d02aa28bc0c68d6f1aae2f0464881af19320fc413889750ad2333c5ea8c5907120c0416982c5057602740a68463064a242419c8017125228f46d583cd0a2238d46f583691c9237041f6401787e22f041698c91058a355c66782bb013a06bc0a68463064a35bc4848c9912ea15a45ea8c5907120c0419c8d611bd60da47248a37194a1c640c486b9002e28f46d583671b6a12fc0268dc11b9100760108035003a29ec51c8a3d11661d2c5288209054e13740f285d112ba030417b8027147a0bdc0f282ad023e26642d580eb1071009e158847309460c341008243146e28f417b8a3911661d2c4ae81e501fe0ac40bf883511ca23b416b84731006093c251818b03e606540bd81810b462194229827111fe233c01382bf02bd00760558ccf17820b4c648809d006a07942e880990a02118c6ab8dab05de15a45ea8c5907120c041e68d6112f6108416282bb064a100451c8a3d11661d2c5288209054e02cc05884dd004214443de85f905ee00746538397125a09dc6da84bf00ae28f417b874b09ba0b7c03683ab046207cc19180dc80af37ac1648057055a047c2d5821b0849037643d8759072502ae51e8a37006a07942e88a3911661d2c5288209054e13744ae80c10039015e51e88b30e960ebc71a854707fa39c416682b108e6128c029401d93ea28f4459874b003a21fc08081f304260df2010ca3912ba00d40f28021015604842f7812707e2047c51e874b116620044e681bb11b60efc20f824f0dea015c1ab8579033e09c43c3878d11fe07cc4ba829d0296039422780d904f60e6c31f863b041224dc32e82c309ba212c42883c4815728e44ae803503ca174451e874b116620044e681bb11b6107c12786f500ae067c0f9810101b202aa060c0c501b21dc2055c2a714a2137410486588043008451c40998ad22f545e08c99036a0a1a037ce3d047501b6462864c806b01bc01a8255147228d44b78453147a1d2c45981970b12135424184d10b2a01b42c784ff021e0bdc239842d07c20ab4219406f946a01bc37780ab147901be01a82551aae2f041698c91058a027462282b5029a0a7c51c8a3512de114c6678463064a28f46d58299046a1d2c4598161015610041388d6f0b1237ac0fc8dc10a2217dc0378255146a28f411a8a3b006a0a641388a391166114c05586f70dfa25bc3a585890f1a0ca41ca8941127a0cb404c82ad05560aa43e7836b0dfe086c47f849b075a193a04cc74b12de10cc07f830d07820ac41178a3713ee23b42ca84bb055e10bc0e282e109da066a037ce7100de2f540608d61079a35dc35682c90582026415682ab1166114c1968a3b06d210bc06e83531456059c1a8802304cd03762888dc107d610bc5148db51b921f6416382b9044e0a0c2608e69066238f471a83dd02160ea4189835f06b228dc12c8289097617fa04cc74b12de10cc07f83e11166114c196813280df28d451e8235147600d414c8271147222cc229816112de1d2c2c480af12ea037414a830504ba0ab40978209040a0df451b876908e21a7a01ac035146a28e419f8595007228f201ac3691c9209546ab8bc105a63244162809d188a0ad40a6829f147228d44b78453199e118c1928a3d046a1d2c4598161032e35bc2c48deb013213746e085111b5600d42008bd50ad2135424180c109a216546b083cd00da20742c78d770d5a13fc1b585c9021e316403782f71b6a11cc2168dc907c201340e683771ce1026651c8a3d116628d4229816104aa333c5e082d31922027462282b5029a118c6ab82c5053e0c946d58401006a2f5406083cd013239c411a8d6f1ac235dc1968deb0a22) (ReplayFast.packedGroup 6 0x55c51e89e10156029c06c80b1147a005c181801d11e6039c03482e3064e09a41d88a3d002e0c0c00e88f3001207ac05380f5016901a600b801301620074073831f0156029c06c8a39126a1b844bd8a3d060623cc1d880d501be0fcc23b806915f606ac2f588cf060a038405580d5010d03860f980e10e8a07dc1208473097a093c16740e7947a005c181810b003901a600e8a3d0156029c06c8a39002e004c4bd81ab01aa037c0ac8477147a0c0c20782f70e0a09641f089df13b2233c56188bf00d20b8c138894d12ae071a06fc3070bd60a4423082f5012203cc47f80de803b02ac05380d90d1a28e40d58a3d002e08744f0895d0e96098c0a082e10f1a007206cca3d147207c400b40d58e26005e0ab80090162035451e8017015607ac05380130e5a06cc30c87a903ae047c479820913ee0fcc51c830712f628bc518825704e21e3413182e3148e07ca06aca3d13c202c4055800903d6029c0d986190f52047c51c874b12ba03543468a2f11ca1e342cb82e1028103564ae8152802f035405380ab016200240f5801700261cb430c81d7041228f44e98a3901b211844bd83070122036c241865881ab28dc335862c816328e451e85a7016102ae51d843b0819007e51d877f041900260098a350bae00244bd83171472259406a8a3d060e27d440484bb0cd20b8434786a6801328e451e80091006043a004ca35147202ac4bd800904e2100a004ca351472259406a8a3d0bae002451c8a35014e048451f8013146e02ac51e812312ca03542eb89f713ce27c400f88cf117e15cc207814f13be0bc41d383a50f4a1a82004c70504b2233445f834713b2277c1d38008803f27c457889e713ee28f417b896512f6175c188885706ea04043a2814f116222ac1d3801f0b6604da055ca35021a28e44b280d501d6048451f8a37147a048c18f83cf095e029c51e8123063e09b436580e701f228f4091831f01ce09b405389f708ee0bc415582a9081e278c05540f98e0a233c08282e705560aa417c80f8821f28d44b285d7047209ca07cc7cf021e05dc52440eb946a28e44b280d5147a03e43fe88a31582101c32740ab8026175c05387cf07a2043c103870515e20dd4055831f02ee03aa090c9eb08da28d451c896501aa28f44e9834704b1043e0f181fa821b28ec21d840c821729e451f4105947a1a44146840e8207174c389814281b303640d58104820320a42a6801f0412121207ec8c1135d03e64b280d501b3036451e40eb87aa0c4a063ca05018d037607b836480df037451a404d809a1ab403740dd88a20b6a06cc8a3028d03560b28a34819728fc3db86ce80b3016435c400b84be002a063c3db03620d541524017802e074a060c97b084d00861f0802080e7392403940b392f6102a058ca3f13d60c1c2bf40ab93c208fa03bc34306920f0a039ce3506d201da037c2c912721814037822705062464039409984121c4c32e4035904e00d203eca3d0192021c4d6805280ef18041ef40739cd20b42037ce71057101a60f68a3e80b317ac33a40578ffa2482029c41d147900d601a81e8809f20044e68a1b0ff501361f483cd1ade0b746ac4039947628e416c86b2806b16c420b401580e628e2000c001002a28f4014ca3f13d6273440082fe802b00540008a3f147228d44b78453147a0af44598801139a1d2c07e85950bba0dcc1cd826a802b28f400a8a39000228fc4f58801034e1ecc3398a0f06f227343a5880101fa22cc2d3897b00522574214841f077e1064139824b068223bc2d984611222061431d4015946e28e40008a3f00520e42008c015002100ae4fd83cd002a0db432b81b6805320640b94027943201da00ec0fb0c15006e05b80c90499000651c80010219005e093811e8003106c0148035002e28e400e801b04e21e24000401b802e00a400d8035003a00ac01382ab0552104a00ec01b00520fcc01a80170056042c71a8a3d0a2228e44598dab08422f041698c91058a02746ab8bd5013215a426c81f10a0237ac14f80390efe35bc38987bd009a0ab46e08315003a329c1a78caf064a2424200804f009a0aa400d8029006a0514539404f98b20e5c204860707421ab4164804f1ce20ca434582d6809f14442fb8547063635bc6ab8d611aee28e415c822700d20bb2026c01709b21c4c3de8a39006a28f400d802907e600ac08588b30e96189c0108052807300d400b8a39147a006c014802b11661d2c4ae8027055a15e41f0831d00722b6c5174039846628e2015ca39143600ac2f5817900721e24000403994722574065402b947a200451c88b30e96273420f887d12ba00ac3c3878d1126212c42889990202036411b402b947a200451c88b30e9627344ae85788053005c0268a3c803b28f4459874b06fa169c2f5829b0f0e23fc41381e50b160b5c00e864e804f28e451e80ff08660f840138948804328f443a833a8037106c6d58d5717820b4c64882c5013a006c03e829f006a00e404c834f064a100400b8a39147a07c46f58ca7195e1444459802b146e10844ae8057009e06946b083cd0bf201646b78d770052005c51c8a3d116600e402c8dab1aae2f041698c91058a027400d807d053e00d404c834f064a10042888ca7195e28dc2108057009e06941e685f91ac20cac0f88deb0ad22f5401583691c9204940038dc11c6a311c2a383190041))) (q (q (ReplayFast.packedGroup 6 0x257c1b24017947a000400481e701ee16540f982f70b5a1d2400b88a50ffa23f403f4017947a0bdc0f9800303c2000400481e7014e005c0be825907c20c4c061819903060ccc1738385049e02f43e788cf006616ac06987d2802f28f415682e113720b9423380c30cb20f842898472802728f4000800b0a0a1424281850b09ae16ec4148871085a28e420882e0801b28f4000800b014e0784007850b09ae004c00680528027000428482451471003e51e80f1147601f404380568007000c000400d8b2a0b82001c00d015e18640018a39069628ba006c00d147a0a6451c8003015e0d2a006ca35114228dc006800f04da04ec51d400f946a228451b800d019a1abc51c800302c613e2006c0af146a0f2c107812d0352000c194800d05d2087c1bf800f03460dec0018a35001a08ac51d80af147228f430c8983005e2692007c3d905f207ba006c3291472000c006802d001e09b451d86af015228e2007c3c307c228f426288a30a460582006c0af0796083c4508a37025a06a4001800f0d5e026c51e82f3009e0032007c8a1146e0ca4001817f147228ec3be88cb0b2228f407e400d86520f0c05d83d90809002e2f785d310a9000e05782a9055a0aac51e80030f061f3c51a812f147225940068a3b060a003c51b80a1001625ec01185730e9605744dd82f7083e237c122400b801e009415482ab00061f3c01180af0012079c1568a3d05520aac00187cf0f0628d41fc8a390e96003451d83050ae6007c0068a3b124a0be46d58dc1147a14440048c9105520aac00187d118b2097c3c18c4504a628d42b880cf029a002c6ab829f001e28dc2108ca70d1229f40e480a51c6a37ac2a38a39060a02bc2b9874b002635bc48480a10f9e259409782ad13f61ab4164807307e6005c01a8a150d9a282c01b85ab083e093c1f0883d0776020c00c4035816628d2012ca37001200941d98064804728e40978271145d007e51e88b907ca21d436d85ab07c205b200cc0230699004e15482ab0006003c51b80a10f9e020451c400f815e0aa415580030fa21a1402c800f147a0ab44fa8258801f0aa415580030fa204bc51e82ad12f616dc4fa81bd051d003651c82a90556000c3e78783146a04bc4b289830ee9000e51c895d147a28e43a588b3015e007c01a803f0006260c0078a39140628dc42a877f0bd603ec2d182ab001a059c42a8a3d055a004c01c80190af1004e51a863902121f0c3df897c801f000c51c803f015e1f4c1058a03146e082451e82ad060a18644c1857304921f6c3e287c10f8e0e7c43a8478800728e401f801f015e280c42a8a3d055a28ec18285730e96000c1f08429147a086c2918a690029000e057800910aa1f4c0ff8035007e28e451d86190556007c006816703ce000c182895d147a280c51b804f0702003c15684c70792004c5018a37015e1f4c104820b0c3211c434f401384fe1d8c123835d00a218e407b806f06c60bda007c97b072a252c365892505f20e3a001ca39007e007c155800d006a059c07480af0fa6083c0ff8a3d001e01141c08041007e0aac00f800d006a059c51c895d147a1d2c5018a37055a004c26383e100060a82009c0030436280c51b80af0025010651d830500860d340208293052e29241ec82f903de0b9c21a897101c5004e51c8a3d05ee004c3548a550ef6233c2598573091d01165018a3710aa013c51e403f803e02bc3e9820b140600fc42a4013947a0bdc25c8a55098e0f84009841e807f086c51b8a69007e25ec038403f9476028c13c4035940628dc42a803504e226dc51d826d147225ec3b74035940628dc01a8305140628dc05787d3041621541048a3d055a28e42b98059146e27d42db8a3d05ee10b402281f30b5a0c8c0ba897b120900d64db8a3a803f02bc3e9820b140628dc1048855147a0aac15482fd03ee026405680af0556007c13482751476260c30c8a3b090228e200fc09905fa02bc51e82ab0552025c51a8a3912ca02c404b8a35015e1f4c17e8a3912ca082c30c809903ee280c51b820910aa28f415582ad0552260c0ed838d05ee00d430c898303b628e40fb8a3d055a11c4024804b003e00e42d884c707c204541b081e8806b027c01f8687061e12cc52a84c707c204541b08034816328ec18280490ae6027c01f86b6815b16dc4fa80ad04d226dc51d40ad936e28ec3b68305009228d404f8a390ba600fc4b285730d0e1cac2c2863f0e7e209c08d4097815e1f4c105861905fa02641048a3d055a025c3a78a3b08e2260c12882f7147228f421b801f094610b201cca3905ee28ec3548a55119e2bb425985730071026617e81f7015e1f4c5018a370412215451c8787104e0e6450184bb146d018e00080a700c604ac09382fd087628ec04c8619147a09c41588a390f1a1e1c3c4874b035613e420f88cf0e7a0bda031c27100022154053809909b21ef451e865f1476029c03e8258800f074c3108007134d016e02d8062815708b462c8571018d01a651a83830159014e0648052803b118406d8658802f08540fa4013947a0bdc293818e8013055c00480b1003a0aa41558783147a0ab406a8013002e02ac0f580a703ba0a4451c830701be01a405a80d9147a0aac17e883b01da067417840d98026005c06a80b1003a28f451c80df055a0a8205ac26f12f607dc211874e80d328f41858628803b) (ReplayFast.packedGroup 6 0x3437080110dba28f43a581e705ee00541ee801701ee237c2d44017812a011c25b8281042201e41898258802b004c07b8595008e12dc140821103060f8411f401392ba09f404a81f30642011a008c78d0ed5003e003800d0dba18b2006c0050165001e0068a350002079c05387a9023e000c3bb8337041228f4007800712ba28e2003c00708c21ef428284d501220052003c001014e001430c8153000600040538009000a1ddc6678c9117aa0adc04e8345029a118c30c8a391aae001c16e842a800f000400480a7066e003451a81e70f52047c00180050eee0824009868d147228f405f800704c2019c6488ccf17aa0d1430c82b7013a05342318dab1b8237ac37a8e350a2206b46ab8325014a151c00889c504e2238a008c74b05f2003c0088dab147a14446678001001232440018bd5056e02743bb8345029a118c0d68325014a079c0068a350dea38d42a38005014e1ea408f8c59188e281419b88550a0a14641e284bd0976098402e8a3700561e0c0c986ad09960b241978072802305ac2c4827109f2023400889fb0d5a0b240398017004210ca00bc51104c2019c00889fb0d5a0b24039843307c2122c4a440139476232c00d400f826a2294146868d0035003600080a700120cdc1048a3d03ce257c00b8013003231140068e3500460ab400f850b0a5614b4007836503e6237c43e401f855a014c0f98871003d008e0008009003231140068e3507ba029c002861912be008c11a8a3c804728ec0a9868d0186001c03b40198002029c51e801303ce1ea408f89b90032000c00080a700121ddc19b8209147a005c00988550292079c3d4811f138a006c0118a3d0002029c4dc895f0012079c28284d509b61a3405f80c31472005437a83e10e960882011c00f0d1a02fc06186f507c208fa00dc6191476260c237843b0036187a00cca3908a60582006ca3d0002002400280a70c320064724895f11c609c400b82f703ce00344598a38801b007c4e288571472001c3a588ff001a10cc1f08084803f0aa415682ab0886266421683e1049e148c29280dd0305006651e8019116628e200cc0030002029c0048777002e001400c8d6f19222f5466780ab12be079c0118025085a093c2918525003e0aa4155844306ca009c4cc401f8006000400480a70eee32445ea8ccf0156001430c80191ade28f4288895f02a6007a013c0f70fad009651e801705ed007e6678001001232440018bd5056e02743bb8345029a118c0d681071b560fa40ad8005014e18646f58547000e007a011ca3d0a22333c00080091922000c5ea82b7013a1ddc1a2814d08c606b40838dab07d2056c00280a70c3220043fe8deb0a8e007e6e0804c8033260c21d828a802f257c00080a70c320cdc1048a3d000611343de86470a12142c26a860f0b2a0052009c2710531003600080090eee029c19b800300ee23cc07f878f0112022c0c98067042e086416a83bc800f28f451c874b000a257400080a70012186419b820903ce000c4008027139a0b7451d868d0356148429f88db00d6001c51e8a390e96273400080091002029c0028777004e186416e8a3b035601ac46d868d0a42257419b820903ce000c37a88350af223b40c18271033e0edc1dc81f300c6233c23080e510a21552003ca35000e0f740c180f700de23bc0cf81f2800f28e446d89cd0e9625742bc81c3037223fc23080e502221962002c0050002029c001800b0f7a136442a86af0eee04bc1038a34800b00040038a350d5e000c51e823d00260014158800d04e209b451d8995147a28e445980d70a46007a006c007002600140018001014e28d435784d9147a08f415889b9003207cc51e800100120ac451a81e7025a003400b401f947a21c42394019947a128c00f811d08e5005e0df899a800b004c0038a35000228f411e800903ce04b400680030d5e1364053835b00160ca41998335000a0cd41998013147a000400481e7000e28d409680a706b60f844e683c7002e16dc2d98a3703261c7c41e838504ea0bdc12780bf03ee26e40988386802f078419486af09b2002c00b800f0645005e4fb8074800b00140f085b3146a28f411e86af1372005a002c00504da09d451d805d08de261c0688756800b26e401181df00be017425e801f03e600144cd82eb0032235407b803d01de062c02d8030803f158436d801f0789008e51e8a350d5e1d3c01d8471003207cc1f786db003f233c44789208033266c17588d50545005e51e84d905ee266423982e10a2607f2009c2ad000e28d40008a3d047a000c35784d9025a029c00582f70bb20f840f0800f04b20c4c22a874f08e21964289851f0859003651a8069017a1bd2003c001014e001c005c2090e260cda003c0070006000400686af09b2029c096836b147a002c03681c1002e28e417d811900c207cc2d687ed074d001e0008009001a1abc26c80a7025a0dac51e823d0016079c00381e1001e0c8c00b8a3912de04640f985ad0c9219143f68013055a0b9405f86f511d1004e51e887d020627c4132400d801a004c000800b002e007c00c800d0026005c00181e10646000400580a70a5a1494294836b0a3a04f409f865905fa28e427c896f119e07cc1358171078a234430e861310b6243a00fc245147100660068013002e28f4000801910e207ca00cca3d0ffa229421685230a4a)) (q (ReplayFast.packedGroup 4 0x6e00f873d003500ae0d38a3c804f000405381d6804b213c103801a801b00042f78a3d000e069a005ca39147a000c005800d003a1b3a005ca3d0006002c012808f0195009600080a70c3225ec23f400b947a000c08b8023001600840234023902e0002010c093011e030200fc8cf112e0b9a00ec801147d006e3928a3e800f001c51f4019839e28fa00bc801147d005646d8a3e80270fd451f4011892628fa007c371147d003633e8a3e801719fc51f4009800600a2003ca1b10a9001609785d303a5000e51c800f001a28d4002895d147a001c0018001014e002430c800b03ce28bc0b7897b0dba1b84316850f003a1e3413882f7002204d43cf8881141216b2008c2f70e96107c21683e1049e1bd40c180f70025003e51e874b000a2574003800303e20004053861900160ab44018afb145e05bc0ac897b02d209c447f8a0b0dba1b840d589c5012a16cc00788dd11ae015420a8472801f00041568a3d100210cc1f080ff15f61d2c002895d000e000c0f880a70c32002c16e8949147606ac239800f08c20a1432c400f801e09c44e2841503e6148c0c0400f8a461612006ca3d0002029c30c8007001a1b743708011001e0b842ca8094801f003c003800d0d9a000405386190016005405b80c5040e143c03d40158002029c0048619000e) (q (ReplayFast.packedGroup 3 0x28f405381e7102e074c0eb812f0412232c0014007946a222c003400594760004005800704da002444581e7014e28d40eb8005041228f40078001040e000c17b800d110100260048a3c801700040058733000d002e51b8a3d0016000451b80170022029c3d5400b8042005400580471471005e00b8a3c8007000c01240138006004a00bc0030039005600180188023000c05c400f8006005a006c0030021002e001800e800f000c00381e70001001e51e8029001628dc51e8001001a00ac0038023004e1e740e58209147228bc13887870f1a005c3d9801b147a1d2c4ae885f12f604d429f80150226106423d846511dd) (ReplayFast.packedGroup 0 0xa00040098a38800300040038001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000008100a000000004000000085010000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000008100a000000004000000085010000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000008100a000000004000000085010000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 76, 84, 86, 91, 122, 157, 159, 168, 175, 215, 226, 229, 231, 235] 0x8a40080000000008100a000000004000000085010000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
