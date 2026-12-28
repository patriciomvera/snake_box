import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x13225c4a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101b1) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be36c6789f)) (.fork (leaf 0x11218d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x10c163) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1111a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1101ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15687c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10e1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea35469855)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1111f7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023846f8dd)) (.fork (leaf 0x11018f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xce18c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1558fa)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x10716d) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1f23646a899)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a835) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15787e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba35462895)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21642b855) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c69853)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422744681d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b5)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642a849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1857032aa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6704e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2544681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10817b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18bf102ae)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631461883)) (.fork (leaf 0x103163) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa25449815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b3)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1111c7)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1121ef)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2d459835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742681d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x112a23)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021f43a86d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62d459893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x104139) (leaf 0x2023846e8a1)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x184f022aa)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xba15426845)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1578fe)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c48821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x101163) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43b875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61bc3686b) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2cc53897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15587a)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1b235464859)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2981b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x188f0a2ac)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2981b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101bf)) (.fork (leaf 0xe619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xb614c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10d18f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10e1a1) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18c7112ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10f18d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19631c61883)) (.fork (leaf 0x107163) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43b839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10e1c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x10e1b1) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6e4c081f2871b2e341a68bef06910d361a68b8c87131f645c84387971609f412d438384b62e2a1b9c55917210dbe5c2861715821e821b5c2f705e207921afcb8702ba145c13d435d83fa1f443a1873a8687057425e434183fa1d0c3bb873a867f101c20181f4867b06ac5c3432790de21d45ce4323960e2e42190cb8300fe098c0794319929a252c0fb43158dba2e0a187c9fb13e62e72185c39d073e0792089c111022607d2181c55505df0e641cb81e485db0e1c1c181e485d72e0c22b807501dd0ba61c6838b03c90b9e1a9835903e90b96810903085030a0473b42e3850239d2170c2811ce50b7e1408e7085bb0a04737420d841a364a16dc20d1b210b5e1068d8e85ab08346c642cf841a362a10fc21f1b090ade10f8d828563087c6c042af843e35fa156c21f1af9088e1118d688557088c6b342a984463592153c2231ac50a961118d608547002c6ac42a184ce340a14fc2671a010a761338cfe8537099c67e4299829a338211dc23b19a10a5e11d8cce847b08f46614269847a330210eccb304d20874652429584d23282149cb8111b904fe5bd813e8523279c62889ea851f1ab442c428987260792143cb8d0a2a0a16169834485071c5c38c8b9c850339ac0008e6c84f7069c5c3427983f6261403a806c84e70cbc027833684832e143d38c150f4908e666c808119b5088e6ae81fd1abd087e6bc8d7b02c32e1c0b08b8e842f36546cb821183162e1a106cd87040236220a8cd491a8e34745ea8d1e81f703ec699400b8016350c699820b001608841338d4302a233cc6818d150016099c0a68d4302a235146958d2d1a3a347c6888d0104e633c2105cd0717a234220a8cd3319d22f14675400b84f205441338d05044233dc1208ce70476335c108820d042e087c111820b001640bc8168c668017002c63a420b8416320a111c2231919087e10f8c9a842f085c655420d841a32ea108c239199105461338221029a08ec11e8d191a3634246818cf319ea33ac6718cd1198609ec10e82111946329464f8c9302a2324213dccb30dda32ba13cc267044205346978d311a3a347c1378d151a0633d4139cce119b22ef466d426f9a3e34746838bcd1a1109a61348c8f03f23242134c2111925099e67c81ff19f508860a6824119c905361338269044208741088cb5196e32bc6518ca5193e324c0a68c9084d308f466242678476334a120c241047a08e466342418476335211eccbd000632fa11dcccb03f6333211cc20d044232e2106c217041a32a210bc21f042e326210fc223043e322a111c223047240b48158c648473002c639422384163202110c20d043a329a106c217041a325a10bc21f042e322210fc21f044240ac8148c628443002c638421f841631fa10ec20d04223252106c217041a321a10bc217043a40a48138c60843b002c6374217841631f2108c20d190a084410b90252046317210bc00b18d508461058c78841b08341089027204a317a108c00b18d9083663d820b96fe31da005cb7b18d100260048c13001508260048c110015081e0048c0f001508160048c0d0015080e0048c070015001e0048be9001500160028bad000d08060028bab000d07fe0028ba9000d000e0028ba7000d00060008ba5000507f60008ba3000507ee0008ba1000507e60008b9f000507de5c08b7d173107d65bf8b7b172d07ce5be8b81172907965bd8b7f172507865b4800a83bf2d9400541dd96c2002a0edcb5f001507665ab800a83af2d5400541d595ce002a0e9cae500150746519800a839f28c400541cb91da001a0e4c8e7000d071e44e8002838b226c001417f912a002a0bec771000d05ee3b7800682f31db400341778ed2001a0bac739000505ce341800682e31934001416f8c92000a0b6c645000d05ae320800682d318fc00341678c7a001a0b2c63b000d058e31c800682bf18dc00341578c66001a0aac605000505462fe8002829b17ec001414b800e17e40024149800e17dc0024139800e17d40024137800e17cc0024135800e17c40024133800e17bc0024131800617b4000412f800617ac000411f800617a4000411d8006179c000411b8006179400041098006178c00041078bb20022082c5d30011040e2d180088203167c00440ff8a6a002207ec481001103c623f800881d70bb400240e985d20012073c2e700090396172800481c70b8c00240e185b6001206bc2b100010356157800081a70aac00040d1854e0002064c2a50001031614e800881830a4c00440a982fe0012053c17d000902960bd8004814705e400240a182ee001204fc175000902760b98004813705c4002409982de001204bc16d0009025609b8000812704cc000408782620002041c12f000101c6054800480d7029c0024069814a0012033c0a300090196050800480c7027c0024061813a001202fc09b0009017604c800480b7025c002405980d6000202bc06900010156030800480a7017c002405180ba0012027c05b0009011e02c80048083015c002403d80aa0012016c053000900ae0288004805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13f22eec619006e2e0a250c34b03a207cc31384a086072e442c183028bb707ec32a864e8bb307ec32e864e8baf07ec039806c8a172e3c2c1850a8a4712b45558523171912be00084ae811b07ec056808d00d917562898b8a8ba707e425043ff83fa0ffa2e8c1fb012201b22e7c1fb00ea0dfc036413b83fa060c0ac813a801300245b643d983f60f62145c88b0515096e5c5826304b517365c88b1516010fee1fc8bf107f512e606181fb011e0dfc25c45c780ba01ac1fb45ad87fa2f0c1fb444b93ce30b44f742579716094c5ef82568413112c10485030b5a17522acc559172102ae0ff80aa8abb15745c845558aaa2e4225ec4bd171d16e600388988b6b000445245b3927a2e322d4c2090ba903ce0798b828b4b1b6c5c145a390a62e2a2d0c84f17150ace00082b28b3f000c323459d928e2e322cdc9451719165e0fe813a890f080c243459583f601b2076c0ed170503be0778b8281eb03d45c1402f83f200ba0d6c1ad170d12fe25f8b8e898f131c5c744c5898a2e3a261c4c3171d060610081808a73081429c41a983522e1a2c7c1fd0e750d1e1a38b8c8b1b1e945c245898f4e2e122c3c7a1170916061048b62869f0d3c5c64345868a2e322bdcb07172115e60048b6c8aeb2bfc5c8456b96122e422b0cb011721155e2ab8b908ab7095c5c5425984b22e2a2a9c25b171514f60fd864e89a321445c544cb909a2e2a154c0090bc10a7626584d1173508f65658481148102d615480b51aa2354c6a48d4702a208f405a8d511a8e1c3c6a4423d970604646998d371a4608f4105cd070d62342205ac53d053a34cc105829d1a66154c29e80b5047a3494685829b097608e414b826909fa0a5464e8bb1193d154e14e8d330a7a2e0c68f8d23016a08f2105cd1d1a46082c11e40b59a0e02d4684454d860e0c340f2454b93ca31344f544fd89fa32c214ec29d1a75139e2738ff48a93139c7f9453d853a34f211cc23919b912ee25d8cec8a6f3b7c1ad8ee08a6b383c4108e108a67383c4138e108a6339444458e4e8a5f38747078e1117cd14b676f894f1dc114a633d8091101914665c180ef179203b2289c6ad1099142e16984c68a130cdc5d783328a0f021c041827a8a0b2aec256448386f2111c1e043678196170c12e41af835e2e1a07bcb8301ee2ebc079434b8eee1dfc0f942a38aaa2e4214fc22108810a661a58b8c84df1e043c181f284cf1484241422383f2181a110c7511709087e4b6896903e5083620284011735053676f83671dc103ee4f48c5513c9002e2828507041a087c11d8d7704460a7c14c800b029a08841338d591a8e356c683826f01f634246838d491a8e336466d80d90d6e2e0a07dcce119ea03ec6848d490dc633aa07dcd0319e2340468b8d2b01f634fa14cc2991a220a8c0a88d26853f0a8c0a8829f1a5635040058d5a8a0f085c6d045059b4636ca155c2171b3d08ee1558505053a350411d829f1a5914166ab829d1a7634cc6aa8d4917ae351a14ec23b1a52349c137823d843a343211dc21d0532344a10ec29d0a0a141c11d823d09fa0872283c23919bd141625d8cee89fb13f4656862b195d13f65c68b87195e013465644f99cba001c72f44f79d32001474d44f19d4e244475444ed9ec20f847b144e9970a3f145668fc689cf3fc42408fee89c74044104901285434064004901a853f0a6468b82a1097608846794299853e138c11c829889c712ec67842179b2a085c5c587851b2d137e7468b8f05b23a2a26dc39b03e6240c4f244c197220eac1cd8afe897733a433d8cea897301dc03644b786f60ae41e041ab97222c1c58489810755069e5c381a7013206aa25ac1f703fe07d2259cb91162a1f2458344af85960c1c15944a392a2128a256caab18a62a92255c65f0fd9128e4aa81f689431a443068606893f1a3c34881f2893b3e942678fa6893329146228a46871f0ddc1b681f485130e3c144449380e2019c0f544858ab62e42241c2d309790846108877d1715120658b856b172111fe37f817308fb1c240fb447b90d62e1223cc5010a062e6a23bc6df170511c607988671709077608981f5006a03e20e8c905121607ca0bfc1d102fe07745ce4467816e02ec0f24463892a124c0f24453971a0f841a7444f92ba257c0fb41738dfe05cc37d4443938e272c0fb444183d62ee40f7443b898e2f6c2604433942a287c5ce44318f6a1eec5ce439b93060e6a217cb8b0eea1f7c427442991f207ca213c98111f2279a211c69b1306279a210cb8b11021f64429441f97b206b21a4c3491719106e6e58dda8433383c10c8e10882f306438243b196560ec2129c253171510465c381b117b60cf2206c5210695102e3ba83ff8e8a1cea1f8cfd9040a3f6a1f2ca0307c90fbe79684091e5d0fb61be855887d73c0c78a43e99eda080c7b743e39ff60f8a1f3c4890aa90f9647983a4840f081c80243e3840e400a1f0ca2f08ee2e321efc77b15550f6e35c86bf0e010f66347864e87af170c1e343d58ad2156a1e8c6a113d50f365c3851d0679081e7ff820720010f1e5018695144a0f1a1e5ca0307490f263f087df03e50f1e47e89e8874f25fc1d343b38df6309437e43b1966a2e721d5c7dd0fb607ca1d4c77b15550e9e4be81f2836306c45c343a58d2a28844f4439f97161dec42a425584aa2e2a128c25117150e762618bf10989) (ReplayFast.packedGroup 6 0x19ec33c83f68e630f8450e83fc8a4b149428b8aac8233352408c8d468e5f01245108b8c8e5b112421f416b8d4e1aac0f9415f82be05ac37e472b9676164c1fe470d8e161c345ce447f83ee189423f47298e0e19b4380403b806200ec01747278a2e13fa1ecc67307b11c965c581890e4709f41284721970e01245c3852102ba061c13d4719859a0aca38bc67907651c4e042806e8e231c4c3888b9c8df312f426282c9014e07d21b0c36103e905965c5827502c907066e281c11b8d1bd670788291c211bce6da84f684d33c3410ecf211e6d054610e815104d11bc677486ef9d7a3b4a376cdc50f62371a375c0f301de171c02081f48dd33e945488fa68dcf03cc02080ee88273cb42098f2e8dc73e1c7cc46e1905a07da36fce030dbb37946f6425584fa0952365c34b0d951b6e707882d1c21110e79684431e5d002656d80088db32b0455246cf8a4a2e1a365c73d0b1d1afe35f8b8e8d8f35246a386c3824604a40fa46c18b1e07ca35fc2d108751aee7928f3a80df01bc2ca46b99cf20af473d4165831209420abc16502ae1bf20b3c58702ce162235bc34b15491a8e7e785251fa11a6614e81f48d2f234445685b48d2320740fb468f84fe2e6a346cded1c051a2e520817914911a265c882618ad2155a05ecb8b04c209c42a940b9817202f40f2468795a22ac455642898b06164c2ba41918cf6023c37d412d8322064c144412b825a04ac5cd4685899630d42d14683915223142da46818ef21dd40f946118c22088a33fc1590b2d19f63ba83fe8ceb2e0c33087070629072e52381cb148119c645685b48cdf2184335c77b10b106ee0da81bb067d199e58a85608cbf151432f4665977e0efa20fcb87083e0cf2331c5690cbf12042b0465d8ef62aec557465585fa02f4321465385720aca328c2d10565193e04985548c9b124424781e48c9721f442e828e8c93032c236843e8c8f246c48e8a40887710ec5c745058ef61412322cb9116261582321c033031a00ba320c8d10b6918fe48789e48c7b0fbc79d45f3971e16440ad84bc8be32e0c09185ef80f603ca2f6cf851f2d0b7e7bd8f5905bd17ae7998f448bd33c2478e45e79dca3bea2f2c2971d9d178e75c8ece89f33ae476a44f189f213c22f0ce151c55177e70a8e308b970ddc6ff45c99bd237fa2cccde91c090b3e1678dda8a6336a46df4217842e36e227bcda91b71137e26f85f31e8d137e26f85f11e69137e26f85ef1e3d137e26f85ed1e15137e16e85eb1df90b7615785311dcd0abe14b84f71da10a5e26f8297055e0b7474044df89be3aea14bc599052e17a472145998a56179c716452b896a179470b44b586ee178c700437786ee17846f54377859e177c6ee42cf855a0b3c6e642ad842e0ab46dd4217854a085c6d5406d83f602dc03a806c86db0ddc4a9895b06da12d2205c1fd0fbe102a274cb5316a1139e5a988e289c72d7454a42db96ba1f020a3c52b028d05162cc81448467172c11941418b92050210ec21d05b509a610e8d3704d213a46a742a5843a0a942718d3887e30fc427345f58bea139a2fcc3f10bf118ee2fa85f88c733e8c7da46379f423ed231acfa31f6518ce7d08fb28c633e047c8462f9f023e3a316cf5105c518867948f408c3f3cac79f461d9e523cfa30dcf031e2d186676d8ef08c1f3b7477846099dba3bca303c2d71d890a0671b82808c0b38e414046039c1a3882300ce0b1c4117fe7068e228bfb378c6fa400b8016375216dcd370549087616d821d1a1d0b6e6858d248543402415042b7a00e0a82155d00920190a56803900c816b02d46e0400b816a002c6e1423b852a36b205ac5fd05560b6c15b80b5047635d22fec2951b6117ee14a8dae8543402c15042079ffa081a273cfed09cd17e67f584e68a933fa42a445f79fce15221f8cfc307e117d67e083f089fb3efc27e44ed9f7a13f225dcfb909750b8e7af82e285c33d7417043e99eb60fa42768f6687d30fa47b945f39e6217c678d85ef9e0e17b677c85eb9dc614c676684f789be3ada16bce8705ad0b5674282d485633a0c15844f19cfe0aba26fc2dd09e213dc73e84df1d1d13de27b8e9c89e313c475542819c960a02153ce47054d0a6e722829a89f3390414b42dd8bd20b7427c8e3f0a62394a27cc4f91cc117a671485e79c2617966fe85e39bce17866ec85df9b920b3e6db82ad842e369a152cd4d04d1085e2748217059e0ab46b78d4b0549085e10b8d9889d334d4271cd0b1a4108e664f823885cb327411c42a185ca0a84271901685430a8480f42e585ca13a4271901489d30a8480e43f187e23f5c2748fcc87e30fc47f044fd89fa3f542748fca89fb0fc47ef44bb89763f4c2748fc889770fc47ee42e385c613b47b542e387d23dda170c2e109da3da2170c3e91ee90b7e16f84ed1ec90b7e1f48f7085af0b5c16f84df1d2d0b7e27b8ea485af13c475942d585aa0b5c26f8e9485af13dc75142d589e23ac2158c2b105aa137c74942d589ee3a82158c4f11d5d0abe15782b109be3a42158c4f71d3d0abe2788eac85030a0415785311cb50abe27c8e68854f0b8c15385311cb10a9e27c8e6685370b8414d85311cad0a6e27c8e64852f0b7c14b85311ca90a5e27c8e62852b0a5416b80b51ae60ac214ac2171b3909a613482d5055e0a9c6b84269842e366a11cc29b097608e414b8269052a))) (q (ReplayFast.packedGroup 6 0x9b443c8b828df31be45c748a3802a228a458c13103a20af42da47cf8f9e1dec430828e900b12044024825890220923f8c27d0fe11e4e0c287928d2f23ec34b464192fa1902321c3010c8520fe5c1844906410c1e18388b08717123c1c542fb85f6122c3e045f592a60e3c4ad85f4906b3e947d3849d106919fe41f8b8a8ba3123433f4393819a0e4c2e846858d0a2e2a45ec2bd16fa22f23b0c7611b8d14c62fd8530919f222c4408552919b2e0c0888320919727f434a89ea8bdf17bc5c148c9921e24340f948c59626072a461c48b091a079245fcb9108c6155a45dcb13172122e62448b8e9163122c38c48ab9e9a0b82453c049005d2296132825f1735228e32687189143033c0f2489f817e03e244ecb850c1a1eda44dcb910b86121244cc26303d9225e2e1884681eb03d45e580ec818f11bc21f40c38186031c0f243758c5a18ba1b8ceb51d79065e1b88375173501360268b86828b05140cb405b80b6017c0f64895970601e407b4893921e243443e48919e6e223e3d38f4907d12236433886c910f2a247d348859b8a10c46e341c39b8a070c6e3406780ce01c40f6406380c601a40f6431597060c5460a847691071dec433885910fb1f5c3ea81f290f7266c4cf8a4090ef05ec0fb48758042007c363876f17051dae3b584ec90e3241c51089e48b032c7c2c0447b971611ec436c4d1187e1682435c907108d0dd676f83751dc1219645785b486e33b841b88ede90bf3b7c5fe8ee090b7116475a89f906520eda2f5c5eb05bd10a647f842890af2e442ab8c030ab9215651086fa90a728844fe89f08d3720bc0f9890d13c919de34d86570f8e19da428c74f15762902427c0e903e921366fc85351c063862425cb8f0a2e130c5f8881e82332e0c68f8118908f27bc61489e4908b24342da48438ad2157a41ccb8b017e1dc2417c97512f207ca33bc9790cee14f2299ce0f1c2214cc4178b9c87170e2c0c9c2b905e21c6208bc193001a0c040198838822b045408b829d022514be70f852f1bf2380a420cb8d05ea0a1a41fc2591796094241ec977143a152a41dcb8d05322fb41a44833970621cc41946518916194241cc1e508ce00ba41bc60d04451bd637a86db03ed20d626a8b9a90672e0c50186170b4920c64b5882d93fa279a199c33317d60cc2415c7a51f15204603f8810904f0aec0fa482596262012411cbeb077920865c785170979207e5c785170989204e26b8b8e8d6b1ad435981f28cff061433f481188b227e41de480d87f22fb41fb436387822eec1dd40e381c60d8c0fa480588ae01fc1de420384062e723ffc739000607d23fec9eb0522114a207c003081e07d23fdc15909791fe607280e90a111fde5c381ad176606ba31fc9e50c7e24341e447f584da07a23f9c86b10ce03b401a8b828fe32e2c44587d90d091fbe24987eb80fa0ef23f3cec9171a3ba4775852d1d6a178a332c379017e11a439644b786f60ae433284b688fb1c1c23e47e5970e0cfc0a981af037606dc10647038dfe307c38147df940627a23e6c1e9014207b219bc2bb066d1f2e08a81171735053e09e814f0b2d1f061bd82d10ca51efe07581f48f6f2e143a78abb0b0d18ae4838698809b01343158b8c8233054415281191a651ece3138610865b0cb45fa83348f5f0edc5ff83b88f5b0df43a6c56907711a6651086ad13c917d610081f681332e3c25e84c701321a62172c2e50be918b63a6862c85bf3de43a682de89770b9425d43e98e9a0fa22fdc6a30bf513c635c84f0852f1a8c35c8239052e3b52158c6b9056114ae35182390a5638c216ac6b905a9181e35c860684771a8c11d40b58d4602d2157c6a30d7208e415745e584721a8c35c85e48b971a8c11c85ca896b1a8c11c84b485bb08e435186b905ba3bea10bc2390d46085a3d4c2390d4614ac71542cf8d4608e416742ad8d4608e415642a58d4608e415241518d4608e40a843778d4608e41bb8e048bfb002c2fe463b85ca18ea1f8c2e507e117e617285f889fb0b9427e44ed85ca13b2318cf790c6118be7bc862e85c31d3417042e38e9a3d4c17147a79ef23df23d2cf791efd1e8e353898313c9061e0c1818703c91e865c1844d0dcd1e7e5c5825917a60e0a3cec3e1144228745c682d307e51e6e311848717350b6616c8b8e8f2b25c44b981f28f27145c0ac827a8f1b03940fa436d9dbe0db4770478b806603ba3c2ce0f045e384217fc359006a0cd217cc2f905fe07923becb910fb22cec2ba477385121f623b8cb8b04c6095a3b7cd490e1e351a134cf0507de09a23b6c2210e9e07c2210cb8b0fb22e2c2108881186a21323b5cfb11f2a3e623b4cfa50e723e9a3b3cb8b04ee02c42ad476584721a8c6da82ce8c470d541ab8b9a8c17188c30582228ec72e1c13a815d035d1d866e287b517091d7e29b8ee88e97081c2fb83e30e951d764078c3910191d6e56086b68eb302fc13185c304ad1d5e26c8b8e8eab0f8451083448ea32c4c3a4c8af1481002e3518da30e92002a351cd6b044235b2172cb8f0d462e1a11ccb8504721774172474d9eae11647aa474ba01e0a823a4c23b01691d1e35386730a791d0e02e805b01e51cfe28a84fe8e7b2e3c169873b8a2a12f2133c267171d1ce65488a8f03ed116e228845b17351cde0c4818b15491186230843e8e6b1164224844a881b2e34169840c8e67) (q (ReplayFast.packedGroup 6 0x36c06e80d9016208fc35783bf077a0af424082b908ce07f40ac87a50d9e145c2908b8d1442241c4af878315451e961e2827b035e01343d280a5013e2e1442881f08f4b256c02e81230f4a1c0a31fcb9112d621c45c682d30c8a26bc398863e935f26dc4a347cf90921e0c1cd85608d4702ec05b824f0c9a0df42c185690abd19be1f08a1d07e9192e1c0896b077d141e55c8aa482ff2e442c1837d0d45036e06d8b85048a092c3bd817f13722aec29183c50a0e0cfa0bfcb850d5e1574125817f1382036c12283c50a0e0cfa2aec8810f8619ba283c0a5013606ba1e2c02b00a210420bfcb850ef6036c0628103137a09141278abb0a0a148c5528b8d12220b4c1e28b850ef62aec552890d122218bc291850501b208fc1e4817f073607f43e0846682ff2e3416986630f9a05fc283833e878b2e442aa855d078a159c15489ae8a0f00ac14c417f80d6014c42740db937a2e1403580dd01b6036405d80b7048a093c11f824b0d5e05fc55d877b1102141c32684ad0a462a945c88b8d122223f43e788990ade0eb417f86ff0fc9141e4408abb0ef61db4283864a8dff11cc154464b895a148c5528b8d122223f416989c68a0f1f0c337417f970a2aec3bd86af047e03644de876d00d6037406d89b9138205fc488890711fa2e3416989c710c21f0c42c888082ff1abc5c289c1137208fc12780b7017603644de876d02fe2e1c32e8a21171a0b4c50b8a230a0e220455d877b0fb21f3c42c864b113221a42408a4703a62714263450797220c0c4c9417f8d5e02c405f877b138226e455d823f0eda091412789e513d20e042aa8aaf11021f643e7885903e2226424085690af6291c59a8b2b03a605fc37f804d0a0e270a4e3c1f1113212045208a47057a0cd417f82e7127a025c26449c5951a2e724e1c2fb08cd270628b8b86937b092c11f82450b26160c4db8b91080601ac06c84b3137a07d429f87cc937b00ac0288410937702940f849b9891a122c23349b78b061f645c8452f9d92217c765422f971e3fdc2c98ff8837f382429741bb837606fc106422b845e08ac0fa49b590563e724d9c903121207ca2eec5dd065d0ce622b83389363178c2f0c5e109e117762ee8b8480db02441bf806c935f188c1a74339806a0ce24d5c5e90bd5269e19f837d0785269613a8b8a8e3b35246a3871f0e3a2e72152c1f3105e16d208cc20b054a04624d1c21f089526863d38ed6933b0b9c1138622854b1dbc152499b8b822e2a4cbc87908d225124cacb8d058a11cc1a747ef86fa15a403e87ef080e2fac1dd4993971e193416987fa931f193409d498b844229024c4c40701120fea1c7cedf071e3b824c3c29b1c3238ba2facedf0bea3b824c2c37b03c925f605281f492f7223c7c3496782d621c24b1c269111d0a6e47d829a847323ec11c44f191f613c2153c8fb054d181647d8604850323ec14042af91f60aba2f2c8fb0bc90b7647d82dc92bf02fc475495d961a1c32429c69510a5256e0fa833f05760efa4acc695140627c24abc4810ad50b0616082b292ab116448383a508ae2e0a4a8c0bf1705253e40088070e0125365c5827504a1252e5c782d30a16027425e405987c21cc4030884e80af015c02c83f2929305844108b8680c30ff403083f2928f160c2c9857a928b111c1bc843e92871a4c431885892830e6404785d68dbb387429785350db924fe2408b1503d124f6409875703e91ee66e287b91b8d21de76f895b1dc11ffe3ab87fe8b13059c43b85888b53159c2d4436182d620f20a6cedf1dc205341b04939800a07da3ffc8130ffd24de03188948e772e3c39d851512630274263473b8e762e3a496cb8f02ba2082495c0970881246e487891a925323f44fc844a8fa31f443e981f2889f3b7c2278ee0924f2e34290804b068924965c181111129246648c858e923b0d2c5c2434386862e3a48dc6ab11b1137638a84dd155524660b08b87171e148425e43438a420d0a48bc3810ae9245655d8b8492272e1c13a818906bd19865c18661182a19d2480c8df172123ee71e826d1c7502d605a8db51b791c6e77b83811de91c563678b8e8d53120458983bc82eb1c5438d81f682e305c40ba81f28a7f120429f857a8b0b222c12e40eb81d6039c1df42c385860aca1a1cb8f0b0a0d0a352c6a50d5207ca47bcb8d009611bc1a248ef955a30dc55148ed8b8a062412e482d843e20b2475c6b107362792335c8810d2619aa474c69310b1239e5c5826308ce094a472c07f03d1174e08e85d28c5318a4313834891c72e2c13180bf04a51c1e3ca88648cc32e0c330870708ed2386245848d10f11c5e514871683df07bc5df81f091bf25ac35b48dd840211f246dcb8b01961c920dfc1b7037e0cfa46cc977143a27922e9c34b0ba5235e707822b1c2123561df8bbf0781234e2b785a890830f8442047a587c2287419f83fa8d73243448783aa8d6f2c4c26f460395761ada2ffc6030bfe383c7088e0717ce37e2351c5c108c61552318cb15148118be4878aa48c5b098c12e41d99482076452244df97221584620856a87d318b41f442e385c60fa2158c2e30c5d0a6e14d82b0816b02d46e943e98f4a18c216fc7a51f190b5e1f48f331e9508e616f86b904721a8c26f42d585aa1ae416b8ec691430b5476147a785aa3b021f4c3e90f4d0b867a782e090f30334450426d970a) (ReplayFast.packedGroup 6 0x4c4383460590ce19aa08bc011001e045a16ac60505a90a0614082d48c0f181430342ab8502181a103c20705550a5610382948c37197c30d4a1f8cbe3c4a367c65f1e2102d605a86ce854f38d415346919ba21a424cbc593171d11de23b8b8292830bcc4cb4059943a016246fca1f172111c613684708a27144c5c543ed87da2e42431c863171500c64b580308bbf177c5c745d38212174a420ca211081228e00888a29163237c5c84793825e22c232dc96d0cb502b6056894089bb245426e439d873a2e3a149c793170d04fe110813e82e30b64149415582aa05c250fc56905d215622fec07303d10236039808c800b35246a380050d8d0afe03987f485670afc15944f18bfa13c23f0c7e1119114ae11081e8853714ac14d48b7957222dc5204a1b943a27aa435ca1910d5285620d8598843b0874170473f9dd61cfa2d4c5c30b511ace35988c8893f14d470c447788fa127c23b49af85a626ba1fac07107e919a66a48d470cd21b1a047c475011d284e1108a4693e727cc50a89ee800b00140ba45139102144a508c2df1f3916a623482f30b5121de75a8b8d1d9614dc49f471b9dbe3b8443b871a941f1894381485f8ae60dca3f3c73f10be1f9a506ced313a1282e44086af017e132a0bfc17f043238623cdc379041a0fea3b9cb910b061dca02ec05d0f3528261bc820d07f9281e71982a693f33e9449e8fa690c71f0c43185a2882f104c23e841693db09bc55549db9b9e1a424eac353066d1ade35b8b9093a7158c2af440f881e2242047c399011d0fb62b483ec939b022c107465b8cb627324e8cee90e7d19a610081748bb719a42ed49cf80be01c440649cd8f8e1d1a1f9c2ff03e9023e04783f29397106c6f749b18836172209cc66d0271152625d83e38a920f8a2f3c9b10bcd27262f185f50bcd271e75f8ed2938b3ba439f8f0c88ff11fc39f49c3971a0b141a9834c93831e9400286f482ff37bc0bf453f90563f9429f417f9bf22134701817e937b3c8444849b99c5e0a6a3dfc3fd00c21efa29fcf9d1f5e13b429f49b785960aca4d7c06105cd1bc6378873e8e472e2c06587228ca33e9411f8fa68c870e5c32840af808a02bc321495f8d4a07cc4a9c627044512be25781e48b530e4422680bf087d117e135845f0b5124fe2f185e6925b02fc358887087b30eac1ec48fb945219e43804853919220c240dc81b03e519ae3ec866a903707e425047e584e2097c12c475f97161dec2d04729920e28844f646f19d962e3475a85370de115e627e853e88ff3b2c5c68ebf1da61d7a221ca2b0af1104e394847e881f3cb47978413081e110a3e7c65907b11ea64338b848273052409c847d0e0a306439447a59c1e08ac708477387220a8a130cb91070a09823b2c1ff03ed00c64838852805f00c401745e58bca179a38dc95303ed12be17784ae8bef17dc1f1423992c22874465420b8e36082c6eb82388e97375c10587648bcf1c6c2f342979bae082c47d82968a57082c6eb852a8c371c6c30d43eb8e360faa2f2c20b1bae17922e5c20b1bae172a25ac20b1bae12d210bc20b042d17f61058dd70f510b3e1058dd7059d0ab610582ac82a3082c0a8441b9bae106a1bbcdd704160dda117cdd70bf9002e6eb800b1bc637da103c22f040d0f8e11783e28e7f1c6c77f46cf9bae3782348cdd71bbd197e38d8f008c7f2a8442c4039882e1c02017c039005d155640d869085bb1a8442c42af9bae1c6c10582af0bce14bc16e453f845e17e43a5424b843237e211fc93d03fe1ce206cc48100fe1eba06bc23f049e02ec2aa80d701b2092c48882d3121e1f0423381fd07361dcc29f8083170a2aec3bd84bd0e7a148a29fc1fd0f4a0df42b4855e863b0c3c3fe424b97220c0c2c1824b05a612f42908b86849705645c3417f9c3637942e440df80fe24fa06cc0bb016e037c0bf807f08ae1f6406f824b049e035c2aa82f50e7e2e1428a82d301b202fc11f86af05f6119c29f8035064a0c740a7833f0c9621c422989e48a7f03b4433866a820b2aec3bd8aa481bf037c3bd8b8481bf2a9455d8b8481af02ec05b823f0c9a26e45c887cf017602dc3268b9101ae034406f89830fc21584322848100fe115c1dc40df81a2035406b8001017602dc3268b91137215541698245049e092c137892d11fa243c46483c90c7e115c17f853f020a037c1df83b9170a101c2408abb08161d1452385230d9d041647e80d501a22e44000890f079218fc22b82ff065e245426e80010792034406b853f0dfe01fc1dc81050cbe1f94325492d8c062e123e7c46703fa024c3d2807f127e21243e78aa490932aec5c247a59722243c486839b0792158403f893e8d9f0584351c93d097d18fe5c8896b0c8914fe2c9853f00fe1eba2aacb8d0aaa26e42828b848aab155455d8b848aab1abc05f824f048a2e342aa862b130626045c3826f1442241c4f480d9047e2a9431f8467171a1abc12780bf0aaa18ac4c0898304de241c17d8aa48c7f11740fe879303e6013411180370daa01fc07645df8b2224b22aacb910b0615541c0887081bb288448389e881b7177c14d40d9817e1a8c5c88b8701b208fc35780db070221c45c682d30a420dec23381fd0ee603744dc8093127e158442487e11192245455240dd82b212f206dc0bf0d462e4406d86af01ba2c4c31f40dd8d462e441258245170e)))) (q (q (ReplayFast.packedGroup 6 0x24c649884bc94df1dec5c248e584c615a44724a6d8ad21f320bcc17b02f20902535c7dd0e8d29a61af81af005a1be2533cb8f05a61cea161c2b5058529961bb89b887f30f8450c83f894c71e140734a618b822e2c5c286ad084111462288b9a94bf1b9c19f4a5d83ca01dc1dd4a5b92d6232a413c459067e0eec1e0807d104d295e20182c50e6129365ce8a8d0a1518c63a78630946718ac3c087830735252e032894a944f0aec4d34a1b97e60d1a095c12b0f961c0a4d1cb910b0619342ac496d94ae23224afc07d00ce0f0a453c8c91345208e0c388a68777208c1dd494b80e2208c4a546dd9bda382436e47df91fa1f7a4a5c07100ca0eea481c695143523a60f9816b0c210b461bd82d10b59221e2038089022202aa3fbc1d112bd185608d86148ecf11a424fc2d300c10dde08c85fb1b7a276c6f78377093e036a35acb8f05a2122c2ef467d95762a9232ac4b5146514e61b2853883832e441cd856081cf37146e38b870382039a321c7d90ae916061c083790895106e19f836285370d2c55742919716098c3b3424b852227bc48186b482ff27ec2c040db823217ec6de89db09ee106c0bf8de5096a0a6c12580da8c7f13f45138fac81730bd405c462d97222c4c2b045a784fa0d9a2aec6ad0ab908262b78208895f22043ec83d8817302e4458415f8322173a05cc0b91706057c2e086a1095d14261a987f6895f2e0c433877b10d9057e0af8489171d117e1f5861c82bf02e45c1877b0d42219c0af888113fa18b442c889313d1057e5c7815f0c0902e605c8489171d02e63168881017216fc2e086ad01f6203c34287d51191045e28083570a1102e605c8489171d02e635680b9022e1ab428e86550b52108431f411781f614743bd8b8f14a6160c321873d02c22434487887d0a2619f452688c9034a07ec08b84ae8617169c22f40b3889a0c2c059422586a60d64112480f9102203a42bc2c706a60d42407c7d70d09055e0ab823e8d1f09c434742bf90ce0afc5c14225845208923fbc2c5069d18fe5c88b8f14a60c0a305c7a50bc117663da87f68b13162452340b9817222c224acb911626137a1ecc86711d1039e0dc81f481c3039c07043b580860d221d1cabb1481051e0a3813e8243048409381f4836f13542678b9a81c3038425f41b5836e06d45cd41e78146079a10dc21b0c4506360fa82e700860d420c2c18d03090c7604e80a70fed08a6116822903e90c4e6d186f285472e3c2c1894a848b221c7d240b9874602e45c182450d26170443388810ef61342122c31d171e12242c182a282bf12243b9415782ae057c2c64181836a060205cc31301a2125412280b906120e442df84690e5905f630581f282ef05dc0be880e862709142df831d076909161228489171d091612282f50c5909161228489171d0916122896f063a0c4c1518583171d0c4e189824512da222c35685c101f61a143ea88c8848b09142448b8e848b0bd4316831314b60bd444586ad057a14744f580fb08b22aec487890d10ae290443e87450d0a18fc0f98189048a19cc2ec84ff064a0f6252dc2f50c5a0c4c44585c10d5a1a1407d87d50fae232252ccb8f0b061cf2189c31309122e3a37dc04d10750c4e17a83130d5a18b407d896f063a1bec4b689690d02170428987d511911bee1518583171d18b651083e10a3a2e3c52c828686270c4c2448b8e8aff15fc37f4557809a012c37d431385ea1dec18943d984da219c077431387b2296c2ab86ad0a3a03ec52e8513031218b427f892d062620ea52ec7d50fae23222abc6ad0b8203ec28987d50fae23221dac3b50746155a52dc3d914420f841438b8e87b31dec024804b009a1ab418e851d11022e3c52c86fb0ce6160c1ec83030b8203ec28987d5119129665c78049008628842c182d307b2252c22982ef00b1117e281845e8de714c4379869094af1d14520431d863a12245c74a4d83122932529cb8f0b060f6218ec6ad063a1704210431d94a60af45898abb14920c7252ac04306b220ea18ecb130d5a25ac3bd82f50a3a1f64440842116160a3c5c7818916562cd442e82d30a1613fc54483130639294e5298b830c0906160c281e494a71ab42d484208cab012432a4a518d5a037242fce19054d1d0640e84aa8ac7158c42f46158ea61d0436045a59706185438485a490c71a4c4314a4f80ce07d2526c4670c59292e299898694873bb430d498b8bc214d42784915922a29022e5c4f10b96262a51fc52d1d6926de08c83a51a3d262e29a85e0889f26444c6898a860b0c144db414d829a07fc2274a3d971a3b2c29b8a0c94771bd400187a4854319b440b4207840e0a82222c44508c128de138862c946b19cc37d4a3381b614d2170cf3705c1031e1be8688816702cc0634a3191423b5a231c463095d250e611881690af12045898856856f12045898556852b0a5415b43d586fa0f52426c84d137109861308c09128528be6048556945b054427b4a2b9dda1b3a4a1c38507a912ee2b4807f03d90fc63e1894287c73e247cc8fb109da0fc410382a107c612ec7d68a279f0617b2017c02f03c905fe6f28ded0b3205fa512cf271e75267616c843a88872d0c22144f19bca12d42f0824b09e1264e50e86ad13d508964ce82250c45263e7d287ff1f4d1c1e59d8b0a87b3004c0078992825f04bc08483d88cd7004c4c7465f823a) (q (ReplayFast.packedGroup 6 0x1be40d741eb971a008401181ea84b31f6412c4a5388ae0362463cb8f0a42294a454c8c711520a92566ce071c392b2601e87be8ab32e442c1837d0ab129de47e8a76804b2e34169858300ae0092563cb9106fa268a012c4910c9a00a40128344850f2e3424688c30a9a009414340d99626036248bc37d122d1a0634084ae8ecb1ee43b24ac586fa15a41dd41eb88d207aa561c90f0381223e75a888f1d7a28f41344abd849e2af45c780d7170618145c24abf9222241c49346578cae10b2449c1051126035255ecb8f1722160c32c4ab98fb215ea469c48100fe0ee23fbc04d0ca9022e04587f688ab11544694ab781f627f4487821f13d50ea655d83a887bf2aec1ef46fb92d62ada0b9c1ff02e60b9c37d4ab793fa27aa421c58310850f9e1f38b90956b08845224ab38e2a14741ef40c7818e2e42329c2cb0ca52ac62498702955305740268a8906be2a8a176c2ed170d277643382dc8b3b27745c2416382c6167216ec77b05b92a7646489e495372e1c0ac82ed8a4209ea0c9c2ed03251ec63d88b84929719ac41342c785ce0b1c14c48159102220a306cabb170902ae5c28abb0c1a205203ec06700fa252c05540a594ca07c404d80a503612a5e03f85690fd52a26026871504f52a0e5248c31148929de4f48c5913cd07ae5c682f303d503563bd83d88053035401481e494d70cfc1dd4293809a0a4a023c047066929a6091807b01d9240e4bb890294cb027c04b81b0813b029c04e81b093bb185c2c3499d920e2a223e5c90f0445045608a84cd09a61f2a35ac07b150518e62cd899c8a0f23f428343e38c720f8a0c2cb87171e057428b86b501160614534442982d610a44f443e78b060f9a38cc0bb00661c620d8cb87035e2edc0d847c397161f0c4ee4a558ef62a92517ca2f121a2ab2517c34b1555282e33c8a1d11021ab438049dd97161dec28947658dda1d9407349d79302260c1cd834b0c5d26be2db857e934b08443bd8b87134a0e0a4acc1f311a20a924a8c15303e916265c2874f157625441a5858891e72884479895892fb07dc2aa8829097525c603f8a6c8c5b0df42b0451b972225c4316450d8a1a146c5cd495d94be0ef2493cb8d08ea0b4c49349518e9e2aec0e549439706098c079483f92a220fa38bc2510e2d23a61bc8a848e2f222c38b48879716098c1c1486d80fe07a406f85690ad521165c88a2f0909208e2408b0a902b2e1434085868ee72e4424485bf0ee5203e1cd8b908be72e3c16985f28ea71d4c53b47f7803e00641c0833f1019177617a85dc8b2702d46d1823a832b2e141088194875f2e3c2c98b4c85830ebc16046cb817e2a7232ac42911d1036e32a80da81670bcc059437784de1fda08fc11f0d950b3e16783768e3300444114707859e2992372c9770e0d14262848b8c822f0bd408b4689901e2e2a2b1c563172119ae52a8b8c84c309845c843d587aa2e4232cc3d517210fc644083f08c871c5456f452b972215ec62d8560888701ec4434437873202dc389442d930629aa201c94310290eb64368b8a862b2224221400f801e19aa120c981108908d603e83ba8413007400c80e683c3008c00f80e683ab0aec20188d482df00dc077403d869e00f41a240cf84ca0822066c64317210256358890f121a033c5c78095019a241c5c6843713be10f44888689075a29ac29540cf97161dec0b740cd921a243c35880cf046a243404a89df019a2e3c4708abb15560d2c53540cf97161dec0b740cd819a033c0ea864d171d07564ef82350cb2277c4eb8235017e2e0c04a86b1062a2a5c5c7842d0dca137c0f0849303aa2a6c577853d11921d1412046598aea1ae2212c4251719124e588895c885b1ac421689df13ba025411a84df170e124c54d8715120e2e344888aef0e8e23241ff82d3100e155c1a244938aea1ae2212c9af05a60d3a11acb91046a2e2c06780cd0c9a2e3a15bcb1b163e2e7211ac6b10ef6243c486823502dd0a2638a8aaa846b220405f8b830d6224344878882812b02545c586b1121e24343bd816e83d70b9c182416f971621b443e886714162e0a04ac719056e21e414481fd019a2e1c0c380bf170602540fe8b830cae232204ac0950cb2232204ac095012607f45c38081086e277c21288c902de198c1de83b903d207ac24980e504ca08d41a68bb70a4e06ec0d84719920e2e321a6c1af151625f2144cb87056e21e40fe89df171e056448388c9171a05bc5c7828904cd0c165c6834d176e0d3a15bc437084a0c1438c843d086e033c06680bf1706196415b8b8e8e33241c5c64305860a02044ef80d1077212044838b8f171a0e2c26f43058e320ae41824719920e2e3215bc2b70c9a22c215bc9110e320af455d82b712d914ae43c81fd11910eb615c871885830af41d6852b14810ad615a82c08af33eac7f18578954f0af41dc4aa180ce077254fc1890b8a238439347eb85720ee23a9c30917191b2e3a986ca883b15b420e87ea953b098c4764a9985720c1a54ac569070a0ee2431c86317152a2e0d7802d04f52a263568a87944203ea542c07d1507101c1de4a8195762e1253fcb8d0a42012c50d892694fb1d3c58a81ca8efb2e444bb877c94f70e044b588d494f3115c01a895a836707940c38049036529de5c68469050d1b663bd86d894eb25e44354a73890215a42bd4a71971a0f842298bb70699) (ReplayFast.packedGroup 6 0x46608c85308ba704642fd415182a214c22d3caa9170d10e645481f2815704240554185812206121f8c94d17150f465558b908327005c0c942cf9366256206dc2cf01b50dce3ed861486130c244ed436795b22e2a045c97701150d2658988d285ef0bdc38c411f8262047a15fc861057d03d607a8b82862725cc3e7410d911619ec086870485230dcc5c8428591fa280c1cd844a84ef2e341798284815b17fc05640b3940e0a02056cad50501023656088fd154902265c285930112002c0598df10bfe0aac3038e271c4a1b7404680ad1722181414841d1921609da056c31305221dec349888107b21f543eb81d104ee220c5c3800104c6169c0568186862734cc0a883128523347c08c8312811b389c1a48e271c4a023448382910626054408c89b71a66347c36b882c811b37e47038e1d011a0544189434997220c4c08c8d1f14421ab425787750ef2136c1cd842d0da20f42046c8d70f0a389c71282631a66267435680dd01620df422c807f0ad202340ee42dd82a217ea148c77b062604641f88d1e8337115c15d87ae8167379405982ab0aba389a059c0b304c637940448aff1316157416e80b115fa26940cd8b870522170c4838da30de604644db8d1f097211644fe837d152e061a0cdcb911b461bcc08c8d1f0872066a16ecd3302a20c4a13bc6270ba5066e6f287c9162a2aec3db874f0d9a184c3f68a7d0aa902ce6f28b8b1c4a0aac57f83130232347c44088628113022471282ab0b26002c2ff8df11bca1f0c5c240898112368c4938b8d0112368c11d80b50016274c05980890aba2e12059cde51be217fc30386dd0de6046468f87f115ae02d46f28df104c62e340cd8e071bf209dc059882d1709066e05a8de51be21b7444081191a3e2b3c1318b8d1c3a1e1446b82e7170a2e1c16e804b04fa1f543eb88c90dee0bcc237836703360d2256bcb910c0a2e12493cd3302a21bcc11d80b51be62bfc30386dd1bca15745c248f79bf214d4566482d9102046468f8acf04c60b743ea87d711921bdc10a84ba8167170c1b380b303062e1a37bc1191a3e098c37b837d08ae01fc56b8569011b0aec1dc40899b4608ec05a800b171a274c71382ab15fe262c2ff86f31be205446f28d3315fa2e3441681191a3e02245c3819b030605446998291171a249c21a88f7011a0b2c0f24927959e0544699804b03062e1410881191a3e249c25c81e5160227a436a87b696030b2c3aa482d82a234cc1788b870972061a37bc0fb105a1bdc2e94aff801637cc2ff465386f6194a57ece27055602c44c5827704b52be65c5888110c5274e17b800d170a368c11d89d3016a002c17b800d0bfe37c45c38de50e321f0a4e9c2ab1c4a1c645c3498b9bf2002c30085ff0a6a37946f8428780ae0a1a2b9c57313a512d625a898a88bb3b2476987e681e72e0c22e80f295e7115c58a83b9057a2142220c0a908812bbe022827a95d70de40ea489b90de16e22d9c8b91161058e0b185b2866311e419848139f4a3e9c54788130eca2e123f3ca3d0fce274239fcb910722226a2f1c56906e62984244855e8a3f274439f852f0bc50aa628f82a895d317844e0c2090f722702573c4570fd50d0e5c782cd06852b965c88569158d22365c5877b11191f3e3ee87ce87ef2c544224085810a0fda570cb8b10fa144a56fc2fd0b7e13fa3c5cb8300fe115c131878a95bb12242e08842911b2e2c350888c94b322e452c4ad98b8a238a39ecb8f11861cf2555cb3b075615d24edc5c50cc9270e38a804d12760a124cdc6af157a132a09bc137026604d40eb81d30ffe2a4a421c37d1085236e22c844701b901c67658b8d0a6e1862032c07100ca0efa3ccc457152d02266d18088850b2e34234828481131bcc08c8d1d011210e45c8879917091fc637981191a3a022421c8b91170a1e664338b870eb31d645c546cb84fa1b2a392c7991715066e0cd8db50e491e662e288da8e4b371451a44398de6046468e808908722e1c5c2886710711af63cc8789154910e65c280890de6046468e86bd0842170c2158439086a1c9411d8db51b7a276c6e381e10f321e243f889df15491fc655289070d7215d44cb8b3b0fe22aaa493c907124e2e3a3f8cb8f0e2a1092392c0890de6046468e86bd170a1c942e2842081132e1437981511a66046468e8867171602c456c8b8d08ea266c5c886bd04762e1c6da87f1009636f44ed8dc70f321e2404480e713861bcc0a88d33170e046468e8867171602c4136872517c60e1a4e1caa51222270a044c1191a3a05440448d3295b31bcc08c8d1d0dae241c1d2499b8476266c4ed8db51b79266e37981191a3a1af436b81511a6609b46e28dc7170e2e14433899b0f321e245c580ad01620e1c0cc8187033603745c6847505962a944888344803b00745134ad78232347422b807f02a234cc058897103b9266e433899b0e4b1bcc08c8d1d02a234cc4338b8b01621c945c34ad58dba281a4a6c18712990dce2428c0b06e5183e51087a28847280c211460986f208d619f823503e913de17a866a8607005c0088b91091e0c0a176c7bf098d0456304860f0a5e3b5a089c11909ed04460ae82ec821f044c08a82c9087502260888089021d106e011801d083528d66de89da8d4b1a9451a81f295a708341b14acf82321a5468f495780fe07b425d89568b2b01d42ca46f99516))) (q (ReplayFast.packedGroup 6 0x96a0cbc4e71716166c2e18f430b5616dc5c783190922123c2338489171a241c55d8737017a19f43bb877f1d923edc7c1837d07de3c147ca8b2d1c4e1a5c13e8d3310c2185405988f7140e28fc1f5807f032e3d0c5c689070796347c3e18624832f3ad422b8ac513421d3420282bd032e28ac31c469789ce2e2c18c8b8f171a241c55d87370922123c23382630aa518e630f83750c662c04103892309da3ebc4da88ab0d763c64167c179059d18964268a1b0c3e0dd43198b01040e248c2768faf136a22ac35d8f1902f21a5a2cdcb8f0b061962262c20d08b60efa18cc31906fa131403f8af2898b210c5c744a3886e24f2193c0b1070d0c6619e8b8e82db2e3c35f84c502b2119a0b4cb8d103e0584150831903ee189431c4163971a2aec3a781630b362b6c0b684a302d20c9c3d54b2f88b61ad2141c28303ed2cb66d1823a9653368c08c4b279f6e13b20b3c8c902cd215e22b885696471a543ef417d81f61a9c0be4af38a862bca53ec23f098517c62f886fc911321fc4448b9c8fe30d2c32a47b39f061b8a3d3c6ab0f651d2e4fc812710690c5656d831482fb0d2c33e41798d4e1fc20b3c16b02f901565c2887302f2059c02a43718e960dc43d3452d948629f41b8c52d06e110664648602882b105420c8b9a963f0af43a64b0f86ea2c3a204c40913592c263198b089637248c1034b179b46054229fc9a10c3a28ac1ba86bb0c6622ac29f4b0f8d762c3a581cf87160528fe7648b8d0c3228fc37b4b0f8c6622ac584c63b136a081c7d7882a960f0dd44558b058c6626d431d8faf052a20ae27685f685af3cdc16b45ed8bda3eb216fc2df1f3d18d64158634960720ac7cf46219e4e3cf2300cf250c4117ee2fd86008bff17ec2ff400b801617fa117c22f0bfd18ee7f1863a8bf33f8c2fc45f79fc617da580cfe50c752a0e7f285f892473f942fb41cf93ca073c4f342ed85da2e3a42bc49915051a8e4cb86a28aab15545c840ab823a02aa03ec05b00c601f20c2cbc7030906e60dc8b868f07288449146e58f921b92088c111170d1a7642b8b8688df0bcc23741938022064a1b9c13106e5194e34e878283d707ac5c645998a621662178c2f10ca50bde00682f694ff29fc50d4531823214c2389c71303c92bfe1f5861e95fb1ab444086848407091454b820310691a5e417869703e50d0e5c7864d06860792541ca83148d2b6622b895a8bdf171c2f747838ef220da3c0c7830f02070250cc56d173520761228a9705062072176c1f505920bb249cca190bc10d7e026835e8437086c17346ed8dda1ee449c463d9e3218f256bc3e108d203ea175c38b05d6262a56ac9d112c5251623482f3128918f631e87a71e49276e78c83ef0c391e9e3a589db0f4d2b3e4e888ab0e961aea01dc03b14d5286e7648b8d1462286a162c911107507ae16281ea8abb2e142ae462d870218b21cac391072a137a546cebf1da61f9a2f2ca3f0bc929a675a893e92f7274450f865084ef2e34290827684d309a44bd414b804600841c74135826604d438d41498292052c38d4a1f8032006c1c74a1b945628fc32449399272039a4d5cf0507de26aa40ecfa51f4e09143b48a8d0e210a8640e82a0941729a45c1492f858607d2491cb8d07c2286c3aa400583c200123dec92f12762ab2091c1231415139e5c2855c82e3074c0e489330c8605c42738ae28c9f2e146d186ed143d1556327800e8a3f01340b081ac8957147c78640558aaa12aa023c055008d1b3e491893b0d9d06e610081b90f7912ae25581f6954f27443d34a839506120455346cf9dc21b3a372cb150dc929fe518857c8c933af43244a0d93962852367cec91419192638c86ce8b5b0bf42238648896312c42d64475971a0b4c23a8a7e93df389c55e8e2491e3116422489ee8c8323c432046df9bf21f2436f457d8a6e28aa10cc219130d15c62be857117351d3603f874c95971e0455246f39d7a1bca087c10f171d1c9e0c4872695573afc27c4aa99116220412843e385be3e741f144c3971e12fc60484c2930b0564454c37f1309079e05481e690af14844544255971602c412a43f789020fda333c6671721156e5c5838317c6156a237c521009611bc42b4641915a19020c7c18f170d2a5e7d28a8d1f4d127e2c1849e8e371c6c29b8b8c94fb290c4ed861a943f28b44d84a198eca26c2367ca2b0d9e276e2978ed293a70a645fb83468db3098c5c286d9171526e64cf8f04936f2e2c13a80b704b5262e17b81e492f31a5450189e892b32e341aa8465069d2536457816a922714240fa402d970e06243b1802d122516765c28acb0b391a4610881ac823304643488db50225249e15e8ab4921728544c386cd11a708643f648a9970e012c13e81a691430ef4373878c9107368c11d48639a661dbc10b48619b460542416cda30b91023e2c182d3011d0cf65c8858307d900fe0dd81af067a054c01f833e8fe328644bc89e48fdb37e44d847cf971e05741ce415182a21a446da8a2c8f87368c29840ad845e02b2059c5fb0c2a17fc47b80b282e705cc5c646cf9dde1b3a3d3ceef143d186e777861a8e973bb450f41159142045238cc8a11db11bde3d381148de71e9c76c42a79c360a9a366ce1b1371164e2c98df08017164c00540b5816a37c230ac0b51be517ee05a800a8b331d2c2cc45c98e961722298c74b1bdd) (q (ReplayFast.packedGroup 6 0x25ac1f78f191e863c147ca8f8309ce389c5c58df9016623dc5038a3f07d618741ba806501621ac40b68d3301ba135c54887650cd2172c3838ebf08ba28c431e83ce80cb000c5c88b8515762c543a78a4707460e5c0e3898306962e344838aaf03a62e3c2928203095a12cc0eb896b057a072c19584e704a213ec272817b171e000c5c88b15170a1d3c1d182bd072e0ebc0e3898306962aec5c684ad0702139c1958a4703961f245c58907155e074c29284b303ae098c4a3805512d6019422c8a210f4e10a4360811f02c220044a4816906862a2454582d9047e07fc0b14065920e0d2c51087a70d820584400880706862a2403284430be105ee45e845711820cbc13984e3006e0cfc2c6864b02f601ec49e8a9287ef0fe40b143cf9e1a22ac79089b5112218dc7c38f991f6217e410385f709fa17b42f585e90c8e0db453443af80062e445c28397162a1d3c1d181c709ce2e2c05f89df1306180c2e2826304ad0e661a584ac872f000c5c88b1509bd0ce61ac833886cb1f4c30143638eee275a1a1c7150df10cae2738b8b031606245c2800317222e3c3a78b15157619f4256862f121a2e343e882d30382251c48c4319857a1d3c58a83a285d7187458742cf9e42289411bc2e105622c12101cb8f02a613641ce41df8bee081a0dbcdc51b8e070c07381bd0829000e0018b84836708341dd419780fe257207fca210d2a104a071c87f0b71038629380fe8007038c46380e1171e139c5c58003091e153c23387708007065c070800309ce2e2c32d85c101c62e3c2c1826702c21f2458c8341119206ca0cbc19701c62e3c2c1826702c2000c32d80e10f922c642738b8b068223240db81890cfe06943a9884110a2253407d41b78006196c0718b8f0b06099c0b080e10f920d044648b19036721444578602832f139c5c5800301c225ac496877081c72e34001865b120e038458c84e717161d3c55d80e30b821d2430140e389ce2e2c00180e112d624b43b840e189ce2e2c0708399072e038c463898a81c703845c68391000625bc510890709ce2e2c3a78b251576038c2e0874902f9038e2738b8b125a1dc2070c0030cb62e3c2c184e717161d3c5928abb032e17040718749093221441a5860308320af42568523122207f43e28b8d0cd6163c451816101c2262a0cbc4e717160c0c2aa84670ee1038e16c82d3171a241c301896910c9038625184c280072e3c2738b8b0632124424784670006153c3b84003971e0c6424884e717160384001827500da1c841a1400389ce2e2c5c7858306fa05e4070852106322aec3a78491091e119c00184a903be2e3c18c84a909ce2e2c2c1837d02f20384169852109122aec3a78491091e119c24083f70e7e16dc0cb80e309ce2e3c18c84891716124424784670e9e03842c1837d02f212a4240873f07ee16dc0cb8521157606ec0db81bb080a100429084e717160df426687570d1e06cc03a8856836f0cfc0218691154a244433540e386c60af452284d50eae133c071818700ea0eea071c0bd036e116c23286b5127a038c021834683bf291c42884d50eae133c15e81df08020cfc3478043135e06ec0d441df86c6150413182568007000c42882bd06fa0caa0cbc2d315760df42c18b8b120e12b439b877f0eee02f40ef85210376083434884cd032d077e1b182bd148a0b3c0db846507f9065e021833e82f316ac2b284848007139c5c58b8f06321244247846709122aec070852105a6130c0cb80bd02a605843a78fb71f060df478285831f2a2cb47138481163a0fdc39f85b70b56080c445827d046e06940ce8d3310c2185405988f7140e077c3f18b8f01c2148416984c304060df4445858302c20d94101888b171e038429082d30986058415083190912241c55d84ad0eee1dfc51084e71c4e2cb46da8b8b04fa34cc430861511ee281c059819d1b8a0df41fb82370b06120439f8f430b5616dc248848f08ce065c05e81531f4a3edc7c183ef1e0a3e54106833f0a72000c17586f707d60ebc0bc843912fa100a1d7cf190c3a0dd43198b01040e248c2768faf136a22ac35d8649109a272c6d18a2c86cb1ccc3f4881683bf01c41f5836506c61ccc15e875d148a106c3e387c511921064477811d03be074c3218ae309d20f3c1d7441b8fd2205a1e7c9a905490d967658f431f4a0b4c29083ef080e083419f838f06ca14e41a383e1079e0bac78c853e8657115c3a642eb9d6a2c8c19582ea84072e3c2738b8b06321244247846709122aec070852105a6130c0cb82630aa5065e0a9818b0e6e061c0d184ad122210dc173840c81ff09fc37f40e1971e0c6455d874f09ce2e2c248848f08ce0df45c689070a4a1cdc05e859b0b6e16ac2a081970632166c2a084e7171616ac2db8b8f0922123c2338b8d120e2aec39b80bd0a4a1d3c1be85830c4a12a410182750ec62a2c07f80a715a60af40708a4503ea135459742038fc6080a0cbc1cb10a20af420d836315a619a40dd849d0ec6065a101cb8f0632189425384a909122e344838687164223bc56d8b1d0e3a139c5c5859b0b5616dc248848f08ce2aec39b80bd0a4a28841be8583032e127440e8203041a21fc40c889b0e66205c2ec87b50a3e1bf2312c4e706322e3c3128fa509122e344838687164223bc56d8b1d0e3a065a312cb8f171a241c55d8b8b0e6e1244247846704ea) (ReplayFast.packedGroup 6 0x3e545c78b9105a61484179805d012a2aec7c1867d155a1ddc4e189d715762e44552877711de3edc2238aeb07de3c1423482f31c4e34742e98b871652185436e8a071e322e0c26f848111d20634100801b13f20aa47658305146215f41ad815b1e1a1bc430b8a03062e247c3d788b3115a0e4a154ca210d0e2b6c558405d888e2bac4a28b8b08d20aa4179852105a6062417d80cf11c22a7c1f188790a02053c504820d0f3606342bb805c82c72e34764816283732e445c18b8d07ca3ad434a8f430ede34cc78c8f95171e34747db890101ba241c4388f0512c627dc502860f13023c3410d816902ae0a1c56d8ad1102614cc0dc42db970628f43f383e505b5106e3a283a2848b1da43368244861b1dfc44e42a984fe162c154417b82f62e443e4417b82f62e1202ac3ef1e323c1437b83eb0c3a3b247ca8b8f1d7a192402a8ed3059e3e947d386e9030a13641b68ad482f72e445c18873162a199c3a7817b13061d042c442ed85e611a43b3818c807f00fc5c3429b91560b8c7c1829a85bf0a8c176407b970e100420281bb00f50b3e78c83ef0d75083e5c1876f041d0a1e78c89aa84072e444bb8b3b0ae904d632889f9026a1e142f3418591560b8c7c180b282b718741674133931e04cc10140b39f0e0b7c0c2863b1f2a02ca045cb8f0b220f9447e83c7050e022a048c5311c05022e5c78591171a0b4c39d85151406112c4bc858101160f843ce82ed012200f42c8830d0a9a056c39e4417971e0b4c29084be88273e947d384a509b21efa201c27f0afd087678c83ef04390fe61f78a24841714cc10542e190521b82105cf0d1e42188417082e30bd20b5c10542459f4a3e9c54b82450dd22a3c444841687ef37946d18df90b922e1457484f08727020423b420f9a3a34cc41641cd872602440e6820e87c71f945c543cf91ea280c5108695011a27c21e6c709141d09a61348064875f0134329426984d23e62163cb8d058e07d210ac59104ea057410a89cc855b1ae42ba41199bca368c08c8ded170a166415683ae877f22940f7412f92fe04ba1d7c9870f0a379448589870db61bb21b1c9d104d10236560836301190e5e3ec851286571a541954365943a2c8a1aec9d10fce052c0a4876509e10d0e433877b07590a9e6f282a6865f0df411a42a7942a0a9a195ca03084e23f4211875a860f018c0fa42eb89e221da11bcf191e1a18f411b42db9d6a13e2157cd1d10c62e0a105c20b07c5025604a8944854f217c46982a685432a3478642379e4208da14dcf8705be061431d82950ed617da10dcf89043501967d7806484e7124c1d881aa847f0de42e285ac84373e5431b8f991f6217e4103863f0bed080e6f288130ed226c436d85e083ef0f9475a41d7951a27442f0813502921bd20e3c5710bc506e67648b8d0bca0aba0c2c6371f2906064bb886a82af3af478c89db0c7a0fbc56e8f2106ea22ac0ab41379f5e04da02acf05147e01520bdcb91130217320b6cb8f1f2a20d45844157936a22440ab416995760a6a0abcfaf1f0e04de7cc806480ab286c1f5805481673e641038fb1105501ee34783cc80eb19cc01c40658c6a15e202acf1907de0baa016c07b080e0efa001c02d00062e444b586b6805b000c5c88b15170a1d3c1d182bd1576291c5c780b30a421f2426f84b3132e0b4c0b48457005a244417f8ac3157e27643bb835d02c2201c4008157097d00b60018b91162a2e143a783a3005a137c0e38abb039605a445e88c109c60b6c22b84e7171602cc17b8b8f0f9214ac16984b3132e0e0415e8a47130601941a584f5091a138424585dd1186098c02a8aaf0b1a1edc197846700ea17bc0e9813710de06e453c416991fa2e3c0018b91162a00b45c2874f0746137c0e384e717160194279848d0916098c233825682cf188c10d818080cb2e441b2806482c728c429640b380062e443e48b8d005a2e1405984f3120e019633e877f00c902ce0018b91170a1f245c68b8f005a139c5c589070cce260c4c08603091a122c131846704ad01965c88b150cfa1ddc0e0402d80062e4458a8b850e9e0e8c1cb81c713060d2c5c78abb0396291c2738b8b0f92251c016888b04ea0194169852104ce2464263816102ce2a4415081f680cb139c7138da30476000c5c88b8515762c543a78a4707460e5c0e383af13060d2c0e587c900aa347c08c8615171600b413a88f7140e09f469980b31bf22e3c4a3896b12ee0fbc78c8f431e0a3e547c18b8d1d9228fc48383eb0a4a36d430e820306ea115c03286b102da037426b8a910eca1b1c38385cb14363afc22e86bb079d01960018b91170a2aec58a874f148e0e8c1cb81c713060d2c5c68907171e149410184e71716072c3e4826300aa0af403f8a5f14f500b62738b8b170a1d3c0018b91162a2aec52381cb07460e5c0e3898306961f241318b8f128e01544bb8381057a00b4169852104ce2464263893102b207044eb84d703f20c1c23381e500ea115c375402d80062e445c28abb162a1d3c52384b303ae2e3c3e4894707460e5c0e3898306960e0419584e717162e3448384ad0a4a2abc10181d300ca05743e785df005a169c0c2834315220b6419f823f03fe0fda032c39700062e441d78977170a2aec58a874f148e2e3c5c689070a4a080c1d181c713060d2c6da8ec91b4608ec0e587c900aa347c08c8615128e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e44302405d842a37e2003c007170900be5c38b8f02a60c741ce400797222e3c003802f171612e45c18695170e09f423a8abb157e074443887370c1e14944c0839b0696180c1d581fd07fe0bec0b08aef03c900be5c38b8f000e11d45c88725157612b410887770efe02545c58b87000e09f406582510b7a16c42368b8f08ea111c1bc84b91312241c5758525007e0fec25b810b170e09ec0d3815903ea0be40174007800e2e1202ac1f71d95001e7c18b911c4e34742e98b87165218540bd8de50dba281c0568d3317061dbc08c811517163e545c7808b171a3b240b18a3100aa022c5c68b9100ba2e2c5c185c5157607442568777012a2e2c02e8e271a3a174c594861502f6379436e8a071a662e0c3b78119015a045404581631d922e3478c8f0507de29fc30e82cf05620de42e28abb172212b43bb8fb70b7a16c45c78695085628841e7890713ae3ad4477868713e2137c75e8adb13ee281458682a9092622245ce86cf0072001c786867b043a0fec200816c80ab3d0c1f2869514423ad41e68a5b1d7a01547828ed31f6e03740e8887113ee28144c0898307360eac1a58156812b1e5435b408b9202022c7a18b911c4e34742e98b290c2a05ec6f286dd140e02b46998b830ede046408a8f191e0a0fbc1f5861d012a2e0c045815c812b3b2c53f82cf01663d0c5c38b8f0a4201745c5818905ea16bc2dd866b013a0252059cfb7030a0cac447409d9706280c5c385210cd60b4c4ac8b2311fa29c42c0835706360c5c46a8405067e06ec34781530361022e480817b171601742e28abb08d20bcc2de85b1170e2e3c29082d31c4e34742e98b290c2a379436e8a07015a34cc5c1876f0232045478c8f951e0a0fbc223837907d61874575808b0d2a2aec5c889070f7a12b447782a90eee275c26f408b9d9609dc4ac866b060a29fc02687a506ae0d6c16782b101163c34378847f11fa0c5c2f0873711aa083c2028407067e37e43478153013a29940b3408b97061a541f78fb71e323c8410e89b5016618dc16b863b0bd2081c2fb84ed1f5e033c32888770e12184c2cf8a030b4a23f435e405d970a3e0c0dc8f8300ba3d0c7138d1d0ba636d4594861502f6379436e8a07015a34cc5c1876f0232045478c8f9512023c140b2805d1e86389c68e85d3165218540bd8de50dba281c0568d3317061dbc08c81151e322e4478283ef07d6187409a805d1e86389c68e85d3170e2ca430a817b1bca1b7450380ad1a662e0c3b78119022a3c141f58f1907de18741ba8b8f0a420b4c34a8b8b1f2a2e447db82f502ba3b2c3358a7f059e22ac4da809514061f7c47e83c7011629c42c08ebf05b60c7c4b187271f0e104c09b4135826a3b2c53f82cf0536258c378847f01160caa0b2c3ef07d618746d1816500ba05745c141659d9629fc16781cd1f2a01747a18f051a3a2e1c713817b0ba636d45948de51a662e0c3b781190c2a1b745038ecb14fe0b3c45589b5015a04541f58f1907de18741ba8b8b04ae099412f8b8f0a420b4c7db818905ea0594128895907ee09fc75f82db106a09a20e6c29b160e258c40981cc8373240402e8f431c4e34742e98b871b6a2ca430a817b1bca1b745038d3317061dbc08c80ad022a058c5c88b8d07ca3ad44ed83751d923af4769869514420f345188b8b1f2a3c1450d82cf115626d40eb8fb703723c145c183e51d6a3af4769869514420f3468e85d3170e2ca430a86dd140e28c47a18f95171e3edc06e81d1120e23ac4fb8a050fb61ddc0ab41b982ca368c6fc835d0371075e78c829b160e25ec4b141578e8a163c0ab818904ea0d7c404880310a9055e6fc820f03ae3c341228156839b13c423f41699b4637946da8b87096a0fdc10a86ec826b2e0c02e815c812b3e547828d1d170e389c0bd85d3165237946998b830ede046430a86dd140e3b2c53f82cf115626d451880ad022a0fac78c83ef0c3a0dd45c58b8f1d6a1bc44b18f0d0436055c14389f9026a085404a408b85ea2e1c5c785210cd60b4c5c1808b078e37e4284820f0c1505765c8869510e203740e88a21120e26044c189f7140a05a449d8adb15a21c0c385827280bb01745c2415b84ae2e2c2c8815d04ea07341f840cf97061dbc6998e271b6a34744098da3096902566fc820e80bb24045c186951c4e34742e98b290c2a05ec6f286dd140e02b4699876f0232045478c8f9517223c141f783eb0c3a01745c68ec9144228c40ad8b8f170e05ec7138d1d0ba636d459486151bca1b7450380ad1a662e0c3b78119022a3c141f58f1907de187402e8a1b059e2e2c7c182b1088e06241f180cf05fa3b245c683790d2a3e5455d81d1012a2e0c5108695171e2e1c28b844715d606241e680cf05f60bf41bc8b9111c22a7c43c850103fa05640a785d10736212c26f8481046a2a2c445827f0272083439c892711a9025612b825115521184136827f027220d404a816507ed02565c181d11722111c1f78f051e322a347868f21043a26d40328f991f0e0b5c2f482011302260c1cd891d06e61d141b780948403137c47984811d6a23a44e4415b9f6e2aec483867d155a0f3c343877715b63ad44eb83cd1d7a137c4f88b0d1622124c4fb870311121b3c09c87691f0608da04ac71b14d101760bd8e271a3a174c5c38b290c2a379436e8a07015a34cc5c1876f0232045478283eb0d2a) (q (ReplayFast.packedGroup 6 0x1dbc6998b170c2a368c0b385ff140e0b540388b85000e170c34a89fd0cc22e3c7c1837d07de3c647658f430a6e3e5408c81691462271c0bc8aa707d20b3c10581e302c6263c43b83d7093d022e78282371c4e281c16a807108be0dd404588ab0d7629fc51587071342371475a81bb07ae0ff2045cb83007e1a543b78d331f2a34744da82170c6e22440d38f21040e271449181d71f4a3e9c40986e9151e1c1c23e89c70dde022c27842379102224a067cb8515762e0c34a865b164a1d3c06741659706001c0a785c30d2a059453a887112ea02cc5c241e39f2a0fbc0b78f8305c6078a0b2c14f1f060fbc78c8b83000e170c01f869501ba27f47828a031d6a2814510890711b60df46da82af1e86080468e85d30ede34cc58b86150bfe3e542b481d5150a039c0b28607170a368c55d850511de1ef47138adb0e06281c383881d0dee192422f82cf04370dd445581e2829f2e0c5c58693029e2e1210bca110c6e069c10389230f6607aa107c0430f0503564408b8313fa1a5406a87d50fae2adc46488a7075e1e0a105cf210416188400d801f115627e40f1c9b50c6a078c0eb8b1a84173c8431088ab136a18dc0d382071246075c0f586e9081e1b8a100c031171e001c244833c81b7036c25a8ebf052d07de1cb8b8a83d73ec459341e39f5e2a0a0ebcfaf164d07367c48f98837f3afc38c41b99f6e15220d3cfb71601064e7db863a830b3edc172417b87d618020bcca430c3905be521861e82db186c30f41678a6206fa0b2c9cb037d058e4e88f0e82bb09b413185a082b705bc5c141578d2620520a7c343171504be0bc8b908197122433e40c395fa2e2a022c9d3171900c65c180c3008a2e34018869510e2260432b80b3170900c60618b87008a2e34223800717062be42e1855d171e210c247849110f2095c0f18b85063200c454a40c3808a2e1c5c680c3025e14145c240c3808a2e0c5c6815d1a3a174c01f8d3317061dbc58b86151b6a1f0c0df81571c4e281c0658de50186058c7648a31000e2e2c0a78f19008a2e1c7db8b8d1f2a2e3c2b483ef088e210c30e848f092221e4483815b1bf20fdc5c28da3151a2aec1b88695006228841e78f0511d22bac256868711de1cdc75a80e70eee2b6c55489d7027227c42fa8a0513ee24fc105415d8d2a288448388710f4626040598b84825f05745c18181088e001c2b483851716170c01f867914522cec5c78843091e124443c89070d2a25dc18a868713e22e1450281d1157619f447787370eee2aa438b88fb07b624cc386812f054a26b44df82bd078105760188b8282af2e342828b84829f01145c18b8d000e053c5c685051709053e5c585c30d2a288448388710f4626040598b848187281c0568a3e808b001c1be8b8f000e05745c1814f018619dc5c68045120e2884003889712ea02cc5c240c3829e01145c6890714422e0c34a8007171e160c32c8d1d0ba600fc6998b830ede2c5c30a87c3037e17fc2ae8e27140e0b5451f8f8307de3c647db8ec9171a001c2e180c311b61f7c7a18f051d6a0fac30e837502ae2134003837d1b6a2e1c5c1803f0ede34cc5c78d1d03aa08540738da30e0d053e0038b8f0ad2059c5c18695171a2884483804502ca001c2e1814e82cf0df44224165800e15a468e85d3007e34cc5c1876f162e18546da82170f8606fc7db8ec9171a17fc5c78f190b060df41f7873f0cb23e0c7a180c311b61f7c78281d5150a3ad40738607054e28fc1f5861d06ea055c0658b85020a389a061c5c301f501165c1869517160d0c5c2403f800e00fc0618b8f170e011423a40c3970622345c2404584fa2b7425c8843091e12440c380c3170a1414128403f971e00fc23a8b86807f00fc0038a61120e2e0c5c280450cfa1dfc3bb839b1442225a0aec569108900fe003837d171e00fc00385691089055e78c8f051f2a2e3c53f8ebd059e3b4c45589b50c6e2c04103892309da3ebc7d88fa51f4e1ba47cc84d906da0d8a09aca0314ed00fe01f8b8f170e04d423a814f970a2e0c0038a7510d625d41a58907157622342e08aa4826f1a7c41b4135970a001c5c185c317161a841a140458a0a2e2a01fc00706fa2e3c2c1856917062e1c23a8b851576241c44685590b5616dc13e84b9091e2b1c0c38525008a00fc258827a82232e3c23a8b86808f2e3c4988424800f011c003877c821710541db40cf970a2e0c439874910f619d42c440cb9a3a34cc08c409d84ea0442023c0471722001c4b286b6812b2e14439830c808f011c5c1800717221a5446c8977123624341e84047813a2e1455d800717222e2c04a8b8f170e09f40238b8d095a08443bf87770e460e9c2d885bd09be0f4424088d1120a1e4c292803f0905011e5c58b8717222cec4bb84df0aea12043ee847505e625dc5c3846f009609f455d8447095a02cc108864111a21a742088793008e1822059cabb0731027604a823f171502565c18007143a2e444bb8695167615d435c8b8515762e1c5c58737012a1f743ed856b09022e3c04e8b87012a2e345c58b8f0b8a25144708b8d032614841798379128207ac335814f0469027620c88ef023a10e45c6852105e62e0c1bc81eb0cd6270c11a88dd0e0502565c280070cf228a45c181d117222cec4bb81ab07a2120446887930812120a045c8331d69015653f80550c91001e5c28b83000e) (ReplayFast.packedGroup 6 0x123c2338257170d068e5c782d31222243455d820115e22bec6208997098e12f40b083ff119205ac2ed842d0ffa1ffc4cc8a488223000c472822108ae2c7c1d140d5800e000c5788afb188230dc0d1804704222e1c4638777041e001c13180d50222094c2a18c37000e000c131836b03f617f41a582210ea103565c78b870a422cec463800704c608041698afb132e035410c854f0b5616dc133843b05460b9c0d2892d08ce19ac49741a58aa602f40d2829906a2259c4aa846500020a744c580730dd508665c78521118e001c131825311ce24b424782c30cd60a8c0fa41a38cc6115c003807f04c61d3416083bc822302dc1b540478ef62e3c023891115ba0412023c201171e2cec1698c41132e068c2e0854f020a14141ef890d121e1c5408882a3097a011c173816107c2220414c83ff0435068e003800304c62e3c59d82d3132e086428283df0e2a08e44cb8b3b15f6080410782190a0a2af4003800304c62e3c1698af1166a2cac62083e1110208dc14786ad10ba27ac22b823f07be1c5455d8abd000e2e3c10281d3170e0bdc0d1864d0a8a284c15f41a38cd62e3c1698959000e098c2af8573054612f42b382c70d1e068c12e423f861e075403f8a6d0dd508e621280470922123c2a287cd00e6262c5c3421b809a1a9210ccadd171d083e00385c305e61992105c4490e9908065c28007000601e459d8c41132e0df44e780c30ad222620f5c07f04d615bc0f641df94fe14bc515413588be04d20ebc6a3148d000e0018b86839b271c0e2c537138906e616c804482d317dc0b481ea834f1c4414140e1945603820c7c15b0daa0e920c2c9611325033e7a1861914fe05ec35d8375019d06060018b8682f31ac441e40e1809227141fc80e082df2e442b4884482db3c641f789bc829f1ac4543414b80fe2b4c2b684c4800b34cc6d18a2d0c9e34cc4d88005105905260a58149029e24e20b4cf830dc5024675a809082cf261c4e081648017164c0054165941a058e10c87ed0d99053e0a58a1f0f4904d635d80e08233244433540cf8c6622ac06740e186ea22ac03b40cf936a069c0eb8923040d024655584aa80ef26d431a807681173b2415040778326075c0ef4055954e271404883f9043501261f7816c80630af44b64007971e001c0188b8315ba22345c2403f831e06240fb4031819e022c5c1803103022e1c003897716761a5446c86b91046244448182390092053c3728b8d171e14842c1837d05a6100c3358959104e054c20b80a909a6028c26683be80632e1c5c780070b0601240a7803101c20b4c290837d02ca00fc2ae805507c2295c3988163093e101420081f50546054c012841704ae13344524055811600fc5c180cf0cae1a5458a87c9170a2aec439874f0c621d042c481c51302279201fc165170e2e3c00385830092053c01880e105a614841be808b1706210c01f83e114ae1cc40b18025093e101420081f5170a054c302841704ae1334452403f80923e0c0678f43170600fc34a808b0df63c141f78f1902ca3b2c01885371a3a174c3b78d33162e18546f286dd0bfe2c8c75a86070c32117c1ba8db51f2a2e146d186051c4e046450386ef00aa2714167821d1e4226d44488637026a01dc143881305d505965c180cf01161a544388981130602cc5c24049819e022c5c18695000e153c2a185510092240c0c0823911b224445c38b8d171e148433582a3104d058e290820e80ef0fbc78c86951e861bec5918f051d6a015437782cf138a22ac79089b51122075c371816480932e3c01882d3000e0e2c04585510a86153c2a380cf17061a545c38521118e10ec1518163170a0124488836b106219f40fd8077069629ac4c080430f06211a024c52105a62e0c3358ac900920f841a986fb046905960c28fab0372081a024c52105a62e0c3358453081a0cfc37d804914b9058e04580cf17061a544388981130602cc5c2414f970622345c24135839a07ac0c2829503723e0c2f640d58d2a0c4c42940cf8116001c0678a61171e122442140cf800e2e3c06785c300620e2c06a84911281035600380cf0b86210c5c740cf81162e0c5c58605170902560c5867d170902461f78afe8117022c0038b8f0b060f52045c00701162e3c244833c811734742e98b83007e1dbc6998b170c2a368c0b38b85000e053c2e18695011604d475a82391e0a28740b28ecb04022e3c5c385211b6a3d0c29b80cf1c4e281c4d08a2b01aa22ac1fc89c50dde046438385350cee02540f089870d36024409887c51bf2180c1a08215100624440b986ec81ab001c2b481651d96080429b814f0b862e0c01f8695011604d475a8d1d0ba61dbc6998b170c2a17fc6d181670c0e18645c28abb04723c1450e8679171e2e1c2908f431f2a160c1f7837d07da3e0c11b89b51c4e281c4d08a2b02de0fa431b81a7040e248c0eb8fa51f4e1ba454784a909ae1d5c23e82350e0219ac44589110e6e2a2a067c2371709022e5c7814f1f060804169800706fa0fbc2c18f1902ca3b2c6da8b870b863d0c2d585b70a6e34742e98b83007e1dbc6998b170c2a17fc5c28da302ce022c68e85d3170600fc3b78d33162e18546d18167170a001c0a78b8f04020b4c1f78f1902ca3b2c5c385210b861a547a1853713fa198406a8e27140e033c08c816902c628c44e38ace82c734742e98b83007e))) (q (ReplayFast.packedGroup 6 0x2160018de500160a047138105170901d62c988610dba281c7138105170901865c38b3b000a2e3401c804711620fbc78289111e863b2c78c80071f2a310403f8075000a2e345c78521132e2cec169806113f2010c5f9834680eb04d429b84571456268475a83110772198c0ba8b8480db00ac07c4039800a2e341798c41000e02145c58881170e000c036899716760de40028b8d08d22e3c1698521007a0c1439580e90072018403a80470baa1e0403f848103cd024678c817b059e0ac41f78135115604cc07f81cd02d902165c3800516762e3c5c6852108d20b4c4cb83790e5601840428997167600145c68379000e006c0118039014602a4001826303dd02161798075860a00f4427406d84da0e7c5c2404b80be0fd2017c2f7067e0bc44548085131500160028075000e00bc5c2890702ea011c62085610902241c225845900fe267c15d87ae800b038c03a8007000600bc5c2890702ea24b45c382631882047c03f8663000a37e4405827500da096c4d281e9030e0884000858f12cd001600380e3000601fc59d83ef023e389c03a89071e8637946d1823b016a2e140178263008e3c647ca8c41000a001c071807f04c6012c00c801b0275012e03a8907008e012c4b5844b133e137a025cdb500ea265c59d804701c600bc5c38b851b46047c51089070c1e001c0018de5047602d43d28acd0bfe389c50382d504fa0fbc7a18f191f2a3c1404881e1146a1a344c3811508be012c07585e11362044c68f8847130202ca048c9971676038c5c3811f000e12e41318b8f067e0b440c38386800b34cc3078a2102a21b74056868d140e05a4331844b0e6a211c3738db51a3e1e944778561000a261c4cf89b90bc204543d781bf08be0af40ef80eb059e24d4455824105c603fc3ad809102d905d64c181699302180a09dc45703b9029e225884701e5012e5c781530a42012c20b80a7035103ae50d82cf1156022c075411f970a00bc2824111816a1b745668a63146903ae0b682e301fd01de16b80fe80eb038c003800304c62e1405f802f02222cec55d84ad134a37e47828f1907de14147138de51b4608ec05a8997170e0de422481d50422047c69981510dba281c0568b8f1b6a28b402e811508be1ddc3bf8f8300fe011c7ca8c4104a61e7c2d885bd04e201d46e28dc70eca06ec3c38805039501d64d88077000e038c0018263170a00bc0888505157612b4108879f11162e1c1bc8449023e1ddc3bf807f017e011c59a8b2b1882241c1cd81c10d0e198c3418b110f9a25740b584190e1a01d203bca3b0bc206fc0ef82cf056207041bc84810d521f34200820d106a143c03b813b01d501760b381650d1a0174073413b85a60bb208fc007017e09f44434111970a00bc0238c410c8a146c4b980b281ff284431b819302d2081a07ac4570576075406c862c81d7022c10e4039971e1d9c4a88416805f2e1c071800701d602fc2e28a21089201fc13181890b0a241c0178b85008e3104471877b095e1974356828f10d2217441f815b15a20ec438f894f0e0600e42058627126619cc1bb81c107361e4c06c40eb800e038c03f8b85170e2aec483860f144200bc5c7895505f603ac05b80bb08ce24b435888c303fa04ec0ac8aed1302136c42584a104420d2c3138223148e072c3818037152203d2075cb8f008e240417d8955000e038c0018b85170e145c03f8abb120e183c01782631882063c07584810cc618b44c0834b021e07f408f874507fe290452381cb02c2200415e80ff005a23543c581e50dce1a8c1e985ce81d725543d782bd057603ac5108907108e0744576841b073503d60ba80f4821f07cc0b5895281d71f34057c6e7126e07d2017c0e3005e06245c3402f8222038c00380b1170a098c4cb80af0b7616bc27784f3170e00bc03f827d021e03dc0cb8886815f02bc08880e3000e02c45c28263008e2e3c4cb8901170e01fc28b8255005e18ac5288a33095e0e0422c88cd01d502be00380e3171e2e1c25c80af11850446003811101c5069642388f101dd03ae37380eb03e9068e0038b8f125a119c1218981130607f45c282930fe103ae5c782c901d6131a0cbc8810d5a28840038c4107b21de43ba839b09b6092c3688746821f043c0034171971e145c24687fa82231b2c5c340e3970a310406140d58bf617fc29a8de50169011e06a8047120e2e3206ac0e3000e03540238b8d170e1d642828b8481c703540038c4101c602fc5c588810d5e1a145c240e381aa2984578839505fa001c226843f08d611845c784890ae62e1c41c8517007e1ab456f8b8508f228dc21040d5800e011c5c68afb0d3228844f286b101aa29843b88b8681ab2bec0238b8d14422794358800700061a645c58263108e112c22c837d170e1dc42a180d51676001c0018047171a183c57d8699144227943588b85170e1dc42a188ef15a2112c5788b35165627ec187867d0c062aec34188af0cbe1d24524868b124205c43c88787053e1e3c0d3859f05c2038a06ac971032d011e5c28c4101860df406a81a5000e000c1008b8f05a6265c33e8abb043603540d2800715e204441078003040219f455d828903461514023821905cd068e10082a305ce068a10dc2890a1612fc023854505ce026c4954219814611020d2cadd171d011e5c7800715e203540888047041e098c0d1854f0922) (q (ReplayFast.packedGroup 6 0x188c5c78577104103f65c8856b10da249c52940f585a62e3a004c0070b8a17045c880fd00fe00241c080f481fb170448040f59b8e37140de81c30b5e16ec0a582bd09f613cc5c7820903c20cfc5c2826308ae1f041dd81a312b60ca411e80f900d21db2004c8fd089637146e38b850f7628044fa8a21000a137c586888511120022078c46711521c4a037cde500dd005600a88e681d3022456e8b8e8113001c04480cd01d600cc5c6890701d2116422540eb8006113c47240e98112001c001826312e200cc5c68907144203ec34a8007029e000c1318569097601fc19080690dce289c0fa40cd95762e12044c08915762e12044cb87000e01fc2b48b8d08ae022405d892d07020eec3a680e9171d022600384570006098c4b8807f097615a478280cd1c4e37940198b8d120e3b2412b88830b560df403e8ae707761d347c1838f030e040c07180e50aa60e1c0fa888b04ea34cc01a8df907961a541d280f902723ad44fb86c9144206945028127131e022447d8db50d1e2e1478c88610222081433e83ef0d1a281c7ca8777155a275c0678adb149503a600380030ad2098c5638af50581038e1de86e700ce1e32066cb8d0a0a2e12059c7d9161500ce5c2803301521dec00385a9171a241c33e40a9800e1d645c3406f938a05240e6405b800e1d645c34033800e000c13180bf0066016c1c28569089212ec03f8971107e082c03488a080b72e1c1c8800704c602fc476827f04e206242e182fd0616111402d85b30ae5016e23c850d09fe22e2019c2fd000e000c4728221170e1d645c2886700661dec2ce40338b86001c05f83850e5a000c03f8263097611242b488ed04fe09c402d80070616170c05f83850e5a01fc131844911da09c415d80330a020c9444f80fd038e2e3a02dc3c3020603c423c87f90067001c001826312e215a41c28759017e170c0548035006607d402d806f0c0a22fa054c00300fe11241318333113e014c18340a5972200bc066409b81362e4204fc6b10d5a156a04dc02f1571025e4b5892880f72e443ec802f12d615d2016cb8703f202dc23382b908c62e444548189012e240428e818905960ae417a845700fe2354573802d03aa0cfc2b7818d00860ce4239850100f5025e23382b9000601641318b8500fe1f342b7856d00ea0184165809b012e2e1a04dc00304c601fc05240978a3a1ac422b82f504e209fc31180970a3a0474084811b022e1dfc3fb81ac812f2e6c04b8a2112b1025e1068b9b08ca121c314812a810b012c131807f027a07c403a80590312165c3e686b1170a0bd408e8109023614742b78061035e06b413f804d044a02143bf8654810b1dfc3e584e1006e0cca03ac09b012e07ba030c09f1375016601e8b8b0006098c03f8a6d005e1f34240856b00b21f6c30689d71709016624083228097000c003404794de057201ec03d170622043ec87a9051e1dec5c2403d8fb2000c03f802f14e61f6444086ad0f9a00e613682630b4500be620800501862e12002c00700fe2e3c59d802f01ae01840028b8d05a631044cb8b870a42220401c803d07022bb44b58981130609bc14784570cd603d423885c7170a07d455d841902a61d140eb403d800a2e1c5c6800700fe31044cb8663007a01840028b87171a2e3c290866b008e31042b0804b132e0cfc480800704c62e3c402898500ea22a201ec0070006098c5c781e702a6105a01cc039005e2e3c0028061170e1ab45c68521000e01fc02582d3008e31044cb817100b222a401e80a9170e25ac04240a98ac2198c4f5899f129502165c78007000a018401780d70096265c5c682d302e201fc02c88a9171a148403f82fb08ae19ac389895a8097001c0028b8d05ee2e1a017c007005e00145c682f7170d00be017800700c22e3c0028b8d05a6011c620890100960e045768981130602140548b8502ea2aec1a5841912da0a241ff8745057a0584523802d05fe1a8a054c08d1709021622b800680db2aec5c2404b800e000c01c8047120201fc1318061171e2cec0028b8d05a631044cb85610cc603d4529845705721f34025806d000e098c0428b8680db02bc03686950006098c203807d00b622a433781fd13d6232436886730a7901b60308b8f000a2e3400381f505ce00d407c802b081a2e1a025c007000601fc13187cd03da294c15c8457171e2e34169804b000e098c0428b86809702bc42383e1009607d4173803500da0e32051ceb50a6e022430c402f970e2e3c0028b8d0a2a001c0308b3b05a631044cb8171014613cc53380a90cd603d401781f48153011c48040a3932e00145c68b8f05a605c4003818905f6239a02cc00704c6028a01ec3e114e21d54397803d11520162051c00700062e3c0a98417014602a40f84061800a2e3417a8060810b001c5c7846702b201d606f809304cd01865c38c4100c218b41bf8005171a001c5c7899706d605641338b850126030c13180de80c32444002800700c224445c78005000e2e1c0018de500ea11d4699406180c2021403840619f06001c0018007008e22c422b8005171a018419d8edf1222310403f80b31d6a0c441dc866302ea2e12059c039008e22c459d800507de3c647828f43171e3b2c7ca89a1145604d47d28fa709b22e1462080070072011c45880f500fe115c1f081750cfa1dfc3bb80c3108e198c4758263015d) (ReplayFast.packedGroup 6 0x62c08740619306260400d8381022201845c78a990ba2262a030c91d0959014e03f8ae71315007e00f85c51302260c4ef86031709007e05f8944803725dc5c28069171a00f400281090a3a06244c189810096001c472807f04c637940f781e900ea01840788213090234cc6fc81ab0d562184346801b1d6a23fc0d6804d0696184200dc06912d6014c5c6803d1c4e235c025800704c607bc1098df91bca04240c480f11a660b7405a8acd140e3b2c4d08f431f063c641f78f0501aa0b54038845f06ea239400d801f13f2261c2be86ef059e22ac29b89c502da2c0c03286e31f2901a60348b84824f29ac08fcb8d0a3a13da034c04b000e01fc13181f1023e001c5c6826312d601fc4c1810913020e0417a8069000a0624131845705ce0d5c1aa8a85083a089c2b78a730c461a3c2dd825880d3243c1a58b8d0a3a20ec02681370d56049c3e58069006e115c0764127921e013402187cb0c2207d401b82bb08ae0cb208fc00700962604472811f0902025a08fc00700fe098c02581e8821325ac0898983000e01fc1c08109122223f446484570222047c003807f171a101c19f8a7905ce2e1433583330eee137208fc031170904264c189810211044e00380588063260c1c088250062192a088cabb170904263018b84820705b4073c0ff1f29014e0038b8d0612277c4248aa51302260c48e404f809e014c07c40e5911622044434097800a0eac2bd408985d21e62000c001170d017635480e5069100962b681ed02060ef2005c0e50e990026071874c80032e3c00580090002039c00381e1041201fc19f84570576036432584de80433d0c07081350dde3c640898eca80170004073800703c2082403f856908ae289a004c00703c208245c8800b00122e42005c07f067e2b12004c5830002039c1648b850dda0444004800704c637146e387bb037a1d840f0820900162e3423a852105ee0b9c010891112b2114c1638995033206840cf805d02e6022405b80d70c9a19fc26485ab0539008600080e7059200840008dc70ec22e146e287bb001204440058b8d0a422aec07382c9000e098c1f08a1d1446285c3c1819903422a943bd87870f12154c0bf8025149a1262044c263119d017635886ad0aa500866e38761170a37143dd80090222002c5c685211576001c13187b9041203ec0be86b10d5a22bc33e87370f0e154c522819d14f9002e55d8907144205f433e88ef12d21e1c56d89f3056e1d22000c1110012001c5c28dc71b8a06f40e1804b0002002c0028b850042002408f400b9f2a012c10a80050f0a36d46f285931bf22b345c280210eca002400380790222002c6d181e104123b2c23a8d3310c228b4346885f05aa01c402e8dc70eca2aec0f08209012e141c459877f0eee1e1c522823d065e072412084c080bb3ad402e82bd116a115c19f8a5314f61eb42b5405d970a00240108abb00960014044804b0f0a37942c982151bf22b34346885f1342371c5c2800900421d9455d88131f0637143d881ff0e3604447a181e104121dec3c38e270746231402e84811e0a1bbc19780e0811319f4317890d0d720224110874513ae13045858b130fdd022655d876503c208241d188c50902245c11a40019722160c21b8109024e241c04482f7118e28840f2800102f9049e0038b91086e2e3417b8ae482132e4403c826303c2082419f837d09760f540978109045a16dc228411f920e1d940f082091b8e2aec33e877f0eee1e1c4eb88c503961a0c240832f098104460198b91000e02fc0258263170a049c03f844902221dfc3bb839b000a06ac04c84810b7a16c421a811f07790446093800900662e1455d8007154a277c1bc8110824f00cc458411f80ce06da08bc77b042203c208ac9771721026e5c887d90136245c35441138c820d82084c56906fa0ef207ac0b701d103c613183268013002407a838101e225ac1f38b8e81e303d41c0800901e205bc5c740f181ea001c03f820903c20cfc1c08b8508ae12dc402895b03aa2aec3b281cb04421d145c7839b03f2174407840f5800e03d45c6830901ea2e146e38dc502261ac40848b9109be00142ba86b913ca279c0e78a2303b62c34218411381ea2e340048b8503c2082404c8771017201fc19f8ac482132e3455e80090312371433f819d14b103d600480f5001200cc05f809881eb24b43158770813302943b84009813217142e080f509ca13ec2dd85af001224044838007125a37146e38b850f7606f40e1876103c201fc22b810901ce0aec19b836914321eba084cb91000e115c025807f04c60084084848116222c340578433108d04260848b90822308240f0833f17222014084c02f0ad503d62e08b910132241c00385bb0b5e2e146e38dc5037a070c0f08209070225ac4c0898306960cfc0a582bd100a0e8c3a28797021d029e5c1807f04c627540574099971a03d45f68007009601fc131810901ea2e342e08b9109ca13ec2dd85af1b8e37140de81c303c20824232833f173615b400281110b7616bc6e38dc5037a2e3407a84650096098c08483e10b8a13bc279820911fa152c22586b11022029c1ee80630131044622b89d50452255a084c0f5171a17045c885bb0b5e371c6e281bd03860784104838112d6001c232807f173615b453540f589f62e3407a8dc509de0d140cf834f09e616ec2d78dc7037a)))) (q (q (ReplayFast.packedGroup 6 0x16c47e837d01c215a4003807f1716098c03a8ecb012a115c00340958796008a03ac05b06fa03842b480071716098c01f805b11fa2e1c1be8f95171e2e2c01e85ab0b6e368c11d80e11bca02d42b4800700fe098c25d81810002389c5c28f051e320fbc2c18db5018602547c189cf146a34cc05e838f0dba02b45168a0702ca033c24e81b2808f2e3407480b708ae0f2c011403f91fa001c03f8b8515762a943bb877f105e0d9439a8022807b001c5c5819903020df4063816f012604fc0a0849b0022125a00fcb8f036e007c0f14031814a011a017cb87170a00f4003807f005e2e3401f80430ef619f455d8457014a00c419f8058807f029401e8007170a1dec0178b8d00fe115c33e8abb01de00c41ac833f00b100f6003802f170a00fc5c680b900fe05fc1c4803d14e601d4021819b03e901d60178b8d007e00f428e8b8d05ea02ca01fc07f08ae101c0bf809a805f2e1c017810b000e18ac01c8505170900be5c28191000e03b45c380390c561dec483865d0e2a115c1c081d5005a046c407813502c204b403a807f005e06445c7800701da2e145c380390c5604b43bd8457070200b408d807500fe222c4ee84cb01ae05fc5398022805f00fc203802f013500fe5c3807f02fe29cc0f6803f0699056e1c08197100a290208dc11b000e115c0768b85170e00e4315812d02561dec03f881b06ee056c55e817c81db14145c240d58d861b2407640c3820a011a044c87d0185008e06a83b8803b008c00e4017816e175a008c011002e02220ddc5b70a4e100a00ac01300290606131800312e103860c08006815f000c057405581c2007c02a400980122e0a023c047171506ae0bf81aa821f26cc08741b78e96001a0d7c17f098102560c4809480bb01fc02e8b9082f302fc0bc8b90831b05fc0c641a98db2001a0d3c01f15c9068e00f88de834305fc0d541978702065a078c0f1171501660038059172105be00f816e81ff03fc00f8216818f007c063419f800622620cec0031131022e0e2808a8333000c47240a7814e0cd20cbc2bd131a2352038c0ad00e1064e0258de50b25000e00180068323000c003402f805e2e42018c031172100160028b90831f25ac5c8401b80362e4201ec03d172100860108b9080d3007c034418d855a2e42089c1131721025e04b8b9082ff00bc5c840cf803e033a01fc03f172102360468b9082fb07dc5c8417b8dbe2e420bac285172105ce00f829081b303645c84171803e0c0a0b4c01f108905764eb8b9082ab124c5c8414f803e268a0a5c01f0ac5052600f865881bf037c5c8413b91b22e4209cc6b9172104de00f88be826b102c5c84133874e2e42097c3ab172104b64c08b908257260c5c841298fb62e42088c7dd1721042e4b58b9081c72c445c840a7857a2452023c007012a03c200fc007003e2e1404280a7000e01fc2b482210e8a23945c58105121e243435987f507921d7a00fc457008e25ac00f8047014e2c4c5c283a3000e22dc15e808512d601fc2b4803304c629b40718911120e2e3417f89a6803f2e2c00f40e395762c4c0718b0b005d038e3a8887b154a05544f340a98f9a293a033c07f0ad2098c53680b11541011e0038457008e2e3451080a7120e0df4042800700fe15a45c285050cfa1dfc3bb8b8b01520e6c475826314da211c004404786fa0214003804711ca08840338af708ae1d3415e83a31709019e0038457000e02142b4837d008e098c03f8a6d0212002c1de806703ea00d40718043170d038e04280a7000e011c131807f14da15a41be83bd00ce038c019874d057a23941108b8507462bd443882e715ce2bc400581f5004a03bc2008b870216119c463410b84c603e4028826304222e1c1298553119e16ac34785110d2219ac0b0808306d614a42eb4109810a1ac434a800881df2aec33e82890589038e04280a7000e15a41be807f0016011c1318a6d077a019c0fa8abd006a0b9c07c802b170a141455d81050ef60a24488883a808f2e2c0538047020a2e12023cb8b0d5a038c1be8085000e01fc2b48911120e243c48683c9170e115c1dd80470016019c0fa806d170a2e2c559866a81c72e2c04280a7000e01fc2b487cd170a09b40238105085e1f82004c07f0011002e00583bc81ab1f3407140b385ce20ea053cb8f14c2122442140858006001a03dc0af014e0aec280810a80c3140c22a403980d22e1401c80330eb21f640614039807201a401f8366807301a4017804b00c22e143ec888100f6030c2ba8039017e0e044c08983089201fc3408a730f9a2572034c773171d01860308b910b7e09845c74061889201843e4807f0fb20d9c5c5812d0066098c01789e10d5601a40d5849512ae21b424088e90142256a03ac3c9172101a635886ad0d2a2e2c13187a080c301840348b91005d01a601986ad171501863568b8b006627842ba405381f21c3c077402d84c611ea00fcb13005e02ca002c01b120e018405b801f03fa046c4b5804b11ca0e0400281ab0902014a00fc9831302007c1a58b84803f007c00d80610162288435889e90736189c38186c912d6115c4c1898100fe098c1c0810f006e03b4505812900d22b64042802c80d301fc0898ad880cb06240c5867d1709018600f89831302012c472807f04c6006c1c080610b2a037c51080050356046c48486ab0c4e064422b80e5031e) (q (ReplayFast.packedGroup 6 0x9bc356800d002600641778881119207cc55b8aa300421c5402687828023000409880108043001c3e586d30d8a0eb4382867b002d007e2828b84800b001400cc6ad005d00165c786ad0032000401e8b8503221dec0108007005a0df403c8001006227fc4fe801f049e250c49b80050e8601ac29d880c803f2e1400c80010062315400f8022807b26745c64031803200040188b8500321dec0108007005a0df403c8001049e00f41f089eb007e258443380f70b060b4c2e3403f970a1dec00080fb121a243c43e888110b100f600c837d0002061424f4031830a008e5c2837d0002127c56b890d121e022200cc033007a00640118b8d000e2e143bd802d08d2008c5c68021180a001c018849e807b22345c24031887a0012011c505170900862c1814880332e143bd89e30cf9004608e88a680171ab4017400980fe115c07c4005924a048c44a40018022001c03f8009170a0014011803d0f5e001c03f800b000a004401181a9170a04145c5803f11de1c5455d8aa5171a00c40648001134a119c04985f280030de45c28abb0012008c552877700222e1c00381051716012c03f800b000a06a401f8031022e1dfc0ba8d1f1f060e847968f051c4e064c6f28db51b4608ec0008a3500e23b2c36e8a071a6628b4506816314fe2bfc7a183751f2a2e346fc80431bf200845c28abb0012008c552877700222e1c00381051716012c03f800b0352045c3bf81751e863b2c71381931bca36d46d1823b000228d436e8a071e0a34cc5168a0d02c629fc7c1803d1f2a01c45c680190dce05e404840218022008c0048b87000e012c03f800b000a06a45c28105171600fc018838115762a9408b844b13ea23bc15e8ab503a6088452080e303b222240bf87770efe05d47658e27032637946da8da30476000451a86dd140e34cc5168a0d02c628c47828a7f0f9a0e847968f83007a3e540388b8d02f2287433c81a5064205dc42d8063029a27e40104043859e024445588750f0a03fc27880db011605b201fc04b03d100c615e8b8500120044011803d157608847c18a4100122e1401188ef0e2a2aec552877f0eee04145c58011170e012c0d4800500162e34003807f077a01740188179026602a401f83d10086013c0dc86708063001c5c3804b00fe00141de8f95171e2e140048023020a389c0c98de51b6a368c11d8b8b000228d436e8a07001601c4477871515762a941088ecb171a3c1408982d3150a0cfc02181171a6628b4506816314fe00c46fc80911e860d64022403d800e023439a4031813a2e1a011c8fd002100162408011001600245c28abb000e008c5c5800511fa0042002caa50efe00144568096800b2e1c2408b8d047a088400284de8023002400880231715009e5c683590769008e356802e8023002c5c68537000e3b2c0518eb5009637940c98db50012368c11d8f05000228d436e801113de02fc0588a071e8634cc4d086b1145a28ac0b286ef009227141fc88ab05c6008c073816d02760632011c009022a040a008c0090046044c0084023804600245c380650319008e0118b8700120454003826308ae002c5c6807f170a01643be820309be03c41c181390902222c477819b0cf228740578b8f0766211c17989c2804700240058b8d170e044c008804b000e3e0c78c8ecb01463c141f7845f032637946da8da30476000451a86dd04c614dc75a807f170a2aec0bf80a509be15d407e8e27090203c41c18111027204a451c8a07033634cc13a84190b6a26845168df902f63e540e48a2b02ce26c451d82cf0dde1784158806f10ee3c8410e85e900ed00465c3800708ae002c0048b851576006c0ae812d025608840ad87770c060cfc144811880172e1455d84ad170a1dfc3bb8b87001214145c58abb000e098c025807f120e05740d081af11de00c4343892d0e6a120456d87cd144203643c98933033602bc34a81550e0500265c280110ef62aec003802303320884013800910ce02ac552890d02ad002601180070302098c005804b0ad20df4004402788ae001a011cb8500221dec011890f121a2b82011cb8500221dec55d8aa48017002c5c280110a0a2e32005cb8f000e115c1be800a803f1dec2898a1d0d121f5454e400b80222af43578b850ef611ec025800700fe15a41de800b02d2004455e86af0f9a07a425d80a9003e2e1c0218521000e01fc5c2877b006a008c44581070182134443387f30a32014420f81ad051605640a3828c80470f143f983ac803f021c013813f028a0652008c00717160384131807f0ad200f45c7837d170e115c00883bb001602a400f80b70486092423380e900862a6a00fce2700b603846f28da3047602d411780471d6a0aac5c5837d0ad2001c03f83bb08ae002c0338d3302a21b7450386f70302098c054803500fa0e3c7c18f95171e00f42d585b71e86000478280f9024a06dc02a800700b6038403f8b8b04c615a41be804708ae002c1dd80a9006a03e409280231c4e37946d1823b016a08bc75a82ab00ce34cc0a886dd140e1bdc0c0810900fa0e3c01e85ab0b6e06641108f4300022e1455d8f0501ba21c40e88db50daa1b5c516858702ca1ddc32486f3105e0b3c455801e80ab3b2c4d080550dde05946da8a2c808f0df402d80e10ad2001c03f8b8b04c623f4023837d171e15a40038b8b00ea02dc05d814e80eb) (ReplayFast.packedGroup 5 0x140bf403d800a15d2019c00501bd00c60028900805f001426f402d800a22c2014c0050271009e002856a804700144074021800a04ba00fc00502590076002812a802f00140944015800a042a007c0051175003600282791721001600680050ad20df40b98583171d0036003800f001a2e1c5c581890b8215a417b801506fa04da006c00f0ad22e2c5c3800700fe06640c084570046024c00f891111fa00a400680231716001c1318b87001e00040138257003e2444010856900fe06742d585b7044a0bdc0cc809305d2060453880d303ca07ec00b805f00da004c38a8a2f170900360118b8b000e098c5c3800f0002009c12b801f0ad201fc0ce85ab0b6e08940cc80930ad201fc0ce8b8705ee0ba400b805f11fa244422b801d0332088422b818104c6003403f8569015e07d446580351322029a014c98b01a20bfc4d34027970e0bdc0cc809305d2088422b818104c6003404285690d6202dc014846701a2034c4af8a8105ce21ec013898d13222902013c72914e227aa011ca81003e23f448880211716003c5c3800705ee02142b4807f033a115c0c082630046062c0c1828905d2009c22b807f0ad22e1c02f801d0cd607d2013c017030e0ae4159895f07e5008e2b4800700fe2e2c0ce800f170e0bdc00f80210332008c46481fd03460404486891103022e1409f834b02860a2411982f11716003c5c382f705d215a403f819d08ae06040f28467002e26dc05e805f04620074335822a8047001c5c382f703f6069c5c7401f9502007a010c9071502007a007cb8d0042003c0034021920e033400fcb8b000e06641108001001a21ec075844a801f2e1c5c585c1001d00662328121090d004600b81e4801f03d43b8400d80662e2c0348005970e2e3c5c28105121e24340078023170a0044006801f171a0064002800701120bdc4c5864d059a19ac17781bb056a05c44ac814b03ea091c12685ab02a606d40d8400f8032008c5c28011003e07f4013890d121e1acc464877b000e00b400081fd043e21f45c68005110202240ab87470ce6266c0078081027a004c2ab80210dce0b1a013cb8515761dec5524023970a2aec4888a5480430004003844d13fe27aa009c3e1004e244a008c71507522e12006cb850ef619f4006801900661dec486890f15c100365c28b8f15761dec00c800700e6004c006801f171a001400086ad005a004400c8b850ef607ec55d801f000a0004488890d121e23244f6887d0e8a0ffc38a8b8709320584010401181f62b2c0658aa307c2287438a808f05de160c169805705be00443c1802b01ed00865c78b8d0b0619ac49e8416802307ec00089fd0022))) (q (q (ReplayFast.packedGroup 4 0x40c4801b0006002400f801702d602840f58263070201fc22b8025004204f45c682f50a3a2e1400e898b08ce239c00688870b7609c4311883b009a0434029803706961f2a005ca730f990026003801508ae2e1402c8011067e008c0038047000a016400a800103120024078800b08ae01fc00f801702d600845c2801d04c62884484862713d21c0c06a80370696043a011c01b04422aec0ad4011800e011c00f8009002e016400a800103120014078816b0042002c22b807f04c600d408f8a211212016a004c015070200fc02b8a73000e0164023801500020624002803b01e2098c1c0800300fe115c012800b024e0eec03e8a6b03d228842008a790046002407280af04ae014c027802b00a21a5438084eb035a19ec0418010809f001c03f819f0312001422b82630012221c057804f018a09fc1f283308047001c0238a2100b2002c22b807f003a098c358846703fa008c4d9805b8c4e27a406a87028077001c02c801500020624001807f003e0e04131803f03f202ec0108a730f9a0c0401d404780b6011c000405b800e00e45c34059800a2e2a02bc00700fe115c53987ea80ab2e3428a82d308a5012e3e683068017001c22b8381002a0752002c00500150126002818c808f00140c7401b800a006a022c0050355010e0028098807f) (ReplayFast.packedGroup 3 0x694020819b009500560038b8700b2098c000809f04e21aac00480050d62095c01f803d00421a9c0228481000601fc3e6800f0b5e16ec00b8695122223e44d98b8d08ae01ea000c0310001002e00085af001500460088031000100460038039170d0036004803f0902009a005c0070002098c0304009970e0054000800900160bec5c7400980120054000813d0ba22e3a005c007003e0044010800b00b2005400081890c4e2884355803b00190046003800900b2000c03f8263007e29cc3e6400d88ce0794072815e8017001c0048059000601fc131803f001600540008b8d0702003454c8b8e801b001c00a800500b2)) (q (ReplayFast.packedGroup 2 0xe0038b8d05ea2e1c02c851d0312003c00880050012000c131802f005a010c33f848100fe00cc005827f0f9a067c22b82250026001c22b837b0fd5004e233809309fe012428089e507c2004c284822d080e0064347400f800e0044358805904c61aac022807f0d2a002400a844b01e6000c240800f185a) (ReplayFast.packedGroup 1 0x2003c008800910e2001c02c807f001200fc01e80030b5e16ec5c682f5001e0044014800d13ca067c1128055171d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008640800000000804000800000000000001000a020000024100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008640800000000804000800000000000001000a020000024100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008640800000000804000800000000000001000a020000024100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 77, 85, 87, 100, 159, 174, 183, 219, 226, 229, 230, 235, 250] 0x40008640800000000804000800000000000001000a020000024100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
    exact (j15.mp hpred)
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
