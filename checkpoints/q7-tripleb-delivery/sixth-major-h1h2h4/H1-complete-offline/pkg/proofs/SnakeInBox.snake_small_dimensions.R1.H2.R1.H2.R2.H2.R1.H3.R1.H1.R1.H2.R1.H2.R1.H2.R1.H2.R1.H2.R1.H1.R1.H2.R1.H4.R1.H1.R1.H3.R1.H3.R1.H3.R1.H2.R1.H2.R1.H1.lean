import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149862))) (.fork (.fork (leaf 0x101153) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcbd9031e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102159) (leaf 0x1308b0)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e821) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b434)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x122814)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x103e00260)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a62d26e)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x114621440)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x10f195) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10615d) (leaf 0x109e0c416)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b8a6)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb7d68236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12263d272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d88a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x20220438841) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b124a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c71867)) (.fork (leaf 0xe21b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0d40e815)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x118629450)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61bc3582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc658523e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12789e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x108a0f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x139842)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x102169) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x104147) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1422741081d)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105603262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11c63126e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc9d8c240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x115623444)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd8daa248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43d85d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb9d6c236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf4de2258)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4728ad)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x20238440861)) (.fork (leaf 0x1722644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1da1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x121892)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe65c5388)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0xf61bc35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f80e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c436)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa25449815) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10760740c)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf8dea25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12689c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x131832)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11b62f26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd7da8248)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0xf21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12d8aa)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x13a2540e815)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13783e)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xf61ac2582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c436869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10960b414)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12163b272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x73066)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea39462865)) (.fork (leaf 0xe21b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xcad8e240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba354668c5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10d197) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1338b6)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43a86d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbd5732e4)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121812)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c668cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762744c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc4d82302)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x107607262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdd5b3364)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122894)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e003fe)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c434831) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x115195) (leaf 0x151872))) (.fork (.fork (leaf 0x10815d) (leaf 0x10a60d264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf05d9256)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x20220430841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x118e2a26c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61ac3182b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d439855) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c437869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd5da4246)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1398c2)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x6a054)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12e8ac)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43b859) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xca58d240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133836)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba56d236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d80a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc778df)) (.fork (leaf 0x2022043c841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf55e3258)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10d613424)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcd593242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc6250)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11f88e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x5b036)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf95eb25a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c5786f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce38c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd159b244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1318b2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43b875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11be3026e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x120890)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x17e2ec578ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ae0e264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x104a07) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb956b236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf75e725a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728e3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1378be)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0xea1cc32855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394568a5)) (.fork (leaf 0x13a2544681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436851) (leaf 0x141852))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd65a5348)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622bc1882f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x109e0c264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd2d9e33a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x106605262)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcb58f240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x130830)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1288a0)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12581a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x110197) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbc5712e0)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643484)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3642237c71b0ece1b9c372446d88ae2472235c66f0cda0962234c76308d107ee0fd891688d31d8412c445b91220e5c21842938526114e383891c889718544d9861283ff0fa40ff83ec8893239c476892c87a70f4c4bc83d4885724840de842a887f1e944e6879e887708e412e421b9722086c5c9442b8962127a212c6cd0d3910263b38258880f246416d897b05ad0b6e16d89188127024c48b43e3893624821eec26d0676139a1ecc3cf07ae029c1fa825a879b14dc320861c8793098c33585d70ba10f160a283e487871c0c3ce43bf8f4a27043d143bb8bf60e2a1dcc8cd111e24121dac821104609621d8c8ef12410e7e3ff880312590e3617d82fd04ad0e2e2f688230ba10e2631d89b10c690e1e083810904b50e1648b820b12ce081a1c1c2f505e2095a1bcc2f905ee095a1bacdb11b810a261448bf486e70a245f9437185122fc21b7c28917dd0db61448bec83230644584436583222c1a1acc19116090d360c88b0286930644580427f84fe2bea196c27f15f10c7e13f8af6863709fc57a431984fe2bca140c28115b90c561408ada86230a0456c430d85022b5a185c28115a90c260058acc860b0a8c53d4301854629e217fc2a314ed0b0e1518a74855b063c52c429d853a2922155c29d148d0a7e14f8a3a854b0a7c51c428594560a941428a1c85530a9450c429392220a4a02bc91100ad00ee486803a854318f42ee861a85371bdc43787188533301c3838c0885132fa40008bea850701f403a4187830e1872140cad104c62b4a13fcaef15e2051e2f78917028e247213ccadf12c22b820c8cafd04ce2bfa07acabf157a256454a40ed81da2aa2005c00b15722aa40c8800b052a0a8c55c80f514d629ec546800b0546063c55c80f515762a845518a95151229e41548a68832329fc4ab8a8081eb2aa4530895114c5002e15580f5054629f414a8a6f0542297c14e8a4f032209fc1408283051209e40058dbf1b7a277a005c00b13d909e613c89fa85130a6450242838512284a140c283144509fe13f8a3283230a6c52040f585460a540c7829d053e2a445498a7f150229ec5358a6d14c2296c5248a3b01ea0a141408a1b143a285c5058191141103d651580f514490aae1518295031e2a945538a95054e2a3453d8a6d05532964528894d14a50a9e54a8a7f12aa2a02152c2a5140e097c50442a58502282a151ca7104ca29ca14ac18f054229720c7c2a3054a0a541428281145a28bc5138a1b143a285c505818f14110a9614f8a3c85470a7452542a185420a7c14d8a3e85430a74526429f946a000c51b429d94860984522429b84fe0a54518427f850609fc510428385120a0c508428985320a24501429985320a6c6de8dbb13b90a6e00589ea853309e44fc429584fe0a1450f427f850609fc507428385120a0c500428985120a546dd8db913b50a5600589e8851309e44fb428584fe0a04506427f850609fc4ff428385060a146dc8db713b10a1600589e6850709e44fa428184fe27f414082831b6a36cc4ea42838016278a140c27913e109fe13f82811b6e36d44eb42818016279213fc9f304f324444f7400b921a2782004c009132a002a137c0091326002a136c0091322002a135c009131e002a134c009130a002a003c00912ee002a002c005127a001a133c0051276001a132c0051272001a001c005126e001a000c001126a000a131c0011266000a130c0011262000a12fc001125e000a12ec913121e24a212dc911121a249a12cc90f1226249212bc90d1222248a12ac8f90015094647b800a8493227400542479026002a11fc80f001508e638b8006846b1c54003422b8e26001a110c711000d0866387800683ef1c3400341d98e16001a0e9c709000d0736371800283871b8400141b78bee001a0dac5f5000d06ce2e780028363173400141af8b8a000a0d6c587000d06ae2ac80028353153c00341a38a96001a0cbc549000d06562a180068323149c001418f8a4a000a0c6c0070a4600120c5c0070a4200120c4c0070a3e00120c1c0070a3600120bfc0070a3200120bec0030a2e00020bdc0030a2a00020bcc0030a2600020bbc0030a2200020b7c0030a1e00020b3c0030a1a00020b0c4e50011057e270800882bb1374004415b88e600220acc46f0011055e236800882ab0e2c0044153870e00220a8c3850011053e1c18008829b0ab4002414b855600120a4c2a90009047e1538004823b0a94002411b8546001208cc2a1000903de14f800481df0a7400240db8536001206bc26b00010356131800081a7097c00440cf84ba0022065c25b001103260b08004817f057c00240a782b60012052c1590009028e0aa80048143054c002409f829e001204ec11f0001026e08e80008133046c00040978232000204ac0a7000901ce052800480e3028c002406d81420012035c09f000901a604e800480cf026c002406581320012031c0970009018604a800480bf01ac002405d80d2001202dc067000900fe03280048073018c002402f80b60012016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x36b2270c4e11ace153c6ae44e189c235c22acc5591aca153c6ad455989c235ba2a3c5471ac6153c6ac454789c235b21b9c3730aa233c21b9c26919fd0dc61b8855119dd0dc61348cfc86df0dbc2a88cea86df09a467c435986b20dbc14c8c1286df155461043598aa630ba1a6c34d06b20a6460843598aaa307a1a6c55318590c7e18f834d0532303a1a6c55518390c7e2a98c2a86370c6c18f829918190c7e2aa8c1a8637154c614428985120c6c1f38bd88637155c5f3430d86e60c341f38bd6861b155c5f242c386e20b0c1f38bd48587155c5f142ab86de0aac1f38bd28557155c5f042a985520d6414f8ae7063d0aa62a58b12854b0a941a6831b061a2b92152c54b16210226161854701120aac15282a90ab116666af82a31ac10e061c089188a43148448b453584c2024429a412184c605c409f8120855b1b34156459584c60e54094812080eb0984055809100e910ce13184328a270fdc2894523922e04e4291446f800211ba14dc0050535162e49088d1103a22ea1c5c26307150eee13183ba893f1f644d587e08937248424f89830935136e26d81008793208c1e440a984ca02a224bc49712411286250892087cb0f9448e4007800e1b62191c3231235162600086e48b0f218448e458590d224722c1c863123909b613688fa8b03217c48e457f90ce247227fc26f09fd09c600082708afb098c09043218642246a192c32512350c9e193891a86570cac48d457b84ce17e22bcc26100e900c612f803087db0fb448e43eb87d624721f4c3e91239058e133816280df000c0374437886e247a218c431123d10d621a891e8aef098c2e84205840a245a103c207122d080e10189168413082448b42d585aa246221cc439123d15d6137890485bb0b7448c42d385a624622b9c8bf12410026004890a8ae322e4490456f91822482282c8bd1241126645d892087f7126449043118012141217fc3fb07fe24aa14fc311053e2b1c55f810f15790a7e2b882ff0ade0a7c54d8a830586151c04482ab054a15641548a151282285a2b8c2ff152a2a6414f856f94fe02c4540456d9956141c656456b8d3626dc34f450d8d6a14322b4c2b1056e095a2b3c7d713861f722b2cb3f0c8a2d022b1c39b04ad158648f843712fe10d22acc559145111d623a8d848abf11d46c142ff85fe2aca044c08914a9151e2a38a6483cb07844b181e48abb1b44403855b8b7a03ea295c7f30a121f6438e825888c70ae415987d887cf2f3c3688bcc86132e845be8b848603037c4a980dc85df23c4477891d051a0fb216cc6cd0d310ab62d08698854f1ab434d42a388c6246214ac917041208041f580650a5d0a060a1891684ff245c106820884f304d428b4191866e246a0c7c2d9123103b61f3891c81d7097c29540bb98b20bbc62d400b84f2156c0c8827f053a2bb41408301055a002c0c7829505462b3455e8acf14fe0a9c0758a7f157a02ec52840eb94b229b40768a7f157a03ac53040ed94f629a453c8a8f154203b455a42ad855a2a2418480f515390c0618480f506022a8455b800b159d156e2a58b1684f32cac594855b163209e22adc29d15d20cb41b283158a962c5214ec3150ab60bfc55b829d06022a8a2adcacb05fe2ac45548ac9157e256c55e42ff853a2a7c54e82a7053f0a14542429d850a0ab4545428585fe156c2ae829d053e1564142455d8112295a2adc54714cd15665128055144d155e5ed800717b9155660a8005182d154e61182b918491546673880719c9153e6aa84451aad15366d0826f1b450c166d480091b550c061568a8f060a151c14a8a6a855b0c042a68089055915362a38a68811329440448a528a972c2c3028b0c853324646048c0705320a4448e42018402245a2a4c38f07b1151e530809314c51516132825a881734e42058d3a8417082c48b4543812a01b40ef449d893a248229fc04f05a514f60dc81bb04ad12e625c821303c114d60dd80748a67110c1cc83ce8a5f0fd41fb825a8a5b0ebc1d682568a53246416c894505b9149e39c874104b90ae648f82b9123114962578397094510ee3d3843b0f39148e10782088a43080410380a10a3f084412d451d810e037a28dc2430d35146669c88731a75145e0ef894903c51456260827d107a0f42222c445123d144e09783d28a23247c21b897d0861015602a8918844b2e441128b928a1f197c32e892c88131da4204450d8c0219b434d450b8e360962284c7670e361f62281c6b50a0511d623a891a8a0f1efc3dc825c8a0717f42c686cd0d39140625f832289fb11a445c42d785ae246227dcb4516b513e65c88215172513de48f83a308ae1392275c897085d10ae1cb842a8823104449544e78c0210ce2ec85d0885f247c217898908651396217891e89c7247447783b510c513866b4826b1ad510ee0d6843a89bf34e469d887910f6097226ec24f0205136e4a780fc88b7116c48f44d998fa324a134ccf304d233d225bcd8b096d135e1d1849689ab260424f44cf872e1262262c91908c20b5a238c4711b2912de2388d9286530ca448d43c98bf617b41e4449187221242259c865123906d630b81b50c2912a6135892a894f246422b82d88927198c2e84491924213342154329864e25e419444858c7e190c496447f9a720fe469d44778c4a18b430b44759afe13046c044738f7624b2238cd8f04da)) (q (ReplayFast.packedGroup 6 0x24fc0714719815e03fa38bc61d135e185a38ac91f08c205cc2724713972208cc5c9471185221e9a387c91b010e12fc19045c1957e170455e46c18d821852386c0890df20d242b284fa8e1703844a480e4854b12fc1524709988a31a4383cc4d186230e237fc6fb06d634446228c3b189a31a463d8c8f194632e466683711a1a34742f18d191a1609a46648cb5193e322c63c86f798ca30c42de45e38b3234cc1ba86370b9a171c2cfc4710b9612dc37b440590e6101448e400b8df2178c37f8b2d0dfa167c00546ff8552002a37ec1a116311bee48f8d01073a340a37ccadf026a2b822ccc599123d1b0e361891a8def367c182459f853e0a722a0c59f0a8203aa37ac45707c90116022803300611bce1b383691255127e3fa8361093d043e55f810f15791bc61fb83f50a5e0e1c019864e843308642bf46ed86c20d6a2cdc59b0b3e0962375c04f0069074e11081d30f4d00d601a80308dd3175c30a40438066010c01846e79116178422546e584ee1b8e14682708dc3053419e825a843308642c044a5894a128a36fc4430861045e08b87368bbb0b9412d42a1899a128a046c63d0bba0a844cd861c80ef023403b46dd887a24aa365c63d04b91a8e69986370d460dd66a08d4308fe349469642a5810e1b2a142cd2d1a7903d614280f5054902261ba853b01111b6e61c8c4c8073038c01c80de83432cfc0d08b408db32474076897b07d51b5e68c8d2c8dab020411481e48da70c541b246cb82660772363c4b109450ad609983d4855f0ad415782568d8b023c05446c397ee09f45fc469f91de134c48e436b99aa0dac66b43f387e61a7a0d6c7a7035a1e722e9c5d30aed045e4cd8734822b2afc55e8115022e096a35fc57704b11aee6518cb880ef01dc2bc46b388ae10e2147c28f04e11aae3788588832f18540cb861a8d4f26b430b46a58322096a351c63b0b8e11c42e58315096e0d9234fc3f112551a565b78b848ac7158c48f41a98a6e1cc40d4861683471cbc0d187368d27247c22185108d0f12d41fd46818d6a1a02059c0b3016a095a342c20512ca081a341c6ad0d0317f4352467f8d3226d434f46098c12181c12c467982d6095a33ac6030c020962075c53101d50e561ca839304ad147601a851c828305042be44338c0210ca339c81910360962338c6ef0b11017601f805d01c91306437887104b911f623e84c08cd712d4260c4c10931158e218896b08710e661cc85628a3b08ec28e465f8392071c12b465d84ee09c232dc13f0af919660ce819f04b5195e043832286d70dac48d42bb85760af412b4655933214ec3fa80df0ca7021c48d4651903a207c12c43b98bfa1ab4350426f8fe209bc36183b88c9f039c4a580e08c9b050c1f2464b8106038a324cd151a5d191e68a8d2886df341c66d836e8bb732c466245d186da32822e2cc871941170e6438c9a8b7f317c63a45bd986a31222a9cc35189d0f9e1f385528b772e5c5d545b7972e2ec22dac4f5170116c65b58b808b5f2dac5c344e789ce2d6a185c30b166d16b658f8b368b570c2c59845a9963e2cc22a8c5510b52171468445518aa2345a2d4c59d06de170c66e459d8aae16fc66345578aaa16f4659455586da16ec64e436d86da16dc644436d863616d463b431b8556155c63042ab85321554625429985320aac18d836d17fd0a6614c8c368557153c15585b11785153e2a685af175915362a585ad1731152e27a85ab170513d627a85a916d913d6273859d16b9139e1a4854b168d0d26185834916650a0e130801306f20a0a185c31906162c82249c6071036098c2f685db09251386131881f0cda139a20cc4f508310d0627a8340807b13d401e4285850a1742152c285155a0a942a78ac486330a1418c854d155d11d627084748b93172423a45cd89c2173231dc5c90b9918de69b8d468c6b34d46a346339a6e3512317cd351a8918b66878d228c4b343c690462399a20dca30fcca9197d18466538cbe8c1b329c65e45fb98fa32522fccc5518d517de62b8c6c8beb0d646204289976e0a222f9cbb9051117c65c68ba28bdf2e3c5d245e596c62dda005c00b16a5178e0058b508ba32ab418c42858ba20a1454345d195062a6a182cd9906090d966cb8304865b36646ce43159b2e367214ec29d16750aa614e8b3880170a740058b3c853f0aa4591429d8ba20c541b2832d053e0a7457545d185522c9a2e7c2a916490c166cd830488e3363423844759afa11d22e6cd7b08e9157e6bc855e8b9735dc2af44e19aa613822e4cd5109c115666a785588b8f35342ac45479a96151a2a8c5c51a090dce671837286e333841b8426999be09a42a88cec84d309a467d45c58b86171466c855119d117161348cf68b87330c2dfccaf0b7b32642ddcc850b6f31cc2dacc5d0aaf311c2aac29918650d666028358869b300c1a6431f98020c7a2a9cbfd06350a661b685530aaa2fec14c8c0a8aab155460c45538aa6309a144cbcb05110c365e3830c85872f1416143e797820aaa1b6c5b106da155c5df83e717a1155e2ab8bde8b632ea42d7cb950b5b2dfc2d5cb690b532d642cecb430a972cbc1a4c30b16390c6656182a48617153c2a5834906322b8c560830a8a97152c587454f955615365418a968113285c0444375942a0222182c375060a15346d34305860a36ba1bac3750a9e15346d2454f860a) (q (ReplayFast.packedGroup 6 0x25c38d80a10e360f7c35140a1879e0f5439c83db123a0ed4216402f8b4a098c2d182590e361d542be80a10b4a098c2d182590e3616842d385970eaa04241a0833f007200bc37d84db122d028607680a1014a199c3c040ed84b6047407b814d01da0f5c38186a28197053c214808709e613a4277847b0912120c24780cb0832138c00e801b012e07740ef86b90ad622dc48b856703e217f434e8387052e1572271c12b0af9032e06584190142096c19a832f1232113c495856b0d7207841068916885b1c0c2c443df8e0611b448c4341839e081214bc049123109f646888c28197199c050891704b60cd41978919089e24ac065820d012e077a0a7c159010e13cc27484ef08f61224241848f091a053c216827c85271ab4095827e84fb1dfc0a7827d0eb60d0415c82630d5a0a4c1a080970d5a199c3ad82630bfa10641dc84250b4e16942d189170da21d8c12c864d0402096c1c380930006023428387a507021e0c48c42938afa1dec3b483df052e000c1e7830f0526042420c85a70b4a168c0728259005e17f404689170ef2141c3c284da84fb04ac3ad8341057215f40ef81dd0d7209f445a89170e5a07c448e85fd09c6169423587030b121bbc39c83ce89c71d6c15c87d90fae1a7448c87f50646047412d838709c509f615c856b0eb616942d1827c8f0f207433842a78e060a9a102c9170412253c10244e38092157213ec26304b2051c1408779123a138c1da87530b1220bc13e83ce8f0b0e043d34783809203f23b1c11d01ee05343b183d707ca23443a947818e8e0ee21a0c341024615f2050c1230afa02840ef477f829e0ae43be875b024e0a4c2be829706820f3c1ef830f0832169c084871e8efb049c21fc23b03b90a4e2cb87f30fb1053e1498781029e1ab413f80990869053e14985a504c6168c12c85970b42169c3bf875b0d421b440a7877f0d421b4414985a504c6168c12c85970b4e1d6c21a809b02d602643a3820102c2024c21f82590eb623443288753123a0f94148871b0d4510fe1e783d5061e0474064825b011a000c01c8507019e1df421f83bf054d053e0a786510ef219c20a7c75b0256077c0ee83cf07aa0584067830f023a032412d83870efa039401780fd0206053c04983f3123a23bc1e147818b4a098c2d182590eb622d448b864d0e3619c42c487390e0b04ac1e7464d8e061c14326891c8ce31c6c33847798e061c1448e828107c90a9e38283e485271dfc1498667054d0a4e14986b903ba026421a4293886a15ac48b85fd0d3a026c065874702c2083c3c0877905260bac48c478184b603dc0a485288eff181421a477d8702246402482d702aa0bac49544198cce1ab42b5427f848607720fdc53b0895056604384f309d213bc23d8489091e1234210841f08360564095857c8197199c48b827f041a032c0f0415f849e245a0acc09702b20d041ef8097052e10f420c83d10ee61d6c00b826302be159c3b887e082b3077c0ee81610142033c0ac85970b4e168421e892b0e9a053c0a9832f01ca096c017810103f603f20acc77902b20a4a3bdc5fd08490a4e3ad85670702246416b876f00920a4a3bcc92b02aa053c197825b12321dde02482d68eeb1c0c38283ec8ee71fd419147718b4a168c28544198eb61ab4333809704c61ce448b872d123a15ac2d285a3082f09641da87030e3616221efc09704b604740a6829707a10d0609b8916867f165c2d3810901cd0a5e04b88d10cce1d6c3b488c3102e24740a18916852703dc12d415f9232057c00e801b00060e0402482d305ae0f7c14982e7123a0a5c1a08419067e105c43d85068edf24640c7894505b91da647787688edb205c3b5c8ef11851da648e872d122d1d8e07b814d07ae205c1f6475781fa018c07c47558b4a10223a9c8ef08d2230a115c0ff09b6023c024852e83471cdc0d1822b04b91d46490869f0eb614121ffc38707fe1d32070c0df00d203823a7c1dd014a07823a6c10b021a24aa3a5c6cd0d05133e49084af099d0a4614889188e93043c18c42a189620a823a3c6d104111d1625a83228e87136c38586fb8fea0e041a187e0884b168421246a38ca219c2311c5970ad516662cc86a28b571be45968089152a16ac27d85648b9316642e4436b86d6188a1b7c6fb06d60dba2a3c5990a8d154637c86fb06d6022436185511a5d09a61b582688b9f1be42e743e78d860f9a14cc6f90d86022414c8c4e863f1b0c18f454d8df202242a68bb0869b1b0c1a645f58d8617d2154c6f905510a7e37c829e8617022437c830a853b1be414e436d81121b0c37c836d19350aae37c86c301120aaa2dac6f9011216d22a5c6f90112152a2aac0890d861be42aa431b81121be4361831b18e91cfe04486f90b55153e37c80890a9d1cf604486f90a9a2eaa273c6f90112139a1a4c6f901120d2218cc6f901120c6207ac6f9011203d227ac6f9011213d45c345e5801617922e8c6f90d8602242e8463b8b3218ea23ac59908e917362cc85cc8ab316642ac45c78b32171a316c6fb0c59189637d862486e30dac1b8437386d6334c1b9473b8df6342a2c9c6fb1a1916462c8859304b11ce613e891a8e6b24ac1f9843d07a90df6268845506fa094c27883108e5f042401b80e68e5b050c2be472384b614bc13d83d08e4324740a282088d1b13e45cf468b8d1a1a2c12e471f81ca) (ReplayFast.packedGroup 6 0x84c106892a8fd3023c39a47e584861a823e7c917041e04f410242dd92320b744a2818e8f9331642938c5a8f8b246423387c380a60b4a1e2c91d08ce0f123e0c4c3095e15ca316cbbd04862eea14ec62d053a1edc59a429d853a2d323dbcb3f168225bc59647b39a72028469d47b18ca21afa3d7c1dd019e077a3d6c2e512311eae0dc83a70e591cde043823b03ba1cce4b881da8cab1ccc32a87368f530a8c22b857e86830d841a046698fea0ffc08e832289af199c33489171242133417984f309ad0f1648e84cd07891a1e49083790d0d1ace1d186b28f4b05b4372428388060a0a215c42b12411e8e48c805306f60b4a054c25b0a3e0214030c0690eaa018405444738f6611ca3cdc63d0bbe186a374cb91045e2e4a312c74f04b517be2f78b7d1711164e058869a806b00d412f803104b214ec374436b86d6164a1b9c3730b250c7e1b9862485870b0c18f42a985522d32316c29d169d164e2c9862c8f33164c68f459d84d232c4665435986de1b0c04486f90b390d361a686c306b2310a3cac34d187d1cee1a68c3c84d309a439d4371999e0dc20c3c53b030d134e26989168d17008434547518212100c07246a382f61a8a32bc91b097e195a237c8210e0211ba390c4cd0ea11bae49086670b1517fe48b88ef0d3e1c822a0c5ff0a811b9605686ea87270e4c3724283801a0a0a3c1c2b10f051e1e3b38786814310540504141874e05022d6c5cf0b5903fe04780fe8f2723bc2b747918cce12623c5c52d04e11e2629d86e68f0b23bc48e4783874a1b8a3bfcccd06e11de6269856e8ed70f441eb8135088a18521adc37b06b51da61b586248ec7146448e474985d20bb4495433d867a246a39ac0ff128a040a030c06100ca078235cccb50d0b1cec66482688903008400c869d0da2148423cc08f122d01b603686b883ab008400c89170a3e023c34240638e92120423c848b0ec607543b485fd00c61cd448b47698e921d8c0ea848108f2122c2fe86b88ec711e42458755091611e404080690e6a245a3aac06d012a0782034c06900e20782365c6410d951cd601080190a3e023c05446b9812a019c35c406380e2018c35cc1e10d721cd23a9c021003e006428f868a867b32ac19e8cac822b008400f81148e93245c23c848b0042006428f851685db31641768c5a85d3316c62c82e912310bb617689188bb7176c1b747358d3a1b44103450b8e3a142a36ec91d07ee04f436c46c58292096a360cb8517351ac629c86c083cf12fc04381e68d572a543a44193806e067c0c942258fc2269c3eb421b844a086c495468b870e1b1228fc20f0a3d1936108891687cb0f9408c83ea8a3b0d8405a851c8937248426681bd093518163ac875d04b1169e12c846b0b461a622a4c4bf04f6152217fc10b021a0bfc1c345098b4214222bac4410db914263ad88050acd138e1c0875b0acd12261218424882334e469d840b0821114e5c8868b17250a46148845288db0ed43b5440980b6017c06e4403815602b412b40a187f2104c48e825b10f202821f8ccb91a82048e6668d3106e2026e2c98d1c805f026c2468483091211ec279802f07e2123c2b5812312350a4e135839e8247021c14940cb8d6222242ba409b8b46098c2d282590e361234241848908f600bc27187550246123c04d8821123a0fe406580970db2246204dc589123211b4381809701362474396891687e322d445b891707e20a542d284e308d61c6c2c4891908da1c0c0a1891c87e3194c1ff42958a121f6438e846a8503021c48d422b82861b620e6c91d08b20faa0e1c40310e62472091c4090256032a089c5a50b460962065c8b5116222cc017826309e613a4277847b0912120c247848d0196044c2d184188227053c356826304b20ed40e1891d02260ee41f886d105021f1c2c1820082271a6c30281228197145c2fe82ad0196168c2b58293010e246a065c64d0b4e16941da82590ca224740e6858503ba032c1ff82370da20a043f089170afa0e04109842108521cd41ea82951232044c115464d8ad60a4c043891a8b0b021c48d40fb81f2254c07d458381261e720a0c17102810ffe3fa8326829f16940a743f18d5a1dec131856b0772169c2d289170da209641da8651039a24743f0872d070210841ea83f707e20ffc115891888131234241802f04c610243aa85a50b460964244847b09c6246424785830b0a11b4381809b123a1cb448b4585891a11ec017826308121d542d285a304b2138c38d85888b07098c12c8919012e11b438d85888abb0a8c22b891d11de1612236c2a70e0611b2271c7390655102609587530c9a1574131840908f61224241848f0b06026c214860509c61aac23544e38d36138a2c1c2630afa048c0a3858312391aae153871b0d551d4e017847b091a0caa2c1c7690ea6160c381846a8657246c195894b06491936017847b091e1234457891b0ec6252c32647639236021c193464d852615aa2aec17702ce123c23d855d005e13cc23d848d116e246c043871d06820c9a2aec6750d36138a0a7c17702ce053a271c91b010e0a4a1edc05309890d063fa87d8852f24742c289b10b0500be017891a82b3012426d414f8d5a19d434d41238e5a245a076c123041e145a065c27f0d4217f2050c00304b900be23d84890906123c0438159029e10a406585a504c6168c12c8755005e)))) (q (q (ReplayFast.packedGroup 6 0x21f4648488190fa323a154c2a911010a7614e8880861b2ed4186487f969621fa3b5c8db0ed51c4e389892090af24641c0805305ad1d2e2d0874a9023204448f44e386f6138a345c01f0d151526010801d0a911a8e0bb86a288fb0e7423e4165874205920c3c135030d16ee4418916881f215c48b43e78b760f9a206c40d081e0e1a423cd391a76211c43d843a823304641c3424d8e9a093449547198e9a1c620acc10902b1238604882568b9701ec03a45358b9634ea1fdc4b107f509c61438270811701fc29a4079811601e239ec73d07cd22ce6288c66841322cc69c406584020194104400991e6002246fcb9b0b6d220e5be88568a9b325c64f42c38a9a0b0a389c4af06f21282374c8690b7e1ba438944fb89f616ba2ddc5b509f216ea25bc5c7096d157e6328882896f11d42a384710abe0cb425b830491b70f5c4af83d0919f099c2ee465b919e0f9a26fcd391a76137c2a2c415082615120b2c1650cb5236612780f884370ba41f3821b0b752026404891691af104c1eb48d58efe026c2f148d38f3234c2467c8a90b75028643d80a0919b313445c48cb81621a62463c48f08f6077245fcbb30619070e69c81c31a7522f65a4887e91771fac0f048b998c6220a0e2c1c1038a095a1a7c381069e1f82101c971040522ce4498d3a915b077c4ae81e0915713ec5b848a989f616c2451c55f096d1c4e38985dc914330ec626489f8b62217244ecc9f1137318c4418c8a85cb31641728c5a8def1bdc4414899975e0b0a2bcc4fb16e22e1203cc0790af1225e2e3859e8a9f153c1f348938826105412d48918c7a177c30c424d849a03f232dc1c70cb522363a68734911321942e1470589621c1243cc6cd05b226e434e486998620c6a433c36309fd21962de85be90b30e1c26d485392420bcc42942239722088c5c940098d9e0022400c08f04b51f7e095857c8433086436544b3923a17ac43d84b28f5706fc34d46f98ab2167a37bcc451876313437b4127824e1eaa117cb91045e2e4a369c1270af91b0e132825c82c704f40b144a5898e1292316c03310f1172e43a88771259163e48e8d251a5a20022abc5cb096d015e2c788050fbd015602a805686df21a443386d284d3219c432885904d10d66433885910ca0d62044c86710b22194316836f0d86022437c85571989166643485988bc721a42f146ff90d2219c37f45ab90b221942d5470d90ca2164386455190ce219442c862d0aa116fe43385be8533219442c862d0531153642c88650a9917ee43385fa89b3219c26c430b90b20c2a1b6c86710b22194316836c8557216443282aa8b6b216443285b48a972164432854a8aab219c43288590c5a155239fc8590e7d153e42c88650a9d1cf642c88650e79139e42c886509cd03d642c80f489f7219427d44f590ca216427a45e590ca1792005c86500162d8c5bc45d190ce219442c862d0ba111c64348470896f21a425b488390ce31e2440c86516c121fe4328b5e90fb219c63d4879808200c2250c921094225d41fd48738592136a094c1290af9092e09984b1079d0446125811101fd04de09b857c863721944338859188a0c6a2cfc8690b9a167a438c4f916f521be043891a8b6f16dc161486d823e0c823c8c92111a21e42362c12b080901ce039805f0d8921ae099840490d321a448e8d8711ea3622434cd8709a63622433cc6f0ebe31c21edcb8b061108ce1ed89188447088c48b422f846608bc12d465b8252196a432cb55037e2d5a346c91716fa2e243464863924212bc17983fa837f06fc48b44cf924213cc17984ce90c3147c0f24829996a20a210cc6210c4e086242fc09b1a6119e60b6867890bb16ec1f34235808a147a0ecc1d9046a0a5a10fcb91043e2e4a11ccb6709f22dbc36041f783ee08e414b434990b22aa408783488f3f1e844e5879e9093165c424458984b218142c4485b82560482355c91908c20acc169420b8a3e082a18cc85906321aaa42cca7f01622a0242bcb71170a202242ac73b18a1214e2578397099e25d425048518ebe133a427c74d09b50ad622182b48e6f04cc39b484d8cc6199412c45c18262077a18cc31901ea170455448498d6a1a722a0c71d0a8112ce25989c10afd21162ba8438906f05b40b5838c87b3096c13d83d89067199c2b5482f85862e6c5d748298d0a3462413c129079d16560a1859484d318b413486f90d8602242ab8cca858718b416143598c5a0d621f3c62d07cd0c36316830c8be718b42f942898c5a0a22155c62d05550c6e316831a8173163c3f987e2809b02e40268030895712ac27f4825806e193a40dc91f074610d240ac4430869204e0a283ee90230acc230842e901f314c384480d92421d6c2b8480b82620fdc1ea4405897e07720e1c1c3080a096a1cec39d123d202627c8b9a895b12b427f4807923a16044e785868da718b4692891d0b5e2e6c5d782c3187231346318c791916327c65a86850f3234c431b85b10b760f9c2de85bf0b86176c68d8d2d1a86171c23a84710da612dc2af8547100334f469f85191a22191a3d9cd391a7621ec3d945dd98b2316c05d85dc8d67247c359896909ed1ff617b891a8ff70a5433681128ff318744cd861a8fef1aa435b892c8fdf1fac13c439f8c7e190c1cf474b8cce1d2a3f6c91d0dea115c05183ec80db01b43a9c0810ea51bd637a891c8fd7) (q (ReplayFast.packedGroup 6 0xe0416f84db0852033206dc919009e245c2b387e10b461c6c28588b70cea15dc0a38205039e1fac22780db04b60cfe019833e938313cc3ad85fd115d011612b8915008926be1c3802f04b6095c02084db122d029604f80a5040922be2cb850d121619bc29546e38eb613cc49b452189e61d6c49b40678032019c290438b922e1234241848f0b96095c017809704220812149c277135e22bc00b8001002a12344c689190ad21b8c48e89c1131a005400b89190ad21234371828f135e00043ad847b091e13cc27484ef123a22bc45385fd052e0e2c36482550226245c2b584190486021c35b887309720c8c10687f506ce24ac14987dc938319fc2d285a3133e044a3c2c017002a15a43718784935f13cc13b80010eb6123423d89af137f021c19187f50ff526be13b875b091a230c477891d0f06246245bc8b70ff522b6492832b029203dc16e42e185c21faa3bec0870efa256a141c91b135e22b423d848f010e1df448c895b0506024448b49bd857210d24d7c9af123126ce041871e935f199c456848d09e6142448d89b3115a01f404189ae936726cc4ad802f122e26f436889b70fd2164c35649bd8cce0ee220bc75b082d26ce03a891693630d9c1f949af805e256e2b4895a904f110c41349ad91a2194446149a1805e095a456c48d08f6263445689ad002e005448c85690dc6247420c85a513411db6468876c842f177410b87489343199c00081130b46208c4d049ad84ee246a3e1c91909c61f0a3b6c75b0ed926ae29d830092cb138c16948ad9236021c246847b091e13a4277898d115a259413b891a92cb0c8c035832502a6005c00a89190ad209c448c8965115926a630482ac934f1fcc11d89a5806e0c024b2c9a509c6259428f891692cb2464024896505d6257448b496585ae113c4b249a58b2e02c411d874f0e5e096a4d1c2a308ae17b42c049a18926267c09a8532933f17b4339458f826614ca25bcd251a3634b42c78d43096d26064c0892080d702540358324933b090c0df869a933714bc0b1c25b0a3e058a4ccc3190b9e2cd445e85ba8b3f171c2cf49978bfa02321adc36106b5265630584e493272e9c45f473d96fa1cf229ac5351a71236604888d880f701ec21f404d84ae0aec02649919552043c39f494b8732252a4c7c91f071e116421b461d92320b544be82da83d717f4242861c81f307c40f580f88b73024c2dc80f882bf014c0af84e301f9203649088ef1019262e5b3891716fa13e4155436d96ce245c5be84f906d9262654a8aa9021e21c244fcb67122e2df427c889e9273349c68d8d2d1a8624e22f9cd270be624724c3c1bd122d261629b871693070a2c16a4981899a0f8a4bfc52f05160fb24bdc13107ee0f424bcc50b017125de09a894692eb17a403046818d9a1a02196c44109da0904196443f826610fa0e2c0fd038a0e1a4b7c12b0a2d0336066896291ff245c27784cb11fd01e603c8256838b25bc11940bf817e028c0cd4079838a100c03c497385ae25be07782d287df0a2c1f7490b8d6a242a4b5c29105a525963f5891692c702b401845ff924212642b781bf0bfd258626c860c87c334941f08d2692bf142c3ec495d8a3e0b9c3f5465982d219640cd495b8f4a095a4acc37f0fd5255e35685e10c352556265837f0621253e493894f0631251e1218946920324043d049538c82186230ec7f70c392546145825a929f140c54a494d922a2042030c51f00c2096a42dc1b910b5252e12b853d10b5164635a8590839b24740a281cc8b23164434d489d8d0a227465a49478e6609fa4a1c92b0fd608dc0f049418da21cd249fc6d10fc924f60cd81350c8a1fe249dc47f1a7924e62cf82850ab120560b48814926f20142d08566926b1c6c4264285923a349c23f82849267111421c491582e62452219c445086908c62bb8433026a0f52116c231045a096a497c917049e24ba1b2cd490b8d00ee29d803a81cf0204073418f8b4a168c1b240db81b6046c0c740618102018206fc2430d6a037a498c291031d24be48b84cd028a0802409c4cd102524a6356884d0d351b065b786c11131249e2d685651179037612180dc90b30ed421642df85be2162489c2910f390b7e06d811b05bd1fa608387e88277247409d83f70db117a610789128ba717a42e9492581b6046c16e492388c21c54272891582e2095a489c1310a2d243633386ad1219244628289d30931243e08380fe921b1a6c4d486a08d5f1abc485c5970d3524265cd830c920f1d5412d42a38546247a482ca950691240e63385fa90cf0e5c34946d58bba09943e4435d86ba0fca25dc5dd0daa1d22196c4bb10cd0c1619683049203024c07d48ff837e199c24b4595838e1652161cb7d0585233e65a837086b702bc1ad46bf8f2a3142255c8cf0f9101d60e48074848b091425546738c121afa1b2c6730ce20962093c16b024d0c5618a836491fb199c357862291f717ac2c348f99862219247bc0f50b5123ce633888091e3325c2e14873896a021c0f0426d90ee09b2163c2c710e523ae618889691cb182443c48e38e0e22e244bc5530abe31142de487d84c6044a24dc3910962126a438cb670a962174438873c8be71e64698847f1a8218dc44b428380260054141434d8be60d32144c289069917d62f985f488e30a242fa432d88e20cb218ac471062917ee43e85fa9107) (ReplayFast.packedGroup 6 0x12438e84e312360d0404384090646035430e40a384e209cc48d40678906123c05180670c9a0332033c021003e00642fe847b0906123c03340a3992e2e9c1418b19008a2cb42b285fd09e6242c54a82ad1552043c386811d188a0a7c14e8b35117a2dd45b88b8b061222fc3ca8c510e12002c2f7834d0bee17ec48c875b091a11ec2478cc109d213bc4c6802f01460ed4236891b010e025461881350d1209e45b38989122e2df44c586f709f2172c10986e91106085c6468ca306da327c30f8cb719761a143bf879906e635240e88d1b1a6618dc25b83bb1076176420b40a38146245a0eac021003e0064033c9170ea6018449f806683a3022464140a392322634241891d08ae1b740d880490bfa242c084801d005e123c24685cb0ad20ab43ad847b09d213bc48d8087072607fc2018257135e096401982df07020ddc051864f048608dc35083f30da20fb41188291116202a20d8c91d12fe096a0d7c9170a3e096c28b809f0409057e10781ff0a3d054e33383b8823b266444c4045808a246a08bc53b00dd033e45184b70c9224ec2a34045808a123403e8075122d028e0d881af01290116241848f008a07540174045810e13cc284847b091a2464230875b0ad222b40298483091e13a4277898d122e093c0678387022e2464279875b0a1202c4103824f08f612342308569115a014c4c680a3070e096c022865d052203543c280a8822f057c2b3841909c61f0c201896b10ae03ec06a81d501261e14192832304b61e7c0a982eb0676250a067c917049e148a054c58302050296121808703b90256043809481470e0448c856908c2014c0e24095852602943ad8283091a11ec24784f30bfa028c48b80750422025444580a9111617f433386ad04de0ee420c88d104fa053c2c9861b0d9e168c31087b10e361bbc4218251090a07443f38655048e1f82054c27f041e109430d844b0a62045c235869b0d42168c31087b0812b0254149848d091e11ec14180a5122e01d405185fd090613a4277898d005e0eec33386ad077210640a785930b460f0c12b80a905be1f3c39140a987aa14bc37880cf064d025605180a50eb6123423d848f09e6247408e809507fe02a40be817b02ee105c39c806a815302a42d2871d0fb1047608e8075122d0476247847b091a1d6c052891d069e000413b80a90b4a1c7408e434f814626340178257069e097c06480a907a205f40bd8739082d0d3e017891d0526029423d848f04ae097c05488ef005e095c201875b08f6263438d834f123a007413d83d111261c0c14b434f84b60e1c01980e5093e0f5a08bc02f0eb6123423d80010e361bbc3c381ff04ae0a4412d8669069e045c3d68919009e18721e1c5fd000209dc33983cf0c42111430d43bb8f5e17a4391832704ee1e0c48c432784ae00cc16f875113620f520ffc01d005e1d6c000871b0806095c4d780330df61d4208ec341064502a62fe846b0776044c494827f0d35028e2fe8293014a1d6c246847b0906123c4c681df01520334333814f0d5a1d2c20c80930b261e0448b85a3028e01d433980010e36028c149848d014a123c23d81df122e01d424180cd005e199c0a78781028e10642d186730002095c38d80a90bfa1ab42c9874b0eb6263445388ef123a04f408e891d11161bbc3c3884305220f7c1fc81ff12390476391801d021200cc19389ae814709f446180a3091a01d4017875b08f6263409e8723023a00741eb40a3923a21641e187390a2a0e0419580a3029a26ba1ebc6fb135d0c9e37d80e485bf00cc0208421083e258a163c20f023909f6333827c850f0b7416b8049009e096c143825685271d6c27985970a1a0a4c337852a85271ad4311411d80ea0c9c1918257023a096c0198750840f093c3f440cd88f202a633383b90da2081a052c483091e029448c80cd0dc60a4c246848f122e172c2bb8ba705062c6414f829d0dc62aa407a892716ea27040878a950e1a2dc45c58309117e2df420788990f2a123c48b84f9019a002c2f7834d010e325c641847b09e6330427484ef131a02c46188c39101e314c44085f71946136430f80a90836118422784571a922cb448e8d250aca0f9c44b8c8b193e32ec3bf837307ae0e1c1638c590e8e27044c684ef09d2123c23d8087019a245c054841b089e115c48e83d7070e02c435681d705be038a3a3cb670636170c65b86850f3234c431b84b7188a02222bbc74704ae013c2bb84e3029203dc30e45778e8e100c20c848f091a245c2e5847b090617f42bb84e3135d1d1e241848f005e025c04a82048aef1204121875487af0474197814d066a0f5c4a186670ed902a6247848d122e172c23d80a9004200bc2bb40a98526270406680b1091e123448b85cb010e0a0c23d8483131a0e1c3a382df04861ab432780a90eaa00cc4d04747870e0394071853b0486073c102809704ae15a40138433089515de2b488ac85bf123c2418293091a270448b85cb016217f41c380cd0b461694371875b05be17f427987f5091e12342e586e305261d6c241801902b200bc37d82570e3600cc45b86730c9e1a840a381cf0e8d0b7e28f825b040a019c04b86d104ae1a84027866d09b6142c37d40db8c5a096a066c0870dc60a4c246847b06560c9c1b3891909e61fd43ad848d0906123c27484ef122e1d4c2e5802f0ad2095c201804f01b6))) (q (ReplayFast.packedGroup 6 0x17dc618873a90331e546288708902b0c0c655412d825a1ba2082c10900920412171c51f01d30b8c1704037821200dc07444c592320dec3d1427f923209fc159837b00a603bc262480f830215ca406cb2d0aca1f0a404c68d117d12763af891b096a0f8a22ac4f30fb90f8e24e898d07c5113622684551255135623584d48b131c0c2c4440988120a4a2d5caa9021e16aa04ac0951955201e48e828b07ea0c222fbc5f7188a31423f5c2af0aed1f6e48f84610ddd16a618c85a88f8b202444c47c3966a22f23d6c37b12310d3e0b7817902fa19b41a747a5902e20321b1c4bf0bd101ce039838702360c820f6c1f103da066a1aec36306b9153e5be83e685372e245cf41f796ce13e42a741d9923a1c040fb81d90535067e025819f0335195632a89208f47246414687c48f3f247c22b82b309c9125e49084cd092d09ce13982708f2311743c8469f84b2142c34f479399560ccc656479189960c423c5c919188a17742fc4785923231142ee88b28f032484336880c8eab1f6c4e587d884470e7440682228e8f16d427c85b6812b025465646b19116178435846e78d5a021c36245f38fe6246c428805688a30ed432a41378a721852092c125026d1006151848287fb1ab437342ff8efe1a141b985f284530bfc1fe84010e99089e1168229045a089c228422988a208a412d472d84f6235a38ac5e10b19087e10f885c8c27203448e4223871e247210fc223043d114e4da8612843f114c48b8003043e096a075c1670a1603aa37cc87b11f51bc602789188ddf247c2b484e48dd306f428b440d881a1d32371c56d00060a4a340c68112411a9632887908d3f18140224699876a2032340c65111a2126222fc3610a851146228845f125504a612b8399025114ce13b85328ce709ec0c883208cd3248425783911301198648e84cd07221b72101c0af0e15080610182008cab23bc24789bb0ae1193645c85e79916057a2eac6850b9723c465b45b989e6164e15985768b1f06fc33382a481d7180c07542258fae08943f080b10fea150a2c3c8070b0e21dc1ea458d8cea18522c1c4d30856245a2bfc91f056e1c521cac3950fbd15de179835a8ae7093c029819a87e713341f94543870e26cc12d42a584760a920e4c1c7039215a2042c4bf01090fee1fd892089a7134c47a891c8a5713e448b432782de0c9a154c2a9167e0a7414f8b1912da2d02143c28712310fce1f989208a4705bc4cf42a1837a0a82273c4e71331148648e8917027a081406486d8809b2454026411d89ce047228dc923123d14560bd8858808b206402240a58d5a029227fc815123d13562c68680848b0da41224009912a00221d5c3ab038e1cb224bc92109aa125a24cc9210ae6273424c44fd9182248203ac2f900e912de36885b887370e6c42d449f856e1e9224dc49b12410a4e1498caa891f1e4c490448d82ee05f449088ef09f9120e48f84e512d210e223dc371196e320c2e144798d6a085a20fc8170f25106e0e9825c8813099c2b643f98d6a10921f9c69f0e4227442b843ed8a7a245a1ebc91112410f0e47787a6877719d4494438b807225d21a7c5e70baa19ca1a0c4bf04ee163a193c91d0bda267c418857e864b34f46b986f8861324741f6896707d10b7e3308616858f04cc25f873310d50a4e656833d0d490a0e2ec84e10c42186a13fc919056611843d1427d871e0fcc1e9425189da13fa123c1070c95021604281de846309dc1e841e3837a1fac0f141d583aa247210ec387043a1d32115c69d13721a6210bc5fd0f35082e105891683ff1944490407d8f16095a03ac07d00e9075614583c482bf329430f87690c5e18ec18285570b8e3504698809b0efe03662a68cba819b0e041bd875b0449031645e8564814715a427b40958f6a1ef4496406d923a133411540679a4e1e646988938808b1bbc216402f88f6123c0228667122e019c0078017005e0e2c0364067808a1d6c246847b09e6019c2018001123609dc4df406d8a861d4a033c06700da2464214848f008a199c24689170b9615a433688b508f6165c089800104ae013c4b1891b010e025409a8279118e084406c82c680db123c241847b0bfa0114333891700da24643ad848d09e6138c14a86530cd214840ac81ae80cf123c022848d122e172c336847b00ce165c2d08113014624642b488ac8147123c0228667091a245c2e588b508f6246c043809504f208440af40679232123c0228667091a245c2e585690bfa11ec241806d00ce245c48c84e30a420562033c1af1159011648c85fd091a11ec241848f09d213bc4c682ad0146019c13085a30832146c48b81d5005e15a40628c97174e0a0c58c8045165a15942fe84f312162a541568aa9021e1c3408e8c45053e0a7459a88bd16ea2dc45c58309117e1e5462887090146019c2d1841913121bdc4418ca316ce245c27c891916fa21a46468c9f1976002c2f7834d0bee17ec30f8cc10efe0dcc130848f090611ec0ea802f0ad202ec0248c3109c60db40ac81d1196e100c34287991a3634cc31b80cd1a9212da062c1af03fe100c12b804f042e013c214844f12c6138c26d810d018a22ea10bc0231232138c4b280ef050d07fe48c827504e1033648c8457051a0b4a051c5fd121624643ad848d08f6120c247898d04be16940a7851b122e07542e5802f04ae15a405181af1232) (q (ReplayFast.packedGroup 6 0x29430b872b0b261f8204ec5a30b4a0ed43ad8739123e0e5c48c86c711de02c41c087c70f9a02743c6822101de15a44be82b11236098c257818f0a8a245c0ac81c9084617f448b84af0f1a0e5c0178437088a04ac1e883ab014a0a5c0d4889310f61b0a077c09d0f1a247c1cb8919005e1b1c080851b013a1e34080891901620e0448b8159044230c43e88cc1155203d42e7829d0016043c2cb8a95061603145ba85ef0b4616941da875b0e72247c1cb8c45005e1b1c64b88ef165a16ac5b883db0bea03bc15189a308ae15740c78d250b0234442f5891b19062df4257840f0a8a0c3458c88310e76159426c8c510e8e35243848c3911023134651861f0ed2066439c8397082a04c41e8419985261b5465c88b90efe322c04d8c9f1a6232d431b86851a32033c1ba8d2d0bb6171c2e184750b7e0c542de88a303ee151c43581b71a7903be6188aa901ea173c14e800b021e165c54a830b018a2dd42f785ab16e20f6c2fa8b2d013a1e34080891901620e0448b81590fa233043e687c70eb61ce448f8397188a00bc3638c97132a03bc13181c7031e344448d8c83095e151458c89330aca352427285bb01322e9c186889907a20294418881903521364440840909be2df4651860d19720f9c3b4877f0dee16f404d8c8b0c66327c65a86851a3234cc1ba80cf0b8e176c23a85c3062a16fc4518c5b0a8e1c9c69e81b51a5a1b541fb8d2481df247c1cb802f0d8e02c407c82570de20b5c26d893301de043408583870872099c220843d123612bc0cc832b090e12542f481530da20c442ba840d043a0f720dbc265041106663df85070a4e14dc398414b8b4616941da88ef022611ac1e487c1023306f42f441018b4616941da8739123e0e5c48c88ef00021ff43c1811308d60a5c29187c1106a06dc09a83d112360cac20a835e81f32464169804f0c4902763e88cc10f9a1f1c1c085a30b4a0ed43ad85970e72247c1cb89190d8e23bc058814b195a30c43e88cc10f9a1f1c3ff88030702168c2d283b50b2e2a543ad8739123e0e5c48c86c711de02c4000870308de1e1c3d0891b190612bc04e85690846247c3638397095e1d6c47787a11552043c2cb8a951232151458c870d01ea173c18580c5053a2dd45b883db13260adc2b48cad192e02c46a4891903322cb42b28d11155203d42e7829d0016043c54a830b018a2dd42f7870d16e20f6c2fa883109b218343b48c45174e047440c8c39110231346518cb90efe026c07c82c118b222e46458c9f196a1a1468c8d330c6e033c2ed85c30b7e153c2de40f9896e054c1f6812b0a2e1f7c07c8916813b2aa407a85cf053a043c18580c516ea24641cb8739123612bc2a28b190e1a2dc41ed8c83186200bc64b851b165a02744c9810102321442080c4eb072e0f441e78443088a17f427b8297096621dc43a87f7122e06a40ac81008297044c235826308da1f042b4883d04620a4429185ed122e04d40ac83d107921ba428f8413029621c2118c91904c615a4656875b072e00bc3d089a309ca024c41e891904c615a43e087ff10061ce41cb88a70ffa09c43c1891b072e148c2f68607052e04d42c0824904aa08c43fb84150d420e1c4a048a7907a246413185690f820e0455480f50b9e0a740878a95061603145ba8915165a16ac5b883db013921c63d485288847108c04c83ce8a9f153c48b41998126014c07d819907da1f7a2a2c82712b5046668880f50b9e0a74005830b018a2dd42f78b7107b617d441884d90c1a1da439c8397188a246422183b7163234e42b285fd1a9213dc69285bb0c5e245c5be8747103230e44408c4d194632e43bf809b1a6235042e38475062a228c2a38d3d1a5a34643428cb5193e322c45c855f18b607dc39386ad0ed504062a2825c813b30c455480f50b9e0a74005810f061603145ba85ef0bea024c641891b1a221ce464b867916322e9c2b288bf023a3524418881909b222043068ca30ed232e43bf809b013a2aa40878565174e04740498c831a22311448c8c970132095c37884b70202054c084810710e2082409886f70b7a18cc2ee8c8b0b7e172c2e186850bb6346469980ce813b0f441e78445083a027420a83f7052d0276554810f0aca2c645d3811d0c1634446188c4512320464024804f04ae027405281a9122e2df426f83e70c661bdc2de8c8b193e32d43428d191a66033c2ed85c30b7e316c36a872703690466080811905a5189612b87fd00f903f648d84af04861ab404382470ce60c8c01c84950c4902a607e838101510e861d087048f831f0448d46c78d8e246a44ac05311b11b1e03a891680df01bc12d40c98192145a067cd111a320dd42e38475019e0c12094c679028604a235ec67902510c9e0be866d064e230a08fc11f079d010612d83870082136a28ac1bd0d8d001e35e800688d305f4234851490d71b2c2fe86ad011a097429b83cd0c2e04d422283ce907720ec490485b8262147c0f345cb990617142e54405810e101242cc92109620e440de8980894712d41f1802f0746128a2afc55f188a16f2370c0870e9d14060de891688cb0dfc232831088a7247414683c486bf141c00186e080ff246c03f850084a3114c30c423d897a08f41af82508da70ebc369469387321a4a428c087097116360bb8167111614c42c64843842a245a40ccc45103120ee1d184969063) (ReplayFast.packedGroup 6 0x30ec2a9424b8886092a2d6c7bf0955082e48b8801041516ae2ee89188a7f14fc1c845938aca23dc4544591841e170203dc0cf00f5161e2a98897077e322c2c0cd2702bd153e2b288a88a8b0efc29fcc451899149e1bd81588a470244029838701561372283c3bf0bcd015e3f980568a0326740ed44c5911604da157c17902f619bc2c840179232005c00a82af0989017e02f840689ef1b4434e42c3858622f443f87b70b5113d604e883285bf14dc16f44eb89f620bc1a784e789f20fb2270c3610cad12ce45e86fd01e912763f387e2874b0e9414686f488e7247422b830888df03d44a78aa888db245c32f892e88d3142c05044519242072433441b5911606d221dc37908250b8617082eb0a3d10de45f883085c30b844ae442d864e1a32211c9190ad214fc12b441f84be24a2209c4cd037a128a207c5a9115106d629881b4881b210c2bd43ed96f622a21f1c4590cb10f7648b8b7d09f20f565c2890887a32e9c58c8565053e1f0c0d440f581ea22f443f87b711ed0f260be880c878722ac2b241998bca06620d4c319064e17bc34681a8861705f418543bf98d222021cacc6911050e4663485fa85570aac2df43718f2a17da1b7c79518a50db639d85f686b31cec629430d973a0c321a7cb9d11310aa61548b7480170aa4005429d853a2dca193c29d16e90c6614e800a86231c342d742d98e1a16c216bc70d16e10b0e18c85ac85830c642e740f581ea16b2151c58712390a86273874682eb05d4350429b88a2248214bc693123d0a2624e892084eb1a6449042718ce6246a12ac0130729028e051891e8493139c161423982d61b4a11ac867123d08c620f892084431e94490421d84861b9a065c8dd019505be37c891c81d705bc07540b787220a82045c0b70115078e0bb846882970f8c49040fd903e0d3a062cba70632173c14e80fd018a052a0e9caa9021e13d20dbc605126d063e38d87590089052e0a5818e836b1ab438a41998bde06620c7c289031e22fa0d4c8bf051106664048288831f2dd4346417d81ea173a0a8c91716fa13e414d414b80162dd42f740fd9552043c18540ef923a0e3c40340cf898612c427e40a58c0e0b62050c7f30b2e1d52045c2f5011502762d088ef0d8e247c04e8919014a245c050891b0b4a1d6c2d183b501fa11ac12c852308da20fc2578d4918623444641802f01de330455480f50b9e0a74005810f0b2e2a5418580c516ea17bc0c4817f0ada09946228c970792052c5b387370bba2df434684f916de2c645d382390bea1c3445f8899113e1e2c40c86f70b7a13644408c8b0b7e183465180d90b86172c3b4877f0bb6167404d836f1a3211fc06741018a66256a067cd330c66033a07ec703085a1f340d640f98bda1382077c5771235028604e85a30b4a0ed407e817d0cda148c09a88ef0b4a168c1da87c1014211fc55480f50b9e0a740878597152a0c2c0628b750d1a002c2f78b7d01de2c64386840f061a0d3441885fd0aca245c04e891f072e311448c802f0d8e325c20b8d4902fa17b41e485d309c230c40a58b670dd21f24688873b0dc613e415085b104221ff42db87850a3630e42fd8b2d174e3134306836d10d222e46468883194a327c65c8cb5063e0dc42ce809b1a3218cc69980cf0bb60d6407c8cc081fb16942d1841681f315dc64040a181de17f42d285a3076a1d6c48b809d123e0e5c48c802f0d8e23bc0a88441088a10f420b817d04c619b429185ed0792174c270814b0f8204d437480f9042217b42fe8919016202841e880fd0e02212c365825d000614dc28f861704ea1a3c28d863881fb24644d1892504b6000c07e815881f31ea414b8101052201244a282dd0a3e046c07c41518b4a168c1da875b122e027448f891911de05440be850b085905461da8397005e096423585230bda0f2427087c1026a1ba41ea821101421ea421c40fd870210ea077c5a50b461d6c48f8397123200bc36388ef0886100407780fd0cf2144207ec3b5000209642358523064e1f0409a8533123503be01786b2814b169415c856908d221f204ec8ef0eb602742d185a5076a1ce448f839712321b1c05880ef0ad2054407788ef0eb6074c2cb8919123e00bc36380b1014a063c00087030e36256c0d6891b0d961fac2fe87e10e5203f20c7c91f1232115c15186c70ad2168c2d283b50eb61ce41cb88ef0162044c23585230bda0c9c3e081350f52245c1e883cf082621ec20a891b083a0d7c19583c906f208d437440a581de168c2d283b50b2e247c36388ef0162063c0be866d0a461f0409a8841072e00bc48c8569132a00243ad81d30e720f441e781570882110c222891b014a1b2c321863f035a1efc239832b122e09bc3748101009e0de20c7c91f072e00bc363891901de15a44ca88ef0eb6074c2d185970162044c28580010e06256c0d6891b0d961fac49980fd0fc105461e183bf05221c0c049811308d6182429185ed0f8204d442083d1079e055c22083c9031e0b7407c815106fe103439a86d10d42090c0f18916831f11040ab82a308c2117420687350da218e430786a082030a4448c893105a605444ac40a58eb61fac07e87e10a021c94052861681fb1ce43fa872b01fa185a077c8ef0eb6074c2d18739123e0e5c48c802f0d8e098c00b81130a161c0c3c381ad123612bc2a285fd0d960704382812b088a))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc48c8c4504e2328c30f87e90b5623cc6518d110dee322c06c831f1232003c12f800d05b613cc3f542db8dee322c2d588f319463304050871b1a9211ac6ba85dd055b31142d58c3110c90a1630587550e36107a141c5a911ee2a541fc8aa884e31c1c1df420389f21b0205dc565115603ca033cc451232320c6a48c3b0dee313464583bf194a036464f861f063e1dfc04d85991a321a1465a85cb195632b419e87bf095623e202fc041072e019c48d805f09e6261c431405f998235246418ba702da2c6414f8173101a0c9c2b28b2d00be2a542d488ab07b622fc00585ef069a03cc1b884d900ce35d4693891d1232311435f8c9708fe34441388c5918b602ec3a08c31081230e43068c4d0ed20efc101427188fe34444798ca30c3e1da4317859f1a8234c404d877f01b2238c64542038c5e328c1f8859e81e72e9c48b8b7d170a03c627c882e81df04d43fc40e196ce13aa066c5cb0d09017e305891700822464330891d08ae1ad421284cd121606fc2cb8067072e00ac014802d0936120414481b10ace0e0402f4067923a01041cb802b005200b412f860b00ce1ad42cb850d0c46140c1578259122e06fc26687cf0902246422b871b019a06c402fc05f09b502de1f3891680cf245c0b68b19053e05cc40683270aca2cb454a85a911560f6c00585ef174e22fc1a68041005600a4013860b01de247402084cd005e009c03381bf1232039c05b83450405019e0158029004e182c1568067020e023c26d810306861b443f280e080cf182c156891d008213341cb8067123103be078890d01de0ab2078caa9021e24742668a95072e15945d38b19023a0dc407886d10d9a0f9c61d836f0a7e246436e87e9192e16ac61d8cc1123a11fc6938d11188a1bdc62683951a92328c618861f10ca1da4646862f193e32ec3bf809b1a6235042e38475050a0c12078c91902a606f425880ef0d42090c2f480e7070e193c48d40ef837a12c42f4875b0cde19b4077875b126d03be48c80e7070e142c3a140678dba039c1bd85be808305b458c829f02e620341938565174e2cb40158029005a0044007825f001a182c4908067084a2aa448b8b7d0d1a06a445f804112161a8434d8a9507ce1b44087811d06e230ec1b7853f1232311437b87e9189a0e542e7875b123a115c07787d106f6149c21184b712e6096c148879d09a6174c36e40ef992e328c30f89210eb62c645548565152a043c08e86f70b4635cc66080f11982247458c8aa90aca2a54087811d0dee35cc07980ef124103ce688847f1906322c6a4858081e3096407886eb16ce320c27c8c8b10d203642e58d4905fd03c6660891d15522a54087811d0dee35cc688847f1906322c6a4858081df222c14140458e421b72020c60b005a009c014802b1242019c0df825f08d6010448c8767084a0044007800d0e361e1c0228291122e115c253842306fe033437d87430ca6042407980f106020e1412082e2808b011448e40c791161e6c365898504b901066888ba702da05cc58c829f101a0c9c49080670d1a22fc0d48667165a182c2128aa911ee15944558b6709d60dc448b84f916fa22a442e8c3b06de14fc12f846b0ece06fc6b9802b0052009c38d80410b2e2a5408782990e86042448c80ef1a92031c068886105ca22e41ca891b19060d846458cc11862329406c82ab0c3e0c7c2ee40ef9242182c0338425122e06fc12f846b0cce01042cb8027005200ac3b3871b0e862464077802d0387246c04384bf06c601cc1c3827b0e1e03dc16d40ef8e361d9c1c086fb0ca6246c25f8363070e039c13888ef0e061e9a020c91900ce2484305869d0da2199c212891704be11ac0df802b005200b427187571236021c25f85910082039c410870312e6109c20e872d0ab9039e48e845701dd019e490802b004e097c033846b0ece17b448d4067974e05b458c829f02e6203419386ad16ce1a3445f819916de159459686b5152a16a427583710056009c30582ad131230ec1b7853f0a022e9c35a86ad0aca0ab44c48c3b1906311437b8c4d19160e54652861f1236311448c82430d6a1ab415680e7021e2aa454a8b670aca2e9c043864f01b2037c618810906c2070c660877f06e635cc64b82211a4e245c5be862f09f20c6c2e185cb0d0a019c2ed81d1195616b46564501990605b435a891b0056009c04380df06c2330412186ad02e6182c15680e70c9e04241048c310bce2e9c5b38b19053e20345b78565165a2a542d484eb064e1a3445f898918760dbc6228c4d072a34440cc83710a7e35cc12f8c8b194a187c3b48c970b0e35cc13a85a3122e352428082930dfd161e6a485868bdb1a4404380df0fea0d8414a45e7974e05b43568b6702e62c6414f880d16de159459686b5152a16a4275860b055a262461d88ea8bbb34442e585c50d0a32ec68c88d481cf041c07345d3873a0e3c30943d990160f622e7c2750b461a6a14bc5a110f105ae04387448027247c009800f02d60a5a2e0c6ad128d16fe05680408a0312fc04383630262083c28045bd8d4a24822ddc021003e006412186ad00c10d1e15c87f5068e1f621accc3906b1064e11d8133088605a40c943e7821e2a545548ba70aca2c645be83e689c3138448d42859146151c1428d190b961a122dbc6ad132d16c6222898e84071f3c1c382028243003c32f81208b5f) (ReplayFast.packedGroup 6 0x18421e2c5e50be10c6618c85ee8017002c2f743af9ae618ea1d6cd730aad0ea66ba863a874f35d42e643a59aea155a11fc7d7047e1f62188c3810da2156a170c58904b10a2600d885a836b0e5c2e9416b82d6246a0b3c167036903a607482e084ab1d6c144400f801e0952122c4e90489009e01389208403080448b42d7874a247211ec2a3062108e6223823c8383070411c40eb8b4a03aa151c2c305ad060e2048537071e32ac656833d08120a4c3da852f03060a8c30b8131061f11141e9430b861e0faa081caa9163203d454a8102821b2474233810c854732ac656856d0f7a143a026c04d123d088e18588bc83ab1ffc24e419d923a0ea4229404d833a013427989210cce234424c881d103e044c20c404d833a246c026891d03aa075c49041d585e60b9448c404d833a246c26b81d5044601340ce81690f3e24620eac19d12360bcc1728918809b246c0ce86ad05460bd417881d5074e1e2402641d5923606740ea879f12310c3e269891306110a8e48d819d05ca24620eac19d02e605c41c182e51231024e0498718833b247c1f3819d03ae248448b891903aa0eb41d782851235075648d807502cb11840b2856909fd06760ce85a1126e1d643ae88e4833b0f9c48c8917033a245c127891900a60f9c48e814508b2248433388d10eb61264187858b103e0f8c089808f09c603ea0cec91d08b205140b48573033a093c029849f07460f140ea845307c6148c32f808f12b603ec15182cb10350eee07583ba883f11843aa87e101620e0444a856907f110762d080b10fd10fe61c081c487cf1ab42f0858d123217f43fc86450c520f9c35685e10b1a124c0c7884d07f10f9e1f3891f12360fc448b43e792420f9c33385a30d050fe6089868287e324741d18453028a118403a89150ae50ade0298173056e258a1f3c9210cce1a021eec17f081104861d7812087ab153c42e4245888e09121dfc021003e0064057845e86b72e4c4218b90831b008c01085aa82ff05fc0c187c88317062c0c687c88687006400d85aa861f2474282838f09a60f92065c7f101950c0622080a98e9a02a217fc7e70fc10b96159835a85c713ec07842db8abe322a156cb3509650aae4438616854704fc407857c850b01d44ad42838cce24820ebc6670ed9070e45583dc82db320c479415f91720e5209dc0b10d35043609d81b0820703c416b8b8481bf1afc13840d999560cec65640679872019a068c8ab09f502ee5b783d480cf0dbc2a2405f923e0e5c36f402d914635242a3402b8fea0d843f04029922e2df427c865a804f13cc429400d82da05cc02f800d1a92010435684f51aea182c14b8ba716320a7c40683270d1a22fc596800b0bde0d3414180bb06e2320c26c891b095e325c1cb8d11130e133c66080270fea0a146188597187202dc1b788eb0aa6322c1ca8ca501b2327c30f831f0efe026c2f18d190d0a32d46558cad061e1ee43df886a804f246c020817302da0034356898700be13d42678cc1010e35246ba860b052e2e9c58c829f101a0c9c34688bf165a002c2f7834d050602ec1b88c8309b20e5c688802b004e0044007802d0b2e02dc38583010ea230ec08381d704120dbc0148c3111d634942a98506805b246c020817302da0034356898700be13d42678cc1010e35d43058297174e2c6414f880d064e1a3445f8b2d001617bc1a6828301760dc464184d9095e325c1cb8d110056009c008800f04560a1420f869b0fe61fc43ac87030cfa02dc38583010ea2159c3fc8c3b020e075c1cf86210c4e0dbc014806711d210841514029922e12bc26687cf0e45003648b860b004e05b4014802b02e601045d38b19053e2034193868d117e017c59682830176325c48d8c83001617bc1a6837109b2003404384af1a2206f42c881030b5600b42d08425100a122406f887318621fd41b0836706d2083461c87dd198214241b7875f051235d462288f31a92104c2658c4d1a4a1044326402d923605b40438041095e06f42c8860b004e00a40158173165a2e9c58c829f101a0c9c34688bf1a22017c14180bb1906002c2f7834d06e2136464b800d020616ac27c8a9516ce159455480b7021e30ec1b788f31946187c0af82ab02be246c0b68087008212bc0de85910c16009c014802b02e62cb45d38b19053e2034193868d117e344402f82830176320c00585ef069a0dc426c802d192e003408185ab016e30ec1b788f31946187c084810d070e0a4c65c831f05b6246427181c312e60da4068844f08ba0ab216dc91b02da05cc58c829f101a182c596828301762e9c193868d117e30ec1b78c83192e133c6a48cc11aea1bfa155c0e509b61fd41b08381198230c44758b7d0fba1da41558c8b0eb635246ba85dc855b21444a1415f923605b40438041095e06f42c8860b004e00a40158173165a2e9c58c829f101a0c9c34688bf1a22017c14180bb1906002c2f7834d06e2136464b800d020616ac05b8c3b06de23cc04e8d491a22328c30f81bd099e33043b48d7511d6322c15685dc8207021c25781bd0b22006401082650b7608443bd8279016e1fe41e68387011e1d4c61d863d09be0394081836f0f920d8418186d111e6330447584130d3a322c692809d1aea35240af400d810e2d9c2578565174e1ad44858849001a06f448b400d8ef61b4448b8b7d0b2213e4454885d1876)) (q (ReplayFast.packedGroup 6 0x10b655483c9165a2644213c5650af1108636b83951a7a00b4182441b8836247a20fc3ef0749106e22b86ee881f14dc4a9418b82be062c192421b82be086c19243f987922cb458c856511ee15e2153c2a70f0d0fc64798c4510a906960d2825a87c70a344ad43d587c60f521f7c03d06ca048c36b43ed9a7a048c22f40ad993e10243bf83730d72114c46980ac8553217c01e412382463442005c2a900150f9e15682a8869f034407883ed069d0f8e0c68343045d0f7664b83da879f0b541e743db861a0b5464f847a8013200c00443d3835a106a16dc5af05b5087e23f8d250dad049e093843a831706340c5821e815b00f41d380ac879f320c44d43c38dae0d921dfcd3d077d0a6664b8384830703440c1413996ce04e2124c2490e7a30ec14c41638036007c0b142ad879205f415640898112346c2a843659a860d921dfcd430ab10e9e6a083a6807b35041b2403b807a00ea1ddcd1b1a590ebe68c864886df30ec1b743a99a920ea21d5cd49075d0e566a485c88723240c1f3438587220f9a1bfc4d907cd0dd6481860c86770e44306433391560f6a192c55f07290c562af8c8c861b22e464642a384861a6a09cc30d0271008600c802081c30c34070428980460a220e9c8ef0b0505de0e98aa9021e0a8a0b3c17702cd0c360d083c28617231447388c2833f0514233819e8613222c3cd42f392422314473856e80e3245c047873500e20e12111c9210ec2207427e41a184460482070c0e1034208f2172c9210ae22744282422d831a08b2171cc8305bd028e1d580a282ff05fc2b642df8b8a175216ac54d081108b61a1822d0e91058e011864502c50ade29783ef04b508f65b38b19047a14ac41742ab86860f7214dcc3919161b54466426f81ee0b5211ac91f005e08d201fc9211a22247c6a484f3007e3304414426d922e2df427c817511bd01a6034825a84b31214155892c840f311442a41cd8922248208acb6710ca06341a185ab045e04520cec8f304e206341a1822f105d05d65968174822b045418d41839212139c186417596321594207408584220212079cd4101e5059668d8446827f32ac65683330676113209cc91705c61592091c47f0ec501fe48d82f500fd0486160880c82170aa434640f381360c92077caa9021e08f2054c8890935024e3ad875f0cd102362cd8566809b0cbc19a892a807f34441034035815e149a010c01f00420efc1124005800a1d2c00280350cce053c20c875b0b4600fa01acaa9123e01340028667036a24642308917100e24740a280530d5a093c2fe813b0fd2196458c80f5192e11fc693826f021e1d6c641891b1a222e9c2b586a10d5e2a54062819d01e622fc1b884d9006a01343568667036a1184029891d0bfa093c09d87e9100e051432c814f0d4215ac2d180a9122a148c04983f7084218a407783d2806b0234367810b005e3524618806707ce04843f4891d08c2149c1bd856109da1f44297843d0069048666087690c5e0ebc18283ad0b8e350442f877f0d76048c0c1410b923a051423086ad0cce15ac2d1804d036a201c029824f0bfa04ec3f486590d4218a43fc8135011a15cc0a780a9174e2aa40878b1901ea1abc54a819d117e0314079837109b2325c23f8d271a2216c40498c310c2e0b7c033853b0ada0f9c15b86bb04ae0c7c0908d491022042c18a412380361b8a085ccc1024502a600082590bae18a43fc40938cce1ab448e84610bfa04ec0da8807049e2254291809106fe0ddc36e83f70e6a1324184810b0596211201fc09d053500d648e837d028a11640e6830b0992024a002c0050d5a1dea002c91900a60b943568917049e0014047841d01f60e042b3875d0eb219d41dd86310d3900160ba804d12361ab4490891f1232245c03a824f00a6118401f839705ca12bc17986630cca142c01a875f05ee17f40b283750c8a15cc09c813f083e0de42b484030fce1fc415b804308660fe429d825b0012112c002827b090a19dc33d886b0ed623a43dd826c806b0bcc3328663037e05d448d86ad1242247c48c891700ea00fc1cb84af094223fc0a584e909a6131c2fe80350002044c1dd86310d3900d61cb81650bfa1994331824f00a611843568035027e24f409040358ad2095c2018433086a097c01a843d0c0a1c0c05442f382ea246c3568921123e246448b807508c20e5c2fe856b077218a40b287f9026a175c0898001024215a4179825686eb0bdc03a84610ff204d409083790ad20bce21982b70a76185a0bac91f0c161ab40b4804d1236248448b8075122a09dc1cb84af02e605c43898421079e04d43fc800102ea198c33281130c560eea0bac62902e9081e21383750b8e0e9423a830481e70a8c079419d82fa10b2056c3a5060900fe2fe891d1242247c48d86ad122e24640ce83f10c8a0bcc01f808f040e02b4236403f87e2014c0ce891d08b205141cb84cd07ca093c08683e3007e1fe415b813502420de2179c92100ea067448a891d099a093c1cb866908a206fc3d5865f02761074316810c844703d437e822285cb246c49082f3123e13cc172891889671b4435043158c6a0c5223ac475094f18d404d847f1a49127668c8426862b0ebc6a083150b8e0eb2134c555196e09a224dccb50b39117e3238d3e88a71e6431944478f3234ca04dc09b0c65109e04d8d328813329465d43e79946) (q (ReplayFast.packedGroup 6 0x60a094c2bd02e6010a090c2c30d2a15e45b381210b51049e040810701c50496057836101c504760878349155204e408e8121800a2cb2064cc9f04d1029e05380c882170eec1b283ed0059040e0438241097a0782080c1a7034903c61cb83fa818b217c1df402191e6226c01040a3807a087c1b24007800e245a037c36f11e616bc16d802185320b542654007923e246c00385fc8027094c3c8400780ea001c48c849f0a5a03c400980a304560a5c05885a30b4a049c04e806f095e00841c08159018a06fc4268001050a19e435e8827024a09ec2a1825b060e1fa40fe814a818b004c1dc4021800e246424f80750a5a004c1158127013a00142d185a500de040c69284af165a0a5c07880a3152a03140908aa91982325c0878ba7188a04a40df8663109a2df408586050a1600043818427117e008414286790f8a20c4413812519061ce413d85ab01be30c4170822506fe04040018847099d04a600983b8824f2464003849f024e2472081c185005e04a2078c5b9123101be249869e800f246c0378c83000a17f400986ad0d421994331822b0b4a1a7c6888b2d07a22e9c58c829f0aca1f0c08588bf123216e4051810f16fa10940818371016e16dc0048007037e199c6608c97039225846928769107630c403382db09ad01964508064800f15b40e383cd0c8219dc1c48195000d01be2fe80130d5a1a8433389190b72325c5be85b7021e2e9c69386610dc61b5421280a30206001459683d1174e2c6414f85650f86042c45f83710bfa028c3568425016e0dbc1ba8c83198216dc622806e8027004c48d40cb988a037a009cc970025019661883248027246464180f1093e032c03a80650d9a1b440978d2500260612097cba7000a2cb43668aa90792042c45f8c83136e24642dc80a3152a03c45be842d0f8a032c24f8c3100ce05f40d48371072e344466080750da201940098167020225843b486bb0efe217c23a84a707520c141d2803d1a7234ec43d8415188a0a6a080cd110b7233046558cad067a1efc25587b3188a037c1bf87690c5e0ea418283a5007a217c3bf83cf18621b6a009c443093e12bc1cb802f013a23bc3ad82350026138c33c856902020de413b865d0d6610e4200812f11b60cac14782d102de0d7c48040f18196246403285b91982344400286cd155205f45d383c903522cb408588bf01e20dc44db86c90d9e16dc35681c712c21da405184f5016e0724692847f1862019c16d86bb193e107a0e4c36f12c2311403741c7995632b42b687b50f7a111c29b888f04b106c635d877f10be00f41d28305074e18bc3b487070531059e00987128197325c00286cd15520f2459689b7123216e40518a95174e01940c784930226059c5be842d0f8a042c45f817d035220c46228245093e032c0eb8519198201d4368818b0d9e1b2464180df030a0dfc692823b037a04cc61881e7041a084c3a484cf0f2612a404a418b89de11744aa418588a20bdc1bc86790b29059e0b3892883032cb41fc412983020bdc24a81288303133429281c90725019648d80751232019464b86611a2206c4660891d000a26dc08780a30302247422b83a3005e062c11a81850905062e5d38005165a1b3455483c9021622fc0be81a918620db454a8c97123a11fc3308d111a4e2df458c85b701e202dc2b285b50dc61b541ac85af06ea062c3b4862f188a10820c0c1c7093e060422882f7091604a60948378838f33045d38b2d0d9a2aa41e4810b117e05f40d485b701e202dc37186d506e20dbc1ba8769096e1dfc35d815f188a22820c2c2b10cf1060603a849f123a0e8c266883b038e072432f837907c601f413982d709421fb418e8317070e07a418984850d1626744d2825a80cb246c48c891d00ca127c093406580ca2e9c0028b2d0d9a2aa41e4810b117e05f40d48831188a325c0d88cc11a4e26dc2db83fd0d6203c405b85370d7e22842b6833b00de320a051c0a10d5e1c7449a406f914209c4236817f193e1dfc35c839480cb01d40d8891d1232115c1d184cd0da200bc23282ff048a120c15881c90ad219e4290806d0286028c28882290dea01941f28181030a0b3415f806e85ff1d6c33380cb0d9226dc0b3888b0bc210644ab85a30c42190c32889ad0f6219c4224871b0f2e0bfa228c66908a20e4e1c9865e8363247448c84570746133436686d106f602bc01a890f03610efe1d386d7077d11961298464877f0efc24d44b3848612ca248c153121a12420a7c9210cce053c26c827489bf2484333814f0b7a13662d18418899f019c26744d78d76327c26b803e899f1b6c35d889b0efe327c26744b7923a349c23f84b689af233c64b8c9e899f1ae4267441f8efe1ae424e841e899f0dcc469841f88a6107a265c7690efe12de317885f083f0ea425b439586e6234c31a83a9083e0c12016c395005a0c1225bc03d09370e9418244918da21fa2242c0b10b2e1c7a23acc9f015a146401f446d98620b6a0bfc6bb02fe0f3a167c229027907ee227845d05a20b3c427413d923a1b64239813d12a1020e041864b01ca090c0fd445f910a190c30c43f99632164a078cb7d122e0fe407844478a6e1904353840e886723dc1a7430f8bfa15b437185370c8204c430b83f7061d06c636e81b088430f3c432877f062a217c01e82e308410236402808c884f0484596873f084d) (ReplayFast.packedGroup 6 0x266003809918b230c403d800716ce1424554817d053a1d6c016891d013a159c6228919070212c408c84f9174e006400e8565009204240ac85bf0c3a02ac06a8257129604ac59683c90d1a2df445f869510aa20bc36d80bd02be00b403d875b16fa12c40038183188a1424554817d16ce0a7418c8ba7186211c42fc8cc109f2043c6888d2503e2325c0e0838516321da44578989152a21941ed81d1061a217c64180c9021502f6188869d0b0a251a04cc02d123a23bc02f827b1235022605e81dc80bf12c408c81bd123a027402f897504b6147c12182a304ca09e434e88b504321fe203dc07b1231020e58c80f516ce2cb447b80d111be2df40c0402d817e142448d841305f206f448c8457099a0e8c0c280830ad2050c01680b1013a0f9437a8387059a0b2c26d402d990602fc0038aa9037a246c20987fd096a0be448c877d163202ec5b3817d053a2e9c07a819909f22df434a882f06e2325c2b280cf120a00a4065837f010630c416d82d519821dfc1b98185099a15a40a18205042216ac15c8a950bfa043c3b2856708c608fc4018c450fe2219417180990486073c34e81410d922cb40e881650216349c29a8453007a00b469e83af0112344418486e28133001c0de891b010e1b12041cc83017e001c55481bd1236104c3fe84b505f224643be8b1901762d9c0be829d174e03d40cc84f916fa1a544178371074600bc64b8565019e241401480cb06fe17f40c284cd08ca021c660845718620b6c16a8c9f0efe0dcc04c802f0746246422b80bf000e06f448d84130ffa12d417c877d1266061464b8c83198202c404e8d27010616ac0948303188a32ac43286b90b86234c2ed810a8253001c0de891b082612d448c82f90ffa1df40588083013a17f40c2802f099a119404383a308ae0444084815900721c2c1bb8243048208dc29d80330c2a095c09a87ef04c6050c036815702260a9c13e409981fe138c0458143040a049c074824103ba026427241278a52101c1458049035d022e201828708460b1404540838ea6041c108830304f2020a088c13d04b6053443640ff8b761202067c0bf1236104c2fe8765115d02fe48c82b3005e15dc48d408b8352136a018c1bf037a25c40dc81bb124208843ad891d07e6093c01880b10b46169432885ff098621bc02c8918806306f4490875b037e088448e83f3028a093c100808f08b206ec0dc89190ad2014c2b582d7122a095c201895b0336010c01886450a7619fc140888b09c60944366891b026a07142e080bf08fa04f202cc24f123a051422c80050ad2014c16b891504ae256c0cd80310c8a14ec2fe888b0e2e25dc12840558d6a04da01bc18d0686082a012c9170b42009448c85b9123500960128035123100960128361123500962d28025124211ac01b86970d22165c0d581bf0fa61f543e880b100aa016448e891b06fa0e3c01280370a3e0cb42d2892108d600042cb81bf01620d8c04384bf0116096c1c380e30306095c15d875306620ce411b80410aea113421a40598a3e23bc0f183b50e06033c2f48517070e1c2c0c386410c7a0f4a02ac5a5004a248423587d30faa1f4402a88a501fe078c381873900b103fe073891880b31c3c0c887a680ab00942d281ab0fa60154073891880ab24841da848e807711ac4904037800e0a0a012c9170b2e168c09484d301620cb42d085a5036a069407f81a50b4206d42cb812909a602c401b84f3000e06f428a84b103a60d141a585e9004a0e1c0738918804b0bf417d84b10e16136c012838d129600ec0c180590a3e039c02a40ff924209d448e837d035a17f448c80e70dba115c1bd825b09b6020424880ff0222013c36886a10486049c430835d05de14f20d6c91d020e08a409e8918834b168401a8918830706e44b7412982522462096c6db034904a62d0891b025200d448b4129816204a449087d30a0a130c17285970b42168c2b885a5076a0d8448e837b0bfa0e743ea87cb0fa2245c073812d0a5e0f6412d8473088a099c4bd82910e221ce40c1412d848e12cc4874129923216e448d410b8c6a042a052c35b04d101ee2dc891a80c319b4052405f8a3e08ec0968060806f00dc49084f30252017c01b8921072e12c427988370942245a01bc91b006e16e448c4037923600dc1aa82f105ea04a433c84430b1e06d42184037806e0dec48c4037815e08ec48d8361010e00dc11c891703d204a437684f103ce23f409380e3035a01ea0f3c91b0476021c163891680f708ec03d834103ce096a0d6c66711a206b448c41e98eb602bc3af8129124213cc48d87ad0dd9079e28e853d051106b61eb84990a0a24741ce84d3059d04a61598918816b02d4094411f835a248203dc07b01ce246203dc11f00f6079c48c411f823e12fc48d411f888604cc08f82b480f70e741cb8399124206ec477875b0caa01ea0f3c2b3001a1b920d0caa9021e06820ebc1e503b6130c0df85048393214437941c78eb624820d6c75b046106a64b98386834b2d9c0d241a7837a245a08ac4b111ee2d9c48b8b7d0052046408a41a591360f5423641a389821b2c12e85eb081906560688166830b245c26687ce8177245c27c8b7d16ce05f414e81510175060e0d681a282e703d45968565086502ee07a80ba82df246c13b84e082cf14ac484412f96ce05f414e83c90d1a2cb458c856511ee)))) (q (q (ReplayFast.packedGroup 6 0x2c6414f8027000e2d9c14e8319101a1a342fa85fd0aca2cb409a891f072e320c6888cc10ad2144420d845b076e349402a8d39152a16a40ca836d12c21da431781a5007a217c3bf86bb01a2019a062cd3908160ef4379816a81871d7c003806308aa0e044b9840301b5024e17c82f7122a0e5c48c856908c210d2009c9870026246202fc23b0bfa08dc1208243045a145c13c81310ff218f436a4013829a04845d38027000e08ec58c829f16ce0a7418c8c3108e2004c05388bf06da311442a891b123e13bc11b824109623444660891716fa13e408c80c510ca217402f82430ef5017e554810f00ea03d416c818104062a54230839b00a6093c36d80c30b2e1fcc2b481c506ee017c20880931a4a07a20a6cc83188a30c4003823b1632245c27c80c5113608ac36d40c5800e12c408c891b123e004c27782410189048648b8c831236311448f801309de001c12084b102320314013800719820b7c6188ba704762c6405388bf10aa0a7c5b3829d063211c468885f911e608e416a87690efe028a062c5ab04660ce43a940a7800e2d9c14f829d0d19015e0138cc102fe0312009c027000e247c1cb814d12360be417b8c830336349448e875f192e2e9c11d8b19053e2d9c14e8319186211c42588cc100ae1a3445f836d0242004c69c8d3b014e21ec36a86e3047223cc35d877f188a080c09141219862081a02bc29f01ea20341618aa90a362a5415c805680273114641819b1a4a325c6188d1100422e9c2b2801306b620ba009c007123e0e5c0a6891b05f20bdc11d8b19174e2d9c0d68027123e0e5c0a6891b05f20bdc11d8b19053e06c42bf851b12960ae45bd8121002617ca0d8cba7000e2d9c4068202835b2aa407a81b10d2a15fc0f34121952a0482010c02719821b6c1388021055606b20cdc19b122d091e1c08776804f247c48b8027123503163bf82130189039629d853901c9028e688849d094e028c0d2412d96ce0d3c0964245896a1b8211fcba716ce080a11ccc9702d908d6099823b0e6610fa119c2e905da12ec4a4894283eb093c0fa80fa846302c42cb870a816f2cb405b422b8aca2df45d38b67105e080c09080f5152a140c55441238db6226c64f86b906d6234c0d5863502460f0c0d242298efe0dac0f1422582be0f3a10fc15f079e1dfa0b6c39102d9078e688891d1a4e11fc0f142199906325c1bf4203922e2df4101420b8d2a082a109c6d50dc62272108c28b08ce0fd4409420b974e20ba100c14904dd01ce48c838700e6260a081c51f0206250a0fec67f0d3a06fc121838a81a32c6414f880d0aca2cb42d480d104d9035e48d8087123211841cd856901160b4c13b80d7064507c648c82b10f4507a6641802083c718bc0f141e792962dea0f1c2a90349074e01e81a4824f0e040938918829f001c0a741cf800e137a0d7c00711fa24820d2c1af034a0eaa0e6c7f312bd072612185b301c5070615982b90fb104e61b5801308e900ae1b0802a80c3018449040e181c204e20ddc4cd0ef1062e129818a813302643c040c9819212320a9c153124106e620c8920832b2d9c0ca41998d1a066421b41b1963205ca09ccb2d0e7e04e20d7c305075a004c1d2408980260222062c013018906b600981b08357004c267402180260082037c01300dd02b600980ac8353135449041a580260ea201fc013007d066e00981cc804f004c0134191855e248207cc0f91241061e2c789208307004c41d4159802621620a5c013029503f607e892082af004c24b414d80260fea0a1c8af1241050620b8920826f1fec490412b8a122482094c0130855046e0098686822b138c490410b8f0e2482078c6a3124103ae2d3892081ab143449040cf903a2482064c821124102fe4768920817b19bc49040ab902e248204ec8c9124102664118920812319b4490408981e22482040c90f0b7613da009c013123d01ee3a7890680bf0e041bd87dc805f10f41ec40138026245a015c7f500561dc43ee40139232004c2dc891a8027004c48c402d837a06bc07f4013800e12c401785fd037a017c016891d013a1d6c0048281031e159c271843f0ffe004c44588af00f607740f2813502560f2c1068081052a11ac12f891b06f21dca040c81706161a6c48d87f704d6117c0e489aa80f7090c151869d08d603ac298847680bf17f403d875b096206f4016891d013a017c04480810b7603fc34d84870ee60a52044c091186201ec3ad802d123a02742b38c45000e0e5c02f824b021e14245548ba7115e2a5411e86db16ce05f414e8b190d1a22fc35f831908e20dc401783811232004c2588119198213e46888d250736060c1d08565165a084421e844116fa04542a585ab04360222048c39700be00bc03d875b005a247404e85670702246400985090962001c08c81bd0b5602642308053049e03ec48d8091010e15a411989730116096c3fe82e705d612940b5836912850266618807b0eb600b46228007072e017c125810f0a122aa45d388af152a08f436d8b6702fa0a7458c868d117e1afc0af831908e20dc466084f91a223494596856516fa0454044c30d0ba210243bf885f05320b8c64b876903a2042a02fc07b0a12001c017875b005a247404e85670702246400984b1037a23bc04c811b00be056417380ab0256060c106821301d215d41208089095902ae20182771235) (q (ReplayFast.packedGroup 6 0xa743ae817b02f2023455480f50d1a311448c8261111617f42b28c31123e330425a8c97174e080c45f819916fa00841ac8695057215a40508c8301da24140ce8011025a02b410e879b0dc5008648b8027123e001c25a80151a4a168c3ae8567123205ec0bc808d031606f427c8b6716320a7c14e831918622aa434685f5188a0e041308cc116fa02ec1b688550042131c028823900462c6407a8007047d008e36d82250efe0dcc0098ba7007e001c25a8119037a246448f846100a6093c0fa81c501f621cc060808f01ad008601385a30eba159c6228c31163205ec0bc808d1552001c07a8917123e005448e8d2504c217f411f86db0252009c00381bd096a052c17b8ba7188a30c458c8aa9017621545b3829f053a0c6434685f506da2df464b8919031613e4006888b198213a40118461089e10a40c0821b10ba0e140168007096a06f407482c910e6081437482790486025c225802104ad00b662c822510ca1dfc1b9831505c6004a011c4e9000e06f425a814b05ee03fc48c818b07022aa401180e9040a1ba404f80970115008e5d38027188a30c458c8007017621545b3829f053a0c6434685f506da2df464b84b509f224646608c5910ae091c0af8239044a0604016877f10ba008c4328293062a04e2028c08705d20bb40c68343020500fe0c0885d10ca0c5417140218a76258a00ac027123e168c3ae85671232245c0c58007037a003444585fd099a0e8c22b80150042246a00acd27007e1fcc02a81c1123604d425a81570dd203fc2748014807f009c2d1875d122e13346228c31000e2d9c58c829f053a05ec0bc808d155203d43468565120a065442a83190bea0db40de85fd1982246c25a80ff174e08fc01481850db601942d58299044a21943bf8373062a0b8c0094021804e003428c85a30eba159c48c891f08ae0e8c48b84cd02f605e4046818b000e06f427c8b6716320a7c14e868d188a0e04130888b0bfa15946188cc1096a055c07f8ba709d208ac45f8199030a0d6436d85ab044a08e43bf837300422a543f980550382005413c4021804e001c0de81850b562df420982f7174e325c1d184f9021e2aa46188b6719820d240148865062a0b8c22981a5007a05940e88b2d129608442df401581d2049a009c8d30c6a0fbc0d24011833a0dfa006c91b122e009c0068597152a1684554800700220a9458c810f16ce004c04381e5123e12c400a814b16fa0b6416081a1064e0c6434680ef02ce0d34618836d174e08f40ae808909d213bc0ee8c831a22330427c820d02b22174062822d1a4a01ba00ac013004e001c04384b100221d3c00686c506f20cfc1498cc1192e005464f86b91a22165c54a82c10b420684193831916ce1a341528b1901de059c1a68c3106da320c4b08769021e2aa45d3823d00ce1aec3bf80a2802b2e9c00685a10b2e001c61882a5021e2aa454a8c83000e08f416d8b1916ce2df416c852b10b900460de8916801b00340de8916801b009c00384b1123e015c5d380510d6a2a541608b67053a0c646188471054a1a3445f836d1906004c04381e50296018c033821906b21d3c3628d111982003400a801104ee1dcc03587550b56325c15c807d123231141f0828d0db6008448e83cf1a7234ec3bf887b0dc6048a006c027000e247c02b8ba700a21ad454a82c116ce0a7418c8c3108e21a3445f836d0112320c6888cc100ce08643b4800d05aa1dfc0f18c97193e00fc6558cad067a1efc3d9809b034a00f442f8d2502b2245a031cb1905862e9c0038b670405003648f800700ae004c04384b10e9e1b1461880510d6a2a5464182db00c600346418c310686226c62286da801b096c03d800d00f101ee48f8027000e02242748013010e12c43a782a503ba07941cb8ba716ce147c12d807b045e2dec035832907fe21741e383670eaa05d411389bc80c7063444d8c450db5015e013800716ce014435a8a9505820a7448f8c83010e004c2588d1119821d7c17b82f9192e015c2458063174e0a94362874f0b562c641bc8c31014e24dc00688bf123231140cc8aa9120a03bc2b48855021e100c070862d033a08e436d82930d761da444d877f193e00fa02bc057037a245a02bc2f905ee247c1cb8007010e004c25881dd054a1b143a7811b1862003448c8569080618b4149891f072e1f6c0684051923e001c04380130962069c0ee82a50d8a1d3c09a8b19053e30c402b81a7000e021c00984b103ca247c06d8013000e021c25881a703ba247c3628093078e10f422082f905ee24541bc875f0e9e07941cb89190ad2118402881210fea030c3ed412180a2247c2308397004e12c419081610afe13bc49b85670702215c20181550499036e0a580db0c0618043028027126e159c1c0891900a607d448b40db800e004c04384b103ba04d4152869d0c521fe202bcb2d101a17f43fc863d00ae0be41bc800d0dc6036c0138007010e004c362837905f20bdc3af84b10e9e079427784e900c61dec2b38919122e0e040748569009e100c25c861d03f60a1a06dc0d11231015e0098027000e021c25881dd026a0a943fc863d16320a7c5b3829d063230c434685f50aca1d3c0f2891f19063444660808902962e9c27784e902ba22fc3bd836d1552245c10188f7041a05641ac8067005208b40628d251232325c11c85af0ed218bc02b40d1992e) (ReplayFast.packedGroup 6 0x44355829100da1b342fe854100c2018a007c05f002900060848919009631141a18565003600645be800516ce245c27c83c51862247c6608079155205f464b829d00a205442fa878b174e22fc42a816d0002005c58c846f1906080c1f8800f0c1605c404680d5120a349401480c4801f245c48c80790686325c00d801916fa00145b384f9078a30c4554817d053a05442fa878b188a2e9c45f885502da005c58c891f19060fc42b2846f04063304084804b0002004401880510bfa0234482802910ca00846928145001e035200bc0790212245c48c804b0002136c0588051049e0044140891f02d203440cf807501322472000c079123201bc2d280110b46015c2cb80b1122e014400d801d0a460424140891f1236005c0198171122a0004089803b012e02ac33584d300b100ce6188c4500f22e9c0028b67123201bc2cb8a950342080c36d8343123e00444458917192e006c00c8b7d09f20f14554817d053a05442fa878b117e21540b6815f198216942d180570096042405884dd0702014412784610502159458c890500522194019850b0042025c69340338fc21bec02e80e503da01f40e4883f0895005e11d8824802b02844bc4011923e00146418c4503262c641a18c310066330403c8aa90176325c42a88f3002201e455480f5000a2d9c5d3820280231b6c00a877f1a2200cc660834318623114002891f03262c6403c8aa90176215400d8b7d16ce245c27c83c5053e0a740a885f500321e2c48c8c9702da1da407a8017123a320c69280a310be18d40d2803d1a7234ec43d821300221b6a019c017123a025c48f89191236245c1cd80b5006a0e0c0b784e104ae1ce413085410111005e01985a1122e247c1cd8079016a02bc1278919002e01bc470810480672df40028b67122e13e41e28c31123e064c58c829f053a05442fa839b003a0d0c00d8aa90212011c05d80f5192e0db402880d507022464622806f06f6148c42a891b190602c42cb8cc111e60e4400886db002a035c1cd89190ad21164019805b12960a343b740d78e1600ac04b822881ab245c48f84db03e2100a068c7f5134d033e03780fa819b1ad42fe869c81930e7c30d40c590ca0086641846d11420b5406683dd0041000e00183b08187000c08f406180060182060c00303ad02fe00181a8817b000c17940ad8006088a055c00305c9029e00180f28083000c02040a18006064204fc00301f1027600181868137000c07e40998006088204bc0030131024e00180c88123000c24c408d8006050a045c00302a50226001814080fb000c2ff407b800604da03cc003025501d60018295124101be001811480db000c085406b800603c2032c0030371018e00180ea80bf000c06a4057800607fa01dc0030075015600180ce80a3000c0e34049800602fa021c003017900fe00180aa806f000c04e402d80060242013c0030505008e64b801480430dcc009401196ce245c5be84f9041500362fe82671122085c23c83870a760372003c45f03d5000e003891b010e000c11d82c7122d000e48b8027000e06f40088b6716320a7c14e8319001a222c2fe8c31123e330400189370a8206dc244891b19061d7c3ac82550bb221cc12284131352134c02a840f02a207cc0f78037192e2e9c48e8d2503662a542fa88bf0a320764031836d03460d640c482390dc631140d540038046000c622802080472e9c58c8aa901ea001c5b382028007009c0038b6716320a7c14e868d174e22fc6188c4510aa008c1a18cc100061b6c10f4023988a009c48f800712362d9c58c829f053a0c646188aa90d1a17d403a8ba7117e0db41a18855047206f448e84cd09460bdc12a8d270036006404384b50aca003448c845700462464024891d004e247c003891b16ce2c6414f829d063230c434685f5174e22fc1b6834310aa08e40de818309d213bc1d18d270212325c008800d111617f42b28cc104c601b42348a95023a1b6c64182250efe048c00d8007010e12d40de800d0f260364371894311220bac0ad8116804715a40458403070201642b38b2d02e6165c4c486db00ca219464183dd004e247c48c8457037a133425182f702120d0c00d8019192e01d46188cc10ad210ec04580330702159c11888150245000e48d8027000e06f448f8c9700ea2e9c6418b6716320a7c14e831918622aa434685f5117e0db403382190046133425182f7068633041b584f9001a222c28c80031232311436d889b16fa327c35c8453034a00f40b285db0b86219442e8181122a0e6c4a585690806010a011c343004e001c5b38b19053e0a7434688bf186200344458cc1123a34940018c450245000e00d8003001a001c6558cad0dc61ee43df85df042e068c1218872804300840138cc11236001c64b8b6716320a7c14e868d174e22fc6188c8300ce1b6c00a877f063217d41b68219096a00b4013891f000e325c61886db1906008444d8c9f19822d9c58c829f053a1a345d388bf00ce00543bf83190bea0db410c8373037a0044006888b0bfa1594266818504aa0a4c35c81231a4e146422981a5007a05942ed85c310ca00a4482859700460732016cd2502320a4c09140238bb20152010c91b123e001c25a81bd031a0d0c28f891910e6062c02f4015879e0aac35d40119236009c0068015123a14646928007122e06f45b38b19053e))) (q (ReplayFast.packedGroup 6 0x246c04384bf000a003c27c80510002000c0e78b67155204bc2b2808316fa0044693800d002a00b4021891f123a0e3c09a858d0a1600ec03583df0ee9005e20281df0f5e021412082150b562e9c42e836f019608e400b891d071e1b8c09f85df042e18f41f5882d028e15ea00bc6bb155223dc454885d002e11b464f40179a4e233c1b980130d72330448c8035027900560df8001165a2aa4156800b07ce159458c88f706660d341b8810f1906246c12186b50b7604945d380b7152a16ac660836f188a08e406588690041003648f891d071e349c0088001165a001455482ad00160f9c2b2800f163223dc19980510006073c097834d09f2020c1b88c970bfa246c25f8087190602ac1f980170036072c48580b7002a003406589610d7611b464f88cf06e6006400981070d720494660401b80060144055891d07e6247c1c7801100022cb40028aa9055a002c1f38565001e2c6447b8333039e04bc1a684f9021e020c1b88b7d16ce325c48d84bf010e320c00d82430d6a16ec54a85ab03ee0dbc0658239174e092423683cf193e003400c401b8006349c27c800f000a320c00a400d8d6e1aa40248051195632b43718095066e1e3c04d88850056003200ccd271236233c1b980130d7233041b080af123200e40884017800613e40078005123612fc0438c830b8200560008b2d15520ab400583e70aca2c6447b833300a2073c097834d021e020c1b88b7d16ce325c2fe891f174e242c05b856b152a00942d285a30492032c6608057043211b40118091193e1dfc41c883f06e6065c3cd856d0d72004a008c0510006073c48d84bf010e247c2c881bf036a026405584d30dba2462001c0510bfa246c25f8087002204c410780150006025c0a78591018206fc4ce80930225005648d84bf010e004409885c1001e17f448f891d071e0fdc0b187f9002a2464013868900890056007891b0002247c48e838f097e021c00881310b82099c1878c9719062cb40028aa9055a002c1f38565163223dc1998c310bea13e42fe83f702c6007c00d83d9088a185c29c8a9502ee24241b689611a22043c5be82a100ce1aec18f8b6703ee0b6c5d3831b003100466418001165a001455482ad001e2c6447b856507ce0ccc0e1801109f206bc041801500160d341b8821916fa2d9c45485971a22325c48c8c4518621b6c011831f002e02bc01a8ba7019a0a4c42e812d0da2327c3f488cf0b5602a4051401780a217f40464015988a037a008c001165a001455482ad00160f9c2b2800f163223dc19981c3069a2df40878c83152a0a841b8801500022cb40028aa9055a002c1f38565001e2c6447b8333069a0dc46888c971906247c48c814f00ca16dc05b891d1a4e009437186d506de11fc660896111e61da435d8c310efe16bc42f8213002100560658219002a001408780010aca003c58c8a9515522cb40fb8b670542344464b85fd123612fc0438c83123e3114450846d0046327c00b8919063e33040128361015e00d41498c31174e07f4467818d014a028a00bc00515520004596810f001e2c642b282a11a221da400b4019992e327c23d81e2802b001408780010aca003c58c8a9515522cb40fb82a11a221b4400a8cc10ed2330400bcc9719063114450846d0046327c3bf8017067a1ae405140178b563114618886505c6028a00ac005123612fc043891f065a0d840578919006a0acc1bd87e904b609ec3878657065e0cd407b814905e20b7430e845d089e013c29e894280231b5c053400f80a217f4002891b097e021c48f823b0266110c04e81b5122e08d42e08919029e073c0d7808b0276127c48e80e70a661b44397853d0a2601c412d400580f2168448d8361000a17f424485a100ca246c1b086cd097e021c13d8277001e0052002c70f0cae00441a9835506ae247c2fe84890b4201941b0832d097e021c0f086c507060104217891908ba113c002801501c6034c02640158b420194002803901c600443a7806880231b340df867e801f02cc46581bf0d89001640280510a8202e438d80be8003247c48b8001001e168403c891908c20acc48d8087097e005413b827b0022001428f839b016616440ef825b078e0ecc2b08563122a0d5403b401592360d8432b807f05e20d544a64011837e1b3433f400f922e093c0008005123e0e6c48c84611236021c25f800f002e2464007891b122e12fc0438053123e11841cd80510002005412d80111a4a006448b89191236021c25f8015002234940a28001123e0e3c230800f056e1344264825b012e000c029824f00a202c42d285a302261a7c3818549005e0c0200cc06f01aa25cc1a38072802f24740738145071e14bc28f825b021a0fa409885e90992134414681db133607e420182410202223200ac097122e001409885e90b8206fc04981130ad5004604b8919001e246c029891f08c20144000825b04f609fc0088d110132063c03d81130fea01bc100870e8023000448c800f04b6247c622827f00020a4c64b8c311552001448d8917097e1cdc58c80bb10aa320c48c800f0b5623cc35d8b7d16ce13e41e2817d053a05442fa836d12c2082466087690c5e1dfc42f81d2801f014c48b824f011e10740674001923e000401289190022246c1b0828106a2245c01a85fd100a014400784890071004648f80011232245c01a80250096) (q (ReplayFast.packedGroup 4 0x340df891f002217f4002891b00020094009891880032474005800d005a010c693801100062df427c800f000215940028aa900a2073c041812f16ce246c25f80870012247c073891880130e1c00a850b09a600b4028800900a217f402a80ad017a00dc41c883f0896186c29d839f005608c43eb40098076044c3eb800910561632004c0510bfa02f40dd8037107220fc0644007818600dc028803f017a02640218009013e17f4285818f0112044c29881d5000d004e05784bf01ce00d41bd808104b5002e48f801100160e1c0738918801700340df891d1a4e0044000856500a2000c0e78b67165a0014554800f163223dc5be88a9055a002c1f38333025e0d3427c810f01060dc464b85fd123612fc0438c83002a005c1fa83c103be021428f85ab174e21741b780cb04720064000800f000a2aa40288003039e04bc64184f90aca020c5b38b2d163223dc5be88a9174e21740658011192e17f423684c505aa327c2ef86e3119e0dcc00986b9198200d448c4019952a09242368023193e00646558cad0f7e1ee40634019919e0dcc00986b9198200d448c40179236021c25f8005001e13e402880010006073c5b38aa9025e15940418b7d0022349c0068015037e247c48e838f165a2c6447b88a9055a002c1f38333069a0dc464b8c83002e) (ReplayFast.packedGroup 0 0x122e003c0018001018620f441f80068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400089060000840a00000000000000000200040100004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400089060000840a00000000000000000200040100004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400089060000840a00000000000000000200040100004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 76, 86, 101, 173, 175, 182, 187, 205, 206, 212, 215, 219, 234, 250] 0x4000400089060000840a00000000000000000200040100004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
