import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18ff1862e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xbe15c29847) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e434859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x13a2540e815)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61742d84b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce19c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x112a23)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c6589b)) (.fork (leaf 0xf21dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x63e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62744d893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14624c41803) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0xd219431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2b44682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(finish h)⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x111197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5602c)) (.fork (leaf 0x14227c4781f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd219c32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b63346588b)) (.fork (leaf 0xea1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023045f8a1)) (.fork (leaf 0x10aa13) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11218f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b452825) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742d855) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc35863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x610a212422843084)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ea1e43a865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x202384688a1)) (.fork (leaf 0x1021fc3785f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1a626c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x10615d) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e1a1) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c861) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x14227c4b81f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842e821) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x107151) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13623445883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1a432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10d18f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239452865)) (.fork (leaf 0x18628c41803) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1b43584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10614b) (leaf 0x7506a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0xca18c22825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3746d89b)) (.fork (leaf 0xea1cc32855) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2bd)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da39471865)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5a034)) (.fork (leaf 0x17e2844f81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10613d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xda19422825) (leaf 0x12789e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109147) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f859) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e478881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45683d)) (.fork (leaf 0x10915d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xde1a433847) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c871) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642b855) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10a17b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123816))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219422825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe15c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d2394628a5)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3686b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10314b) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0xea19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f45682d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d877) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda19426845)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bb)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239471865)) (.fork (leaf 0x12622c41803) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda1ac32863)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43685d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16228448889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c434851) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f85d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x11318f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d432855) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10e1ed)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10815d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d452895) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c29817) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043c841) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238440861)) (.fork (leaf 0x15a2ac5282d) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x109151) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c638a7)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b454831) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61cc3583b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee19c31827) (leaf 0x129822))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a473869)) (.fork (leaf 0x11018f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10714b) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0xea1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10e195) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45689d)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x120810))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee19c2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bf)) (leaf 0x17e2dc53897)) (.fork (leaf 0xee15c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ca38c62865)) (.fork (leaf 0x18622c41803) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c428831) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ce38c63867)) (.fork (leaf 0x15626c45883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x10d197) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e22c456831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c71867)) (.fork (leaf 0x19226444809) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2581b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x108133) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca21c6cb1710310e2e0f4878d0f0d0e2657a8ae087031e7c0e8437f851e2eac145435786ae226a1b8c425084207621b4cac106cb081c5a5435d95de2ad4599435b80122afc5868b3886b32bac5828ae686af20ec41c832e86872524600894c866f2bd457c83e48663291c52481d0865f25644a981de865b185c11c8286836306c452481d086571a044ac891886530cf40e7432782ae05640ec432596a226940de89a886470e1c1c481d886434004808429b853638ea18fc29b1c710c7614d8e36862f0a6c71a4315853638ca11fc23f1a9d0c4e11f8d4c862308fc6a5430f847e3522186c23f1a8d09361268d408613093469f4307849a34f2180c24d1a750bfe1268d3884a3094469142f784a23482178c2511a3d0b9e1288d1c85cb094468d42e38016344a170c26519790b7e1328cba85b7099465c42d984ca32da16bc2531935097612e8c8a85ab0974644425f84be31f2133c25f18f5093e6368267049e317a169c26718b50b465a28692859f2d0c18a4099967e0262166c9ed180e27c2163cb531626233453d42af815e0ab624981488557262450f89ea85531c9442f42a78782073a151c1e70d8e25fc35d429f9ca2233c729429b9c5e0004718427f9a4a1e646934277840a2d2a0d9cb43049606ca137c1490056053a136c1e712fa26545a88091011509861d584210606106a12dcc93192a09563688b4c84a3345c0f48d18849b34d469b824b8f422d4a121cd25173e349a11fcd4304063512099cd031a02335c5cc4129826633b2005c00b19fa33b40a0800b04c6099467e8129195a32f4667800b04ca094c67e812919fe33946738cd7199632ec1368caa828333045ca8cc2825333b46518b871949002e137812904ca32fc1318cb104c2328412e8c910282090c125824d04a208fc005900f201a3082005c00b185d08fe11f8c3c84a30954623424d84a23152125c24d18c9090e1218c748283096c641412984ca098c129825d04be334c66a8cc1198632f46568caf194632746458c7d0282093c1258c5d18be3164626812918950506636814118cd09be132826304a633a46758cd704d6333c65e8caf04db326c6498b81192909ae66b8cc11722330a133c26718920794625426784963132132ccb303fe32d2131c25304c2327a129c26304ca094c127824b18de31c46348c5d18be316462681271895099612f8c7e84c70974646426184c2097c12d8c8084c30974647425f98ee000c63c425d990a079c643425b8486094c6394243849a090c631424d84a20934629425184aa0944622425584aa096c806900b183d096e0058c2c84ab08fc61d42538486093c6304243849a090c628424d84a20934621425184a2094c80590091839094e0058c2a84a308fc61c424f8486092c6274243849a090c620424d849a093c80490071835093e0058c28849b08fc61b424b848630fc125824d200a400c60b424d80163092125c23f1865090e121824b200e401460c424b8016309a121cc35047f2d0c618400b967e308a004c00917ae002a11ec00917aa002a116c00917a6002a115c00917a2002a107c009178e002a003c009175e002a002c00516e2001a101c00516de001a0ffc00516da001a001c00516d6001a000c00116d2000a0f4c00116ce000a0f3c00116ca000a0f2c00116c6000a0efcb4516822d720eccb43167e2d6a0e8cb41168a2d620e7cb3f16862d5a0e6c00b167600220e5cb3500150726598800a838f2c9c00541c5964a002a0e1cb230015070646e8006837f236400341bd91ae001a0ddc8d5000d06de4698006836b234400341b1914e000a0d7c8a3000506b644f80028357226400541a78f6a001a0d1c7b3000d06763d8800683371ebc00341998f5a001a0cbc7ab000d06563d3800683271e94003418d8f46001a0c3c7850005060e3c0800283031df4001417f8e0a001a0bec703000d05ee380800682ef1bfc00341758dfa001a0b9c6f7000d05c635b8002828b1acc00141438d5a001a09fc6ab000d04f6354800682771a9400341398d46001a09bc69f000d04d634e8006826319ac00141298cca000a093c6630005049600386610009048e003865f00090486003865d0009047e003865b0009045e00386590009045600386570009042e0018655000103fe0018653000103f60018651000103ee001864f000103c6001864d000103be001864b00010376317800881b318ac00440d58c520022062c6010011030e2ff8008818316a400440bf894a002205ec32f000902ee195800481730ca400240b7864e001205ac325000902ce191800481430b94000409f85c6000204bc2e10001024e16b8008811b0b540044089859e0022043c1cd000902160e58004810707240024081838a001203fc1c3000901f60df800480f306f400240778302000203ac17f000101ce0be800080e3030c002406f817e0012036c0bb000901ae05c800480d302d400240678166001202ac0810001013e03f8000809b01f4000404b80ea0012023c071000900be0378004805b01ac002402b80d20012014c0670009009e0178000804b00ac000402380520002010c0270001007e0028025000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb5a283c4ef19550a7e14f8b528a0b051c0e888eb13d5140e5a5821500ae0d92279c14715bd13be65180b1194913ae6808d030ee21dac0ef44e99d3a3ac47598ea31d4a3a5c5e18e8e89cf19dc39b420791d2281c33c8914840b2d2c102807d040d13963418a07080113860ef84dd83fe076226cc30b068a0ba21eac8ed07a9134e459891c89a3245c48e8681036a077a265c827104a0cba264c94f129206dc34781de898f200c5a644c58f2e200a261ca9f150912be7c385471f11029e05381d8877b2b7c6058ae6854f0ef415340b3882602cc20c44a78fb22d22252c75f03bd01960328b4a893f034c06b81ce8897133c26681ce888f25ac4b881de887326945a844338baa12dc2e544059f0e2a447c443ef8af22d521a5c34b0acd0f065aa8569177e158a1dbc2bb06fd0e4e50d8a2516c10afe25e8562835f264c39489ea835b1dcc3ba8b60828f264c1c9403991ce0742011c991004500960d6802391ce27b2010cb55004200941fa4021807200bc0118021028e05420cec711132627b20b8cfcf1fa2101457b8b50807300e4012844b08f505165d08208808f20d45b04039804600840178b851696127a01bc75d0e1a1ce201ac32f122d00ce6c58d9e804b008c010802f028e129c0a880351692011c01c8033000600940f28037156e2d542b1856516a612f45608145162a05c43ce8a83034e12920b8c025006a2d2401b8b5316962d5455b85650b362b040b88021094e2d4c011802f028e05440198035169200e40018447144e10e20b8c023004200cc01c8035094e00bc5a58b4907820aea0a2cb4b16922d5455b85650b362d4c5608a07033a05143a3874b074a233c4668b4b057e08345038b49076e0eec0b88287169a091c367841508262f145a84145940e2d2c0ce875d155a2ad45aa8ab70ac612f45a98565158216643b08763028a06bc5a584330496083415b41af83be162c15b820d04960fbc5188b38833b0edc3868738828b1d843b18474806f00d40178023004200e40a381e5094e00dc0d78151098606740a28be7095d130e01c80230066129c5038035005e00840a3815116920eec43c8b4c8963289c4fb44af96a61e7458a84af094506765a58b49033a111e437888105760a2a0cecb53162a1e740ce881a835f12c45a54197888e065a01bc023004200cc01c8037006a2d24253802f028e06bc0a844b58dbe2072259cb530f3e128a0d7c3b7140e06ba258c2c302a906be471870d122e1ce43ae832e835b06b40d78914895f069c40f44ab8d7a0e6223eca0708f912962528be7103512a62a68b5e894f00bc0118021028e2d2c24f848b08f512965a98b150f3a206440f86e3034e128e5a98b150662128653f8c01150506760ce8b48893f0aec0a9449d8f1e1e1a24dcb550ac22f2c2b244918ac22d52247cfbb04563ef223dca0708f512365d3828889070adc1ec447991c627ca232cef5084e3bda216cf871f122a7c55081de87970f2c5aa44039d8e3b721e3cf3d041e3cfa1b4cfdb08f1091615d814c828f2d540a3802f004600845c2848307e9065e0c68402828f07940018023004200940198039008e00bc01a8b851696120c5a48147057e0f045a582bf0dd6065c0b88b54832f08345a98369049609145a68b150d861b2440d8331104a29ec46181de82e32d2c15f83650b161664203820d16a60da41258a07169221bc23281750e961d1c1d288c71186077c0cb8a0708ca1d2c38587b903a205c42164197878e065a122cb4b056e0834122828688f7238c1ea4439940e11ec0ba870d0e710f1e5568ab5156e0f1c23287630ec22d4c21b843888071004201842b081e102c0ef414780460084023802f170a120c3758147041a092c5a980af162a2062241cb4b029a0aea23ec71711c627ba23dc32f03be230c471894e87ff0ffc7f2447987fe3f8a21cc3ef087106f60de8b5088ef1c3439c4475961a2c145b0446b95022d4a232c86f0e161ce222acb150f3a29ea227c8251041111e49a892d122d10e65a9886f0e1610dc39c81750ec21d8c0ef8b6111862c1454c8a84886f2c344468b3887df10bc5a98b6107de2a6c541442f96a6103c53d8a9b085d10ce5a988c3081e29ec54c842f961a2d820cbcb490fb2065c3eb442d91c627da205c40b1691103e2078b5288572d4c46181bf081f29f460a8a80833b06740cc87d4831b06345a4440d8e121aea205c1a303361f52204c40716a906f61f48bb507d505ee0bd81bc880f2d2c2cd8364880b3f3c2ee8fd088072494499891688032454601891287ff3f7c1168fe087f3239c4c888ab115106360c681930fa90fde50383d487eb186c50388e307a90fc61988ade87df2c1453183c916c22ab43f28aca87af263c1eb43e192ae2ab448b43df8e221cda1eec8e3072d0f6e466894e87b308cc14343c1940e0f04437833a87af26340e8420d841a2d2a1eac70d079f289c4f743cd90f22d321e5cab7096e158a0bec17d0332077a1e4c95512ae2d821e3c4bd0ac50f06145814d11020eee39b8beb0e690ee64678b52876f21e45a643b389f62ed427e41bd837a077a1d2c947180625121cfc86f06750e765a487d5122e067419742c796a60cc4163439993261c4435d43979312287c4fa4395962a20621c9c99103a10e4615d828e871f12f4163433b940e1c5c39b433586760cd40e743298682) (ReplayFast.packedGroup 6 0x3fb217bcfe71fd903460688d8085a703446bf400b81a2002c6c1425d85a6359a068c62f05ee0c4c18480d104ba34c2317c2d31ad518b61698d6885c33fac17043ff9fba0ffa0b8cfcd02e118ae7e581708a7f3f2429f46299f8e14fa247cfa5091d189e7d1848e8a273e8428946259f3e144a277cf9d09dd188e7cd84ee8c3f3d7c285c61d1e9d0c7e796831e863b3cac18e43c79e520f1c2858f36878f0f1c7a2461d8c1e1874791850b1e6518761e38f408c1f3c34305cef90c0f3b8c302cecf0c073af4300cea70a533a44287c29f1cf90c467268310861f392c18743079c8e0c1a286ce4306010a7e18a850d0a1e390414f8e548a1f143c731450d8a1a39c214dce1105350b9e70782e685b3382c16c45119c0e0b5218ac5ff062a144470285291c2d14462888e248bff37bc2fccdd90bef370c2f9cdaf0be336742f6cd890bd735d4186c2e51ac10bfe683826685cb14242f5830d05fe34a468282e48bd735446a9450999de141e6628cda84b7316412d432198ae096a170c32105c2141c7fb42e185c23ffa190c3210a12141c7fa450985c23ff2247c48f1f7214247d7448f891e3f0a289c5131f6e14247d64513891e3f02277c4ef1f6a14247d544ef891e3efa18fc31f0a163cea18fc3c71e910c7618e850b1e710c761e38f46862f0c5c2858f34862f0f1c7a1431186220c5c14f8e5c862f143c73543118a1a39e2187c30f06220a7c72d43118a1e39a2187c50d1ced0c1e183830f053e3962187c50f1ccd0c1e2868e7486030c04183829f1cad0c1e2878e6486031434739429b85360c042948e1e8603144471642e7863e0b9c2948e1c85cf144471542d9863a0b642948e1a85b3144471442d5862e0b542948e1885ab144471342d385a60c440688d2d060d0b4e6a88d5684cf099c187830105ce34aa133cd511aa9096e16c84ef04b60b5413382d30a25179e7d885211f6506d619781df123606d44a54357800e0d5a0c2c1e903520612261cb531186130a2f1c00111d6231c454451f95e62be457a851f09fd136600084d88a2b2bcc28a449d83d212722f0c1e7015a022a2ecc1e701220ebc04543f980020fe221bc1e708190e660f383988013002421b438d871a2d522e9c41d170a105a2e7c73917c61cfa2e2cb4d100a2f9440140b7816e02f427d40c783fe031a2e1c801169917063ff8b4c8b7b20145a643e587ca2d422ddc001115116de1158aca8b6329f45a945af950a2d4a116c22d165516b653d8b528b572a0c5a945a9847a18c22d3c1ff0e0d16964d38b5086b728941ad42e980020ba22d1c0b1168a1bb22d0c9a916a1167e1078a3a8b3b07a40c243e387c62d421f3c3e716a10fa61f48b5087db0fb45a844ad841e12b21f5c3eb16a1165e10187b68b2b079c045459383ca00c2104c20916950cce002833283e707cc5a441ed83da2d2203dc00300f507be0f78b4883e307c45a445698ad22d522b1c56316a9159e2b38b548acb15945aa459183d21e1a16ec00705b9163e3ea8b488b1b1f745a445898fae2d2229ec23d16650bc60048b3885b71ff45a6425f83ce1aea0a0c0090c79034617880d11a1604cc6808d031a1a1d946768cf119ba097c66080e91985034629e82db19da050429e80d104be337c66282d909de096c16a82670a260b4c62b8b7718b1050666b8cdd0282097a068ccc101a2330a2c3c2b9052107ae0f58b488aff280c38b82cc8af70d141a481ce877b2c541de457981ca03840e7456b90d21b3c39d4561969606a413b455f93d630144f8452396aa15a42b38bc10a45156e5a581a5042208322abc2c300ba05222a9c4bb039d151600486130c7915065aa85691782159a289c51318d50b6e16d8cf482e305c47ea453f82e23f4a29ec2db19ed096e12d8c9689df13bc653453b969a1b3429ccb4d104e200229bcdd51056375a29acef513823bda299ca07004627b447481d08a6309bc0ec452f91de0d1c4f6452d83be14ae00281d88a5338541358e128a4f378c6ea8bad1bad1496751895b1d49148e47789ea8a432b045a9451f85f62d4228eca1b13d5146e5a883a908b60fb2269c32f09a6077a28cc0e70c320a42105c20b1695145e5778aeb16c1145657a8af916a20bec27b438d8ad22ef42b042e385f60b7e2ea84f685af1ba41c642cb8b3615b2135c2cb1695099614b828884c708ec11c81ce84a712dc2ba84f684a30794338424d969a20145fb880084871e443fe423f8f3a209440d415392fe25ec0e8412d829a2e140a941298846107c5af400b8486145411f824d04ba34cc12882df05ae002c129826304ca344c6808d15198209ac0948cc31a0632543974129993632bc0948cc11a0204b46514129997a32ac65d8cd119ca04a467c42d785ae332c171813319c10b7e171813305be339467d800b1a2914566a88d5a848735bc6b685151aba090c6af451584ba34bc184831305ef35446ac425d85ee145416d8cfb04ba0b7c67345159a220b6c67a8ced1a1e340c5cd8d0085b709746718ce104d6097e1278cc684bb093c16b8ccc849f0b6c28a851704ba097c289824e8a2f096c64c451589de32a2289cc6700ca31a2288ce21000e388a287ce5f000a3982286ce6d11de39ba285cf31092e3cba284cfa707de3ea2283cff1047a3fca170cff900123fea16fc2d719a20b84277826319590b5e16f850704b6))) (q (ReplayFast.packedGroup 6 0x1ea432d862b0c4a1fae1ff862906d21faa3fbc8e111ca07423f4c8270dbe206a318c8671699002e13f86310fee35c439387e900151fde169800a8e4f1dfc6ae432196aa3d2c25e8f4c84ff3494693832104fe2d32190c1911691096e12d868506411c7638e872716a11fce7908f1f14311fae7f782e08fd3097406846e38e3e1b8c12f472d819a0aec39647e795ba2b6c2d647e5954e2a940ef446988d211c45af466b842219aa377c0cd0ddd1f8e3c086a703b11f8645588bf0b7506de0db85aa8fbf117c22b47238e3e1c8c0e847dd821e04141f247db80be1f6601d85928faf095436783ea8dab1d7c33f86d50fab2f8439c47d38ec21d8c5b0479584aa1b3c0de46978f2a2f8434b40538042014c2c947d19236247434283ef03d510de37184368d2f2d3441286968f2b2d344128795098d06ee48b81bb12291f1634285928f8721fc145419985b606642e147c1807e164a0dbc1b70b591efe2ef85cd0b951ef65aa87b78aee158a37cc32f0df2077a384c32f0e111bd67618edb1dda1bd23dac32f03be22d448e47b3962a1aa2383c70712391ec6054808a8f5f15bc5af47ad856e0a1a3d5cf810cb61bc43d4cf931ee23dea3d3cd85044e361a3d2cdd51066375a3d1cd730a111e860fd81f28b0316043c3478f969a209c36682668f132d3443a88230b891e1e2ed85a88b833b5425acee91dfd099e5a685c117ea170a127c32f099612d2099c24f0266099a3c2ce831d2d1e0e6c287e71b0d1e065a88095084a06f23bfcd850432361a3becb4903b2198402081f28b1b2d243c987e70b191dee7b28f7a8ef302bc0a4477785ee0c4a3a8cdad1b691d3e15d828a8e97375441b8dd68e6722b42dd4731845e08c40e7472f85660a2a396c297051506560ca81a7081d1c9e71e82fd1c7d1c7671e88bb1c7d1c663c485908deb19341ae864f1e2e194418e86f48e07208c381470983be134c459870797ba246a354c8250d51066e0cd84c68e0b0aec0a4470390522d82380ceed1e051bfe7818f168dfb2d541a386b88df70aec14343d985720f62060c0c116bd1be645a89188def092c40c46f58caa3d5c3788f690de73dfc7c846f18c4e18941ff862905ee0da418946ef852e0eda376c82703bd169e41385a68dd736d46e446dd922e2ff448c41438cfe245c35a814317c21cf236bc6c304bd04f645c8915027a247236ac67f0ebe1cf2369cb550aee0f02368c57705951ae635c8b548d8b1a0c55989148d83284c34186bd8d9e21e439b46bb852a0ac41bf46b98b36124235bc0e70576053a2eecb030bba2d4235ac143027a1ce20bbc2db02ee131a359c34316a51ac643386af8d42217a356c5210ac91aae290859b128908de11b82350c0d1aa63ce881e8cdf175433741f3969207b45ce81f28d4f2d4417c842107d9181619788310c091a9633c82508d47122c0678456894312845a946a18f761ee40e8469f8cf6094234ec72510d21d743648a070e7519762bc865c893b1ee424e444f8f3a113a34dc1df065e230c4a746978f2a170234ac8af0b7505fe5a886cd0b8605fc2d046938aea158a345c6df0d13209c343c82117f220722fdc0db0c3d08862f785fb15bd086e10d822106e119d611781848ce32a3454781de828b2d2c0a283648cdf177457045538972154a336cb510cca198404a81bc8cd7063c0f84669846e08d40e7466785e60ba2332c211042a0dc2331c1a90b391986108821503b1197e073865d8916115a317c4c10c4317542e5461f856e0a5c148461d9692011410a81ee8c1f15d415f460b807a164a303c34d069e073a302c3c9105a0cba1aecf031e0a11947748ecb1da908f6502823d10f60d72301c5750672159a300cf611eed0c5e7a88f25062d17fe77d8f0e8bfb3b4477245f99d523afa14fc29f1d2517de73f8e928a2339fc74c450d8a2214322f9cddb1be117c66ed8df68bdb0e846e245eb9b623712294cdb11b950c361868d9e81a7034c6be450f9ac635f2285c0d31aed14266b18d76862b0c047c5861f1ee90c0616a861f1ef10b5618082d50c3a3d4a180c50b1ec50b5616a83170c1e3c9a16ac2d50c163c4216ac2d50c0e3bf216ac2d50c0a3b9a16ac2d50c063b4a16ac2d50c023b0216ac2d50a523aaa16ac29f0a1e3a5214fc29f05aa0c0418a8e44853f0a7c74042d58a0e0b542ff8e088a0f13842fc8df289c312cc2fb8ddc89670e842f98dc687430e842f88db287430c342f68da0861b0b942f58d8c85cb034c1868d7881a70bfc1728d648063003c00681e500be0cd4018408b83ce034c048823101150e6e1d0896112ca0e6c270440d931e1b0c0f386e5081912ae07e80f1096512660f386db0955123e59086f0874f12641d3409b8932026a18dc5fd06350c663108318849f093c3174267849e33c413385091a110bfe12782ff0a0e33ca0b8c48f02e118ae247862a8c4f189c315465b9f0a3e5a32ccf831f2d195e7c28f948cab3e0c7ca46539eb23dba328cf591ed9193e78d831e8c9b3bcc784464b9de23c22324cef31e0d191e7788f068c8b3b1c76f46439d3e3ad2320cea11d6918fe7508eb68c7b0c44745429b9bfa0a6a31dcdff053518e66e98de68c6f37446f346359ba637a2319cda71b79002e0058d988c63002c6cb462f99e20bfa127c62f049e3322317ccc519bd0b867f482e086273f9c17043099fd2) (q (ReplayFast.packedGroup 6 0x380c43f8e0081a303446b98d7a93633aec75c83b113022d424d7cf87112a3e224d6c7130d4926ae5a68af50d9e064443482da85471c4415149a9827e077a4d3c5dd0b662b9a451c45f1145269610b821316bd268630d8290933f122c1374971969a2bd443c8970897f098c25f859c891b123414548cb82a6232a37ec19903bd14d677f8f010a6a3b842fe4225876225f45a8421d843a08941b8428d85122e4c146463996aa186c37e46358c7218d46ea8dd71b9a2eb46e04881850e21ca422c3b10752157a329c9ff12fa27da0bbcb4d15e605da0bac73902ea1cda328c599110114c6153848b016614c218fc31f0ca50c1e18f865085b30b6418342d385a6364a068c0d11b29194e4228652878f21147b54311878e3bec78a430f861e1c741888e8c933b0c3c7444847861e3a1a1e3c3c7108d0c7678c831c92d303ac4b4487f969a21fa185c57b039e154c1854815902a2d4a0bfc17f169922764be889c92cf259c5a648b5916a2d52335c66b16911f6e06587da8b4b23842d246978d2e2d323e1c8690f85180e3018b548c170d04305469396aa0cfc349495f80ba257a436c99110d922562a8889489b312e41d582f309b116862d08b508fb3035c3ec46db8d7e1b6c12f458188da16024ccc599057a15124cac78d0f72164204cc2550131143e316850e931f09ac444837e931b028c0a7415182a22e4c0a5498795ea2b924bdcb1715c925e633f891a92ef112c17449718f1a0b6a4b7cb55065225b62ba85628dff1bfc7b4496b9e2e0c72030c0610b2525a607681ce8f231e442c849678f1620942de44bf897e13040e7462f8c4218bc25f81ce92cb037c07181ce92c7053c5bc81508c9f193c328496188ce2d7a4afc0cb0fb125762028b5285cb0b9418680330efe35c24a8ceff128f211c78983c6927b27fc29742299b0a08a46c3493780c6091249acd0302ca340237fc8451dda1bfc18e4931885a2d4a2ffcea317863a9218bc5ff062d24be43a803991d200e2496c063169522ee45d8b4a923f289c50189f68bbb17745a6471b8e36330c0998ced102e033466b82fe923b0ae40a749198e221b0c47349139b8214dc6e48dde90232d243418810922303ac303490f86622d4a439c71b10e5241e1558bef072d24164fa8bef13d523fe5a6882504cd23de4c3898b03a1239e4c586e704bd1ebe2b987ae8a4f37942938dc11b91237e01181d091bb0eb42f7843291b70a345c6828686170c2c1d5866691b321e446848d781c6164a400c97d10010bbe177836e91ab073c24f859291a719dc12847a5892e289c137474b8f4a1d2c0ef48d1940e1a0c39c48cf92fa232e50189ec9193037c46048c59bda0a12254cf871f1212bc254486b96920a5c0f64799866221aa0c8c1910f322d22460c0ab0b29032606480cb039d22562a78b5303b22a7c44a48bf9e063e4478b8f7f063a22f64228f689177166c13b48b994121cda45bcbb107d122d62cd860291631cac39481d091572d4417c88a6915305245c5814a914f2d441f68b7f07cd22964448818914728244f648a1815e106244fc8690d9e1cda44ccb490afa226244ecaf515d1226e58a8ae8913301240f5489795ea0b6a44ac00303bd224e46585ba911f015c10648818b1604a243ecaf315d114161558a1f11da1412436ca4310d908265a5820916f2082a43ac71710e7281c4f6486d91ce1a52014c02902590e7e341839e90d72c4c57443f9917a0fe2432cb49032207ba431c86710da07b2034c14d00d20522243c48704de02cc0ec485d8a4a3ab242dcb1515bd121e0ab80a5029d036e1d480db090e1f7a42cc0af082512963ae84a490af0bec19b4855962a2b9a429c8e3140e27ba428c15b02ba2d7a2ecc0ad0bb10fc658a83f088e7117c23988e313e91c8639087bb0d221a7a426cb5107c62f141f2408d944e1c944f54089811a02241b2484b85fa1fdc2dd47ab8bce1eaa37ac5e70fe60c847598ec51d5a1bd212ec27f1ae62d2c5a48d5f0efe09746bd8d8e8de3179c37843018fe60c8412d871d04fe0c02327c7f30c9d0c5e19087f3062d188e2f3862285ab09fc19087f304b61c7416a8f7c878f1fcc1e3462d84fe18b2286c71d0a190c1e38e830689c309fc12d84e11bed0c3e38e830e8c7b1c7431e42d384fe0b4a424c27f04b9034e12d827f01a5034613f80d0853f096c13f871d053d17b613f825b0bd912ce13f825b0965142e12d827f0a15141e13f825b0a0d0c3613f825b06190b9613f825b05c90bfe13f825b05fd04ce13f825b02650e8613f825b0742372a319c00b0c65189e2f3862682e3179c0b8462b8bce18aa289c5e70a2518962f386248ca70c8432946518642194218ec7f306390c7e3f98f1d063d211e1908f54908b0c847ab470f8e1e1c4c0e84843942e14f217ec8bb05fa2d42420c71f132627aa41fcb5105f6116c1d483e4907b0a345cb828e90772d440e88833115a10e241ccb4d104e093241bcb49052e07aa41acac10921169646387328b4316945fe85a09067260c4c281d090632d441d4837103790e6e751839b1d4920b65aa859b092120865a8845f0379205e68187651a0117065a88ecd08ca170240ac671147a1282409c2b70519204643c85888fcb3e1c3f28f88901f096c13f8d730619201614b828e9007287c4fb480193fe27b23ffcb550afa159a3fdc5e71f02) (ReplayFast.packedGroup 6 0x22f209dc13b0e6d03060c780c0912b2a8444a4b439abe2d245a58d730efe2d0a42ec85d15b12d6e74b8b4e8e47289c391865286433a3c292832096b30acc1474b579bf20b9a40bcd8f15950a9e15388168d8f1b1c3714b4f9d5a2b625a3c2c3055d2d163be832716412d066ef8b40968714240194387870e0cca5a0ce971bea0b647414b3f96463e2259ec8bd1f1a3dfc3118f910c4a1dda2cbc8250b2d2cee2bc88c0967300cc6db42cf87720b3a59bc66104192cd601985ea814f0dc40534b338f3a2a842504b318a7e0da2597ce851d2d2cb67568ad91da90c8674b8320883b36dc20e4aab800a13aa20ecdc11226372455540a7883a106418280a6965737d416c4b29806636dc6e44b279f2218943f5455782de2d7a286c0af0aad03162ef80c50839141e283850c964b038405581488de71bcc1804b238a9e15440ec47ab8cfe245a29aced71dd214d43d58efe85430a840f64b21814a258a305c05d0196182a11ac2350cc52c6e5a9879d154216c201ec7930b8900c601e80309623219c5a64b0f8bee17e2449c8ad11252c3603481d882ff05fc0ef4b0b8f3a16aa0d0c4ff09f617740d04b0981ce1bea582cb0516992c1e428812c960b2c043cb82da87b31c5c1ec4b03944e27ca09dc13b0e752bfe100814884871b3c580824295fb21fc4e54afb94061cda57cc065041928be28987ea8eef05c429f877685e328bc1784af7872627da571c117024219c65a986710b5e1284461879d03bd2b163ce84a0951b07fc0ef4a5595ea2d32028cac503bd00860108050853f0a7c2fc49d5831620da1e2c3c512c910a677a84291ded273e33f81370e6926ce54b8a9d16c126c638a86790e6d203e4a58bdf129d1fee14982b105151fce4b98a1f13e51cbe149872e8f571194765477787fe0da43bb471d96a63dc47bd89ce8c5318a41b445cd8b9a17445af46f58bba2c0427b46f1951a26c44ea42e59b36295417245e7951a1eaa277ca8d0ff50c864d88a8d0de90c566cd8a55101d0c0654686f084ff366c52a89b113660c0212dc9b11b3629544d985e704fe0c843f9871d04b60c5427742d59362366c52a89b305a917e64d885f889c329546cd84e08c8b26c432244039362100a069ca5501a50a7e52a8d9b053d17b652a8d9b0bd912ce52a8d9b0965142e52a850a8a0f29546cd8506861b29546cd830c8267295409940339b3600ca1d0cd9b14aa0e82319cd9b0c65002e6cd800b1b4e36fa1ffca8d07fd0da6546836895b326c47614ad79b363692565cd9b1b452b264d88ec4958f284c3428736958b230c34d8bdf12952b0e3cf85ac95831a444a249cb849a272a028c0510b252aee38584a50e812ae61928a828ddb20943764ab78e2e27b2558c03f0061028e051814a955f062c2ce49cb8b8617142ee89ca8343064416d40c383421672060c4fb018213dc06184fa8fd72a3431587ea8bf71cc42fd4aab9bc236b42f54aa9875a26f2553cd9b14aa142c019872706192a962f585f18be20b62551c6a10d3d2a6e5798ae095270ec44be83ea930f25f44c345ff8bfe3a3a546cb531fae2c7c7ec4a8b9b9e149a544cb4d12a6256419786c9150b2a0c0d3421d84360874094466f8baa17743378c1515c9069e39d8bdb0e7d066e0d3819a82fb1fd42b58737027605f2541c2db02fa170a331c18b0cc52a065aa857d0ac529fe0b5814a94fb012c0ec4a7b917a3dfa53cc8eb11da074253bc87711a1010e237804294eb0bec12945f38be61432537c2fb14dd022e05683af011529ce14c858094e30ae44b2828694df175427f436f853204a2021c04306dd29ae2fe831694d3230c4a54a6588362e2420e4a578c36295a531c2b901ce0a1a52fc66114b7063c0f74a5996aa12dc30a869294af039c3d642ff85fe295666080e9198529464238e9a902f073c056841285ff0bfc099881719d9293e33c88e9140e246a526c0b10731292e38a86a4948b06442de4a4385b2377c6fa4a3b8756073a042c08503b110562098bc5082928e62e08946946f3d9429f8f7b1f1a188a37ec5390df928d60c584f680df0f9403783ec85b326cc16c450d93661432173c9b305cd18ee4d9863a853726cc14d429f93660a7a48fc70d123d28ce5a881d906e20bd41f54a2b8e1a281c4fb4a2984aa097a510c825104e077a181c3ab05d30c0c1744971969a1b3c4b84a17856e0a1a072c0e500ba164a4eec61713b92606057891c87630ec44c08b50942b15dc2b34a0f87de15dc0dd8a0d8d062d22505c14703d20c2a500c34713fb166c24d49f987520ec4166438992fa0e224f8c0630e0927a64c48ade93cb1c2c434885e8ea3378c29385370ea11b76031812c89a70cbc26986810db912f625e8b5493c32824230846f13da25f45a849dd90262e343d649db9b0a1fb46c349d993fe238c4fa49d593663dc45a985291bbe37d416c8e831d2e3ab47618ed51dd23bfc4a383c71efe196c2f585f30a1a17dc2fc85fd062e3d9c7bd8f930c4a05c41ff877706d214fc31189cf9f1a3e3c2028f5d0c0127367c38f89154226ba4e5c19109ed272643f828c832306445a6447993fe11e2282c0f101de1cac28249c7800a077a041c08309fd271643f82da88f3287c23c44479d46111c75249c38f3e16424e0c2b9050d26f61128ade936f17742ea8ae68edb1d9c3b6842c936b2c2c414881a9367)))) (q (q (ReplayFast.packedGroup 6 0x2292389c84717290c8674d83208deb0aec59246f18cfe1d7c39c43219dc20c8236ac713113d19360b581d88bcf25ac4ce8ad91e05174e441881e8af32ea45a6452d91c62e7a293c67f0e7113ee00c801700361df2243c48716aa25f405044d79d621912243cb53162a261c5a644798be614dc5a644299cf60da41728a010a6a3bb44a3864d06ba3d94327896b117a179a1eccb4d0bda14dc2f943219cf614947418eb10c8a0c821e2c935167d0ede0f9886513890c9625b86d2862712dc4b743098476037c14342e59d1e1494587417d9b6a244a062c34d0972158a060c30905c1028656b8b4916f615dc25b8b4b0ac623bc0608a13014208d406284b70aee158c4778875046a12dc2bb8b4d0ac60d3411b860715ea2d3443486cf0bde02b436a89cb1056122c161857915fe0962062c483122203a41e283d913e6259424b809f0bde2162050cb49096e15dc5a686cf15ae2d2c2b188ef16a6166c290817d01422334062834d069e098c58440c588f2287c074894f076e132c57e40a19696166c2928e8f1abe21240688b4916f612dc2bb8dab1b721dfc0608cd705fe143c40b8db51b9e149c0058635169a244c173830f0c8605f46f68b2b133a3a6c75886450a6e37043678a1315ae158c4778f9916a616642c585211eba3b841928f0b0bf233b415d80a1064a2b5c5a48577096e158c477887281431fec37d832d076e1f0c11d896f0532272c0d08e7b104a209c2658e831d2e0c4c050809f018a125c4e740c59dc22d3c7588a011dda0d744b5864d0c9e357c5a480c516be2ddc21482e50de23b2c09485bf0ba50c4e15d85251d6214dc7b88e8f04c60174243848509520c4a243ceb10a6e3dc403489af06250c965a58b49096e15dc0be8ad70ac60d341a78263161105f65a48b7b018205f45a584b70aee2b5c2b188ef10ea14842cd8b5311de284c5a484b70aee2d3436788691396209441384cb09ae0d3424586070af202ac4b18717067615ac563867f02d605945d6852c82fb12dc2bb8b4d0d9e21a44e58a1303d2062c27b86f50baa121c19282db115a1c3c0be44d7877619fc028443784c62c0a060cb4916962b5c396843715ae2dec5a58b490aee12dc2b189ff11de112422984b1018110de4ff8b53059a1ca43958a5503f70cc444d40c1969210dc2cc858b0aee12dc06089630156181c0c584f709f6135c0fe81fb02591fce1a6845304c626821ecca0307b21fca5d6cb49031e13ec04381ee86030c1c774865506012ea636788691395203647785628dab2d343678a1310d21c2c16d86d50ad6064440684f6974700ec4354b7796ee340a2f8c5370be12e86173830e96770d3459d8606973f289c444868b173512c639284b097370cbc34d868f06852dee4508b52967b3bfc18e4b03819a2dea578c99d1d352b665ca8eec91432bc456548078bde22822fcc70d160517de37685c48a2314a45bf441d8dda201a189cd5f19ae0bfc2878b4916961dfc40b8b431b8210745cd8b2b0be63a0c2fb851115b217e4500853516790bde17b8312973b219416d4b9b99ae0bfc5a18dab0bd52e664898b2a913f284c33c889e84872d34434824296f70a5c5bd4b97826614225cace9b17273ac44bf4b81815216525aecb811da92c7e131851886030c0477f8b5d1f212b5e5aa8616959728f444d4ac9943e2762525ceef1e0518ee24584bf815e258a1b4c5110a4a2d3a00acf8d06d1004600a8011097d0c3e31d830e85370a6c187463d8c7618f2507c29b0c790c261ff830885ef0ffc17b464595921912500cac91db525fe5648ed885a70b4c56b40d181a22b5a173cdfb05cd23a66c88aca8fe32c7c5a9472391c61c8a0bec7f102f90f6607483d8909715d450746c794022d52304c0ff0216212a1a8c8ef06a1118e4bf86c6846b130411a44378c12118a065c6c3086d00c60658030860723a452542eb85d60c0a390c8e50e411276520879f093914d629a85c0809b019c0268098972301040ac821500ae01ea2a5c5490a960c9a2e6c9ff100503060ad815d10a203042e68549156122963cf88a4936726cc7c448a58dd222925c7c32702992e362a5854903b12cfe59f8f8697172a5c7c440a382ca028a270cddf0be10b6627082d897131e7c40d4b878e221c540e84b8582620742379c6550de500ce01985288eef18943118776970722f47b28f7f1ef63e447c684df8c4a0da225ac4b50639135e5a484d709be2dce0f88b7303dd097612e8aca95b33abc56c4b819d062d6a5bfc5371bbd05fe192819902fd14fe681816b1a010da60b8862307fe14fc184836905c12ac627f8b9d09f117460718ab0890f17742ea84388827104c24383b904060cbc4a544638b0617442314b7b85760a42231c463054a16a2060c15b02ba03041934b7982b2085403d4269807609a25bbcd010aaf05b42ab480d8bba175455c41b78dda203440481b696eb1a2c35481de8f432f9c11f426984d21e825b8c0651291230604888c089bb3e1c7c4842d0aa2153c26e4b6f91b60dfc06b8262939f1a6c4e78948946f251c51b83688b57092c2d54b6d891622825b5c2c302912da605782c311512c9e2a784fe89df3dfc277865b1eca3d742028b268543084c1504b67878e3dfa5b2c2b500d10b4603282d096c70a4c1484b3d9dda251c326835d1eca193c4b58f7b0caa2cf25aecf7f063a) (q (ReplayFast.packedGroup 6 0xe8638387d0861b0c341d045d981e2270a2e6c30d179116962fb8b4c839b07343d3445588aa2d4a2c1ca1516a915c65db8b4a8a7b28fc34a4531801e2b1a062c0c516a9114644489e4889b15f45aa40f592ea224a008c00f0021026602780f50131031e04a80c688270a942c1435593261b8a18dcb8d169109b63ff8b5484b309ac3a94221956a14f20e3c9830b4907161a487da802f006c00b821e803b007c00e821e805700ac5aa417f93261b5a056c2cf06360d52015cb4b08a2114c1a6834f005602a639887ac810b015c0ac815480570d3c1a6873116961104226845311de00ac0f4808509760614331819103122d2416180ad133e20c40548255073d02b6513872117d902a641887e30bba18c2042c0af05862d340d487d304b220ac25d8185032217144338663169100ae1a7834d068e2d2c2248441089a114c477860703ce02b42ca8255038a258c05482c300da019401585d904da2d445a68af50ae21f4c042872b13c605fc3cc8b5282ff0a9c29884190772080c4e88a60810b2d2c16186530b9a2f1c29880b313a2069420982590a420212015c0ad0b2a09540e28a070e2e05fc5a580ad0b2a09541cf8b490e2e281c4b180a90056019403682c303ce2d3443489b106761a143ba8a1f144a277c40381c7169215dc52d8bc7044229245a941c783a22fc44a58521176e14c40e382208eeb069c3ba8a0702762d244fb89890aee296c20d83b916a625341d2895312ae2afc542417f96a225f40bf8b4c94c30cbc4a647d38fe217bc4c344c98bea17944d2417f96a209544348af5027605fa0e3ca4716a507160f38a270e4a194c5a885d9169a281c515869d10d226440d389b103a222245a688690ec21d8c5138a2b13ca06040c181870b7a0b6c5a98acd038e2bbc1ad84a10fa607141e48a61152a13225f9c37114c92fc64638b52900f25644ab895312aa02bc5a68a8504aa1b24367832f16a2080c1b88419100e0fa43f885dd15c92a165a681a7150a1dcc28b4bef87920e4c1a14bed828e28aa4cfc0af133d13ce58a84f2957304ec55c4085841600b40424a2f9f1a3f145174b8583062e123f6c7ed094d2fa622e8459134923f6481832f11fa05d25f2caf315cd1a5e5a68af30d2d2f6e5ed8b4c97c72d2c15d850297c32d243c6881097bb2d4422f809107c92f6e364853882c30ad40b082dc805b082c016827697b310941f444cf96aa133c1c64bd796aa15d425b856292ef25dc0e74bd5897a0e325e9c7030d0d2f462328f028e7f0fbc2b145cf8b9e1cfc39c825514320f924b8c497091627ba41dcb4d16a22bd436086cf12e21c54388883a882f0ee44668416979f2c545734bcd96a211b42ed82fb07d905760ae8485029d16463dc859097930e845954bc7892e287c20c4bc584aa02541cf4bc393fe0b32318c2550c620b6a040c0790102083244bc897169907165a984a10b5a071455e8b60819303240e7805d02592efe38b8a0705992eee2428b5e8bc70cc40e881470bc52ee64be857e92571c0c4954bb784222eda3ffc59b06721ffa08ec11b023a07b25dbc1a504152ed62bb8a34918303244af88c1039d2ece12587e6942b166c50a4baf91160d6a5d6c8891031016e5a5859b00b52ea6125881a89bf3dc47b38f7b0e3a3e4c26f4b9f91c6194a57ecb4b0b36018c57e458388e2160a4eacb490aee27525cac8e309a522de43f82970e6d0cd60e7833500c11e8e5a888b707cd1d463168b4b1ae635ec3d141519b6a373c3a84071803a005c0528371083101ae035815100e201b41f3406b80ce01ac1f34b8f8d9e280c39d40c7884a02940ab80c6971b15dc3354b7f8c2e2b921d0c2ff0c5a35ec40b8db707422dfc5a642a185422d225c5cf910fd718943f545a196aa15dc062457184aa02442d0456596aa162c2b8856486433a3c4ce832096f7122c303843f0156258a4bcc95912f12dae0b986868be312cc2f84b2182ae2c824d9c9b31f0d02a60548b6a96e72dcc5a4482f839e181c07247a7905e1812172ce7b05c91a564638694843f36146c38b4b0f4e087a3a9c0b10ea6052221ec079010208221f1c3e707620f9c1f18a07087a27b2587cb1313d1285e1b888a6828b106424b894480b7085402d814492d325a43988a1694b72d241b8866514b52bb65aa85990aa615022c1c5830f0d27ce2bb8b5486270c4c5aa492b8a2e27ca456cb0f06720d1c47789ff12fa27b45768b7b115a24ac3834b8395ea07ea5bdc4930e4a018c07488b10e0a07a4055857a961f2c3c5a68b5312fa2b5a592ca130d061cd258fc9db09b9020e04184f6959325cc56449c38662270a2c8ca490b212c6615d8b1e85af092c16b4b0f8c2e166c24d49cb84d6272a57fc0a5029522864be88a090e3100c32342f196320bc229ec8710a792bf6161856095db23bc4ff89f4935306ec4d44ad98f2617da56bcaf51149028e051864c9423186c2b6421f843e076229eca1115da14f2563c189033e004252aca230e4a157a4f9c22d16c1273e03f80870411272e12582768f471e8c3938816938b3e6431246c580721b123d1c50f0f4623a23cdc205171d1c663cd871893433b8429a835d128e0c745c1498d97163e1a288cdab1b6a14445a645a5948e1692452cae5182a2b8244fc157131921666ef82e68ff7340c680816b126a2e345bb446b8b5e2fe4235475f963a) (ReplayFast.packedGroup 6 0x2b40c7884f0d4204c43d98a910cd6025c19e81850369063e07480cd10d219e439c828516a60a0401c8beb16a2047c12888ef13de217c181813712722c6c54f85b104962024263819109ee167418c4087810e00e45a9828517d6264c4c882cf16aa028c07480cd023e21a447782730d422a445a580970cd606140c784f7032207d2043c03916a60a145f5899313220b3c05180e9019a047c43488ef04e6217c043803905020a145f58b5116aa03a4066811f04a221a447789ef143609cc17e82fb05e6138c4b28a9107421674468823d0d0613941f088fd1246092c0d5842e810f021c0c2818f09ee06440fa432181d200e45f58b51019a047c47789ef1322264c1a882fd05f60bcc4bc8965031e07a41d981470316293c1908b4886a3028c074828500722d4c5f580cd023e21a44c8899311de09cc04384ff030a063a190c92915450c661798964815b19e439c8b4b079e23bc4f78497015e02cc47789ef092e2d4433c8b55136205d412a80ad14fe0dc42b985a90b02080c18d83d1065e1eec34f891700ca2acc04084f6815b2d4447787a307c6299417982f9015a0d42173c6c9034d0b3e07482850072033408f856884a314842b441f590d22c542b4852109861bb42de8b330d92077a0c7c0e9050a00e45a980cd023e21a451e8af30ad2148458a8bdb0ce106165a8800302760dc412a83e2810f21a44778203010628f457985691512148409f818f0a02021c2a881f103ea2f6c2358ab306c6134209fcb490d422acc3cb8810823f27cc1b040a381d22f841e780cd10d200e447789ef092e0a041428bd917d62d444c983b11d9a1c6c7858b53004e09ec13985dd0bb6047c05780a30fe217d44d381b116aa19e44d88b4b0e7202cc53f879514ca0d7c04f835112ca0d4c0c28663063206445a482cf098e1eec0028250823f17547e285d70bb6177431680d1001636ac6dc863510d2335c676849713260ec423285251d1e3b844778dc1179e14dc5ed8dcd16aa3e640d88a3d1bc619e44d88f5d169635cc3a887391b6a244c173830f0c86100c323864f027e047c42584291f322d5467688ef023e254c42588c3126215a429085990b163dc44a58b770aae0194553814b13060fec190835f0f2910a649885691332162c7b88b770de62a9c45e89830bcd04fe2ee85d5179e28f47ae8f9916aa14dc6e08fc51b5623bc58d8117000604fc09b84eb1b0e1fcc5538d5f0636260c2838371133a3a143ca84e906be10a2128c251144129fe5a58425084208740ec831b034a1eec57c869e8167015c53f40a397b203a41e780af019a00e447789ef092e0a045f58b51076209ec0598bc7082a027c4b281e90186051c1b886791696015c39c80a302952c6e4348bdb162a1bb40ef84c70d5206443c9884f16920c0c4f9893f12722c6c1d94beb807223bc074880097c300e414280e9019a2d5419c83c10da60fbc0128b4c97b3287c23e436186c20fbc0128b4c955724d43c18aab043d2a465a4857701be038c140827312ca224c0c581f103f22d2a2f7c5d5075a17ba4d4c5750b3615b22f7c5ef0b95146e17d851a92db2d441d486a68073039c01c482d96921ee45f044a7866220b201ccb4d050a06243de873f01d20334012ca0716921a0c43388d1073e05d43618025140e2d2434188670fa21a843c9878d094e00e44d443cf91c60f3a2c4c21103e50bb6341858885d30bb4174418992da2d52061c1890185294e2ea82e305f62a4428042df85fa064452982de979317545918b2707662ede0c781d8964f0be45934ba596a217543f14b8d96a202545ec404183b21984020886a97172ffc48b4b7d84aa2a4a51bc5c1146d2c9615d80cd053a0a42570cb510bba0bec4264ac786620e2a55ccb0f16a52ade7bf865717152abe06780e913d51f061a087c0954b1b0443c86cf17d62c9254dca3d15352a5607780390fe52a365aa857b0d71165e3c9859694fb021c53e49bf8dc226fc4dd40518d161aa41278050950b14b444486a889232d542bd849084172d2c1058b7d041929863c18a8d043d28fe13185ca94632624416446b88d62d4a2a5c54b10a12856119817d969a36ac0be49e5853a16a24f1ca2711c628aa4e8cb5108be20c24e1c3ef0a4215a24cfc239155d260e5a68dab1b8214dc5524595875a2b8204ec08f013a16524bdc5dd0baa25ea4afc057025915161a7895e892b12542a2497597fe246a476c58b0b322d7a41ccb4d0d9220e2165c57b059523964ac83429127073c2a98aae8ce708440c781f48b6b17742da8ae684a319cc34682508e671fdc399482d96262b7a415c24b1175201e4c48a1f140e23b44fb87148fff211432f47f38f761a7a0d7c33111c606ba079c0f301f20f923edc32917ad1f4e3b689b28487090c0a947d196921a842c447a796aa0d244164799915a2d223bacb510e2e280c43486cf157215aa3a9ca65083602c4444839480132afc0044611944e2e7a0a0c61102811cae36181a6801328c400446d98772233453241418912050235fcb49031e08445b9425f8d7e1b6412f46a591ca1a92365c70b0d96284c3ae86e38d0621bc3a046d7865e0d0a2cfc59f0e051a561f68a0908b62ada329c617086518c643f886905110b4e1698d8501a221246af8d5d174a361a1d1c95b074517c62f88b4c81471d9405145f7869e1fca16cc30d05b1))) (q (ReplayFast.packedGroup 6 0x245a44ecb51075220c4353806d03b104ce09988e91ae62e5a319c50f167222ec6ae45f98c6617e2435c5290c5a18d40ab889e8347068c5a846958d2a2d42069c46301a5211e759897e90273acc50046459d661912401ceb1140116764ce859c8fff267474e47db908e1672169c2d31b711f561698dba80170b4c00540d181a236e2316c0d11b7514a6068800a862b0c5429445eb862a17aa287c3151b6d0bfe17f850e88730bfc31641338266143a006c00d08711ec63ea8b548ea30ce44d447338fb62d522f8c10b0e650c3618685f0880315d4200471f91e22d5206dc34701b517664098b4a876326241d84325864a2d5229ec9fd16a9097e38f825e88ef0ea423b451196662d4a24acaf515c10b061608494898313044cf44bf81e22a52010c0e3068200821c1c5210705090e182824288c3238429e43e390a6125c25f417d91c6200a013cb55004e0cfc30d860f14b22d4c42d8b55004e186c5a98b15067e183c230889d16a2186c4f389df0ffd009e0138b55096e2d545a58511004e12f41c48b5107c605f2288c60b16aa154c013417d9ae60b4c3a88dbb1342022c0ab817d17410a6e51e8bce804f35cc16983e30ea226846dd829b0e2e17642908b4b16aa166c5a985111ae60b4c1f187511b76268447185990b1627844008b5105f636ac0a88db51742244c0138a0710ea27e44b884bf020e056c54983e50bb604a214dcded05362d5c6d581508a2335cc16983e30ea236ec4d088e30e4a190451383cf121221ac6d5869102a2178c5d0851101fa2d0a2eccb550aea35cc1698567071a0f8c3a889a10bb235cc16983e30ea236ec6d581508bb30c3c5d08b571bda23140be827d05060fd4477871710ea233c503822516a225c43d880af065209bc06185d893e72f740e749a789162da22fcc6350bf1227e5ab829a8d3f0ee43d2894e8bf31a7c14d45d9815e2d4423782b9019a281c4fc8971113e24740838a3288c704cc316415388c6280c0a98a790bf1055e6e0853706c104ae0ab8095025503f607e87b90f1a17624d0c00b1b7618d24ccc5850ce5260e43f8174912f1e8402844b3969a1b3c44b42d596aa1efc16a4479896611e24bac521058d0b265a585470a9e15345af82c900d22cda27ec3c916c22af44a740bb817613f24a4cb1103221712368c3270259182629088f087af095452241e78da21e6207ac1e7066223340e883d701ea18245ee452b926a14fc29584ea8f5f1ebc5a849458d7e0c9a4a0c6ed0b7922ae197897509d110061f78577141a10023afc2510b590826290855511da16bc27f8167164502b61258209015a0b2410e40ad84961d7c05647af884222aa16ac8ed0f5e15a213fc2d504fe3e3a00dcb4b16a20eb400d88a70846107c4a285cb00ea01dc27b84f90ae6250405682b5856a0b243d74941918e25024a2c3f30bd20fec4b1815b064e1ebc0414941939e1544290846a88ef117c23b493b80c62d1a496c3c90726253a491c19116e51846392861092032d441d68a1691fb3b842e048f18aee150209cc13912891b365a686cd16092396341817491bb222434548bb8efe2d2a43ec61711b900be5a589a5041100a601780288df303a438b8286866b073c01f83348ba72acc37c4047808e174c1e4486b91e224044a44841867226a241cc6c9073d204e03184068fab154c36947d192fa2e0a3d5c389182a261a3bac5dd0baa0cc45e7475f939e10f427c40db8c36036a39ec7d50e7919ee5a480fb01de2acc33d87d08e5b2d2c03188ba898b2d3443c84c488731cc45c042f1957e223417840a1917a2ada030cb510872028202cc15900b2055201dc49f039e15ec01d806088730bf421c42bf8aee0afa302c61b0e590ec61d8897d0c0a299238dc10d10d51a7e0a88b568cd736ac0a8457f8c3625f42bf41a5834a2d2a1d2c71715f50e0e032838307490ace1598b628c83289c420463f940e067212fc99304bd18162108b5085cf0b9c5a445e7927625042d645a9947a21f22cec63f0c8217fc74d450985fe14220e6c1130259011e4ab8955039a011c30245818e2e287c429450182ae02940aa44e9865e1eac3da44e38ebe23da08ec8a716a22d2400d8665023a138a00dc01f0036285c5a844e592f2256433f8b8a89c72d2403783e50cc204640f644d19bda285459544b19af6205a252cb510252229a23bc02b0d45090e00f801b048510be119881283473b847668ed51dde2f4418385c1063a22f432b89a08327064c0d184a08853129423b43e382660f46676847a8743238c2584387847a0f221b0cdcd1bc50d4e747852516b50d464ed8a6086430ea45f943198d9e1d0217ac4a5059d090e1b882f5070d082e5a88b4d04861dd20d2c1a50422082a181c47f09590bb634788e485cf011410a81ec859f21a4173428185da2d2213dc92d105504e609c894e84e721a441c41f595fa25920d8c0650a4209da0d5c9ef181a27b20c7c55b03b106165a68b5112fa2bd43ba40a3969216140518b48823f2d441b887a2807300e45aa84b909762592056cb4b06e200b402b8599043a0832051c66b0cca0dc402281f28073009c2298038810f291c4638608804f00e44778873169a281c19080a3050a2d4c5f080e900722f645f580cd023e0944434899113260ec401388ef04f609cc04381b1147a3054568867916aa15a45a581750b32) (q (ReplayFast.packedGroup 6 0x17541da84b701f603fc28e80070002185c5a5822707f21c5c16f80211322021c0e38b510baa0ed400d83ef0aee2d24341886f0906128c22f83e502322c6200dc0010c2e2d2c11383f9004205344c88087118e291c58a81c716a2175425b84f709fe09443af85af06c207ec2a685470002185c1fc8717038e2d442ea83b5096e291c24580ad003601d40c585cb169217a420883fd0d06258c1f685cf08ba155a056c48b0a9a2c540e38b5111c2291c463800101f6042c0e780f5015611844b1805507ca0f9c22c845d084a082405641fb8c2e2d2c0a684b7044e0b7c0e38b5100020fe42ea8a47118e2c5412885af06c235cc470802113221f8404384ff056a13ac1da8b4d0a6e07ec00d89f283f73d745a884651dc23b342928e8f19da118c2948d7b12fe18b431a8e7b0c2e12dc18b85d509ee2d340ab863d0c86100c3238dc11b5636d46e4885914a22e4c7768f03060e13fc54b8a9d164e0fe438b83b503f628d40e7846100aa0f942458717076a16fc03a8071169a2dec44a876b059d07ee66b8f711cf62d246ae868306a2141c16c8f990b9e3a1417283690a6a17f418e8311117a3d947bf87a91ef6196c312817105ee2cc43118f8d0eda281c11e8af6800f281c41a85af08aa122c22b8baf03f627dc22c845d1436163c5a48577156215b42a68a97169a001c47645a98ed61cd2003c0070a2d163e38b886f0796128a28ec001044e00840a68991010e071c5a885d5076a2f740e78b510baa12dc52386170035128e34188e1140e00d2241c0fb01fe102c0c684a2806b239401a44618916073c59d80ab013a09544b188950ed6069a1fcc2630df50d864348b4c862f122c2f7850d0cd10b7e52c8020856b1e745508a86844f0084073421b940e05f20ffc26b11120a1a0e4cbdb0ce10536463886c80432d2c010814d0c2e120c07488eb01f6042c46589fd16a1053607f810b01f6051c497402181f6042c0a38b15004216a45a64021896e03ec07f810b0bc60bf40a3802103f61c5c166899b0bba28245a883ad07da213412a81c911d614745d78b151696291c463861711ea2d340a68521157a094428b87030ae6220c056881e829b12dc20f84230bba2c5417e846b0b5a252c1258065029a15cc15a80ad11da086c106414d969a177417e84ff05be2a5c28b870310c216f2010c0fb01fe042c0a38a47118e17c45a58b151b8203ec07f810b0bc60bf44758147148e231c30b800116a21754230802107f211ec0a68021096e185c07d80ff0216178c475814704a2270c2bb8b4903fe249c44f41ff8c2e12dc12885771692270c44f88f513e9053623584550b5a092c1d68465029a2d441d682bb096e0004113414d829a23e41978617022a281c78581ff143e27d20ffc1ff0e960aec66b84eb062e0174131828d0df2260a18bcf5d1d9a14947478e7b1bda33b423185291ae635ec4bf862d0c6a283c32184031dc2191c327836116ae29445c98eed1e0625ac45e8f711efe196c15d8b51041a17fc6ae850f1b92290c7418e97169e23f44a38f651ef61ea47cc862502e20bdc59886231f1a1c7426e8317002e19120a6c94f092e0aec25b8b5112960194106806b0b1e0aec29e80cd0fba05322c7c58f140e125c341889f07c20fbc55a84ff164e2a7444a8a7d072609143b3887701d223422c7c58f169119162fe83d905c917fe25b858f8aee08545e442278a7a033446d87dd003608ec0644021896e185c07d80ff0216178c47588c70aea094401088fb101d00865a888c70c2e118425b8b4b0aea094458a810b01f623ac52380ff0bc60bf42ea84ff075a11ac593875f0496094c0c880010576243447d890b129e252c24b806500d608345918661044e00842c782631391118608580fb028e11822b0c5d5147d01f61d78a3a80f301f403c81ee8a7b03343a7452f96aa186c25b895e89db17d416044db89ae0ccc3224377972e2cd21b9cb93108e0cce2ff8e96855f02bc13740c3818600e449d8b4a81870fd40618231045e15ec5a5859b0935079e02f82ae81872d2c0618b51066612f44be80391276079c392893c8667030c5a88b4d07122d2c45683251691030e01c80c30e4a24ec5a540c38072030c49d8b4a818700e406183af0116178412a808f141a281c1cf8b4900b62d2c2cd82b70a7a15c4477852f03b2280418284970761030e061857b1696166c24d40c396a628345a689fd0f5607a400784bb01861ec45a5859b056e19d40d48561005a01941b888e3097e282c46f866f1146126c1bb83730782136c2768333109a2f140ec47b1801e1ec45a448df8e2e0e7c50386c311bd28364d08b4a8f5b0d1c2cd8a1083cf079c3d64a018e1a281c4f749fd846621f24f3c617096e15b20fac1f51275207640e89cb103527860c887970baa29d2140cb4915660a024afcb550c0e1ef20e9c15912bd02f633081d305f202f427a49bb897a160a4d4cb3f02c612a24d0cb550c361b1a17fc2ff11d235cc284499f81ce0aec1434863969a14dc52147ed90c62e721dbcb490b0a0eda340c6810fd926764a384ee93172d2c03182bb040925fe40b8727026513be1e384ee88eb145c23a8ae692272cd439385ea92132d441d487e28e5b2d2c15d872c8e1f03bc53c8ac089cf1c3c43784e691e3142459a42ad80c60ab2462ca1f131626ea45dca1f131627aa44fc683140e) (ReplayFast.packedGroup 6 0x168c40d411d849221f2033cb51084a019c1f440b390d21c5c135806506ca081405c406d978e214a033c25504d601945c6806700da069c3a380b281732d443328215140e09ac03281bd0f2a17545d286a7034e19843a3816500ce02ce0a588e312e101be0378b54810302940b18485029501fe5a882fb0baa0fb2037cb5100de199400f871710d20bec0de879507da177416d81910f9a0b8c16f81a680df2d5400f8685024e2d4413580650afa08341258b53017201bc54d8af3147a051c4ca80790fda095417d83eb01022132037cb53003e049c5a882fb00de09543618775109901be03f801f0f921a142be886916a2219416c826b00ca083403c82fb06ca14845a98135024e1c5c5ce85dd0d4e01bc08e81d9140e23cc0d3874712e202cc5268331036d01fe5a882fb017209ac03283650b1616645a9820d049615f400f8127032a095424a884d00fe22920cacb5105f6162c2cc857d0d0a09342ee83ed0d0606540f6424d914a1fb44c98ac7028d0656149836e81730c5c12a826b00ca0d942908b53041a092c203857d003e04d434281270e2e21a400080b90f922e7456a8acf15a616b44998939140e27da05ccb530afa2d4443480b915e6065205ccb5101720bec2ea825303220b6c56981b6832b21a416481d10d862e744f087fc803f21a418c80f7140e093400f8b51066e1b243fc81950cca06f20cacb53114a2d54135806506ca14842c5859911c6065448d891705fa0fbc5ff807f10990656197892503290b7e12a826b00ca0b7a18cc86901ee2d4418c866503790c665aa824d04d601941b2844d092a2d4c45285990b160c6403f8a3d179d0c665a882fb07c902061b884f10c3901fe4c9806516a608345a881bd0072176c0948319097a0cc4348812d02ce0dc4040807f07650c665e78b52849b007c5a8824d0baa0c6219bca070e2e09ac032833b0e821d1c0af80cd02590c6643480f7140e0f9417e88e30996246a171c11911310b7e09b874715060014330806d007204b2164ca410f21093643480f7062d06ee38b821a817312dc171401f96aa21a407b8b51003e19940de401f90d202e407b801f04d601941068365049614842bb8b5302622d4443481bb05fa213419b866f049a131a0ddc8e316a6281c098871710d2245448d87cb124a24a40dd840f13ee1b24361832f0662066c56685ac849b06040a340f7940e1c5c135806504aa0cec3a080f7020e1d1c09641bb8b7a248c19d40b996aa0194434826b003e04c45a980b903762d4454d814703020b620ddc06504d6007c0988b53017221a41268255062d02e65a8871710d202e425e84b705b206040a3885a817315f45a8886905b21f1c16f401f96a62d54164831906c200e45038b510e2e09ac434806511c6007c05c87cf0f26245c0dd832f0d921d0455d876b02590d865aa8065097a2d4443482fb007212ec25c87c1039e0d842ee8bce86c32d44426825501220cea18cc2c9096e2d52164c2c916a90c5e5a882fb0baa0f92171cb510b0a0bec2ea82e307ae0f92164c319140e1c5c471801f80720194164801f08a20c5a164c57700722d4443482c900ca10942108041062e1d1c39c42c985921e5417c8737116e1e043be42df96a221a417d82d90592064421284210cca18741d982df03b10c6638b826b00ca0c642cd840703c21eb4503834b128627ba18ccb5100ca0c643c980b916a221a416c431996a21c5c0328a0711c600e41b083f506310d864718a0716a21c5c01c85770f7a094418c88e30a5a00ac1fb40b98072238c503871710d216f426382550f2a2bac19b80b905fa0c5c383888d110a0e1a18cc31708420be4164431784d625c4382825900d202bc330820d162a2ea216fc07f04190b662de84c704aa215a164c86903f61f5c2ee85c2856b281c0a383a08437262410d40fb81e203ec273427392fa2ba2133c76d12621dbc4d942279dda22fc3f540a19dda1924781864f12d60282104c2fd0bc507fe25e8ab883f70fb445383e704aa28644348736838f2d242bb86be829b24d410f410b90d21caa07fc8ef141211044f640ad82ae36b40a8408790d20c6203ac2731699013e25b875080430aec36e401b875a194a007c76b0d921cd2003cb530003185c01084b711c2001c463800f101e270c52c8001113d003e0008007169a071c5a889fd12ae25544a98959162a132c5ba889117ce221c11f8517065e099c36440018042071c5a883b511c2001c0a684b7118e185c0008b490c12203c007804f1692006c25b86090aee231c30b8563169224442608bb2809f013c5a481c716a217541da84b7000226440438bb513e5013e027826315b612dc304880f12b2185c2f781ff00a22d32027c95312b2071c5a885d511c2291c46380010b76021c47a88f915622d3402783bb0d92077c55082630b961fc42d7404f8c62098a00dc00f0aee071c5a885d5076a12dc30b8001010e2ed40e7804f07ca10fc2b1400f896e15dc30b834f0ac5001e16f8b4b004205341138991010e23844638a47162a071c5a883b5096e185c0008007001e0d3c02980e500ba20d42d785ad08aa092c245865d0fbe282422c845d0d0a006c2ea84b70aee2ac45e48b650591006e5a483cd0796245c1978245169a1b242d440078002185c5a5822707f21c5c16f8021029a264404388e1118e291c58a81c716a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f40a3812703f610841b8832702d61ce2080ca0713d901ce06c8b5300e62c5404d4073817e2d440398225075221d2039c03916aa2d4c05f8b5101ee01cc25e806501b21c5c00f8b4910b603f40a381e50aa602ac382849710a501ce38b8b55017e2d4407b806504d600e4096801f169221a41c685990b1601cc2ed85d70aae2144468407396aa15d41288065025a2d4417d8717010613dc5038971033a27bc4f68149127202ac080896f024e01cc0fd820d00960dc208ec4970916241206cc88901b1042e5eb835f062d021e0438b4881f7095407d40f7867e116c32f40d996aa185c032801f169202fc5a880d90e2e281c4b888690d0603dc2ea8b5513fa00e419b82590d92042c5a98b15047e0cbc44f870707960bf4220884c821721a400f8b490d060cdc3648717140e25c4032803904b22d5405f8b5113fa213c11e888b110612dc43a89ef15ba2b6c5a980fd047e051c085859b078220741f787f51021042e49f83e112721a34496846b1532077a06ec6c3149a22a439b40d9817e2d5425b826b00ca0e340c485990b160d0419e8b5105f617541d68039147e098c09685df0522024c06a8bcd12c20fb206ac3f307f6052205fc01f169221a43678683066d021e3cb8280803f238c00f80bf010e2d5205fc7ab16a502ce5aa84b70f6d021e38b801f14061b3c059897100ca021c30a84b70aee158c5a9845304b20a8c3e84087810e007a059c8690cf20cda043c717119d01ee09b8135010d007e5a8801f0e2e281c4fc401f96a2007c03d845f1432111421d80b310d21c5c0ca806511122d4c13580690ef204b412c8661000a2c5411f808103bd01ee471807a817319545c9822681031dac167407b96aa007c50c80b30e2e21a4032826b13de1d5c05c81950216125c43a807b017e02040a58661016200143768b53162a08fc5c481df0376051a03dc01f14322d4405986650e2e18fc434806504d627bc3ab80b9032a042c43a807b023a036406a80dd03660bf40dc41b390d20f9c0fd81b304aa1a143418ad103d606442de893f036d047600f8b51016619941098a190e2e01e449f8939023a040417e8a4e837719e40ba41b980f224fc49c8a4f020106ce43483e703f60954342868303d6064416d411d892e2d4438b806500f224fc49c8101023a19e44e581fb0bae23b2085c71713de1d5c24b826b00ca1de401c407b803e2d44237846d06ce02cc332821714321c5c135863f10ea27bc3ab8b55127224fc03d810b020106ae5218b5c8337264c080410b96a21c5c4348065024e0a1439c81fb0c2604b42eb855680f7007c50c819d0e2e27b44f78b5108da2ec423380b30cca084c49f893900f623b408081270bae07ea03dc06513961c5c50c89ef127224fc03d87f117aa16b203dc06513961c5c50c89ef127224fc4b881ab083202ac03d838d0682154a080cb53162a051c1988ac2816702cc5aa40b982020732059c01f143209ac032820d06ca092c29080b90216110c38b88531272125c1e7807911c618fc059811c8217007c5a8819b10d21c5c50c845f032a1114220843b00ca09ac5a983650a42083412582bf021615dc22082bf088a117c21d806504d6101c47183650a4208341258a190e2e21a42ad81b303521c5c10d8445088210ec5a983b90db20c841e98053018a073c15382470bc106ce20785ad0386072c3bc88850e8e1d5c515880f0e722b341e489031085042e58a81b70215066e032826b0e2e214c49c8497003e28641e7807911c602e41b28521041a092c31f811d015e052401c4195826e149a08ec40f16a6019458a85ad06621a3452781bf00721bb4085c259103502e6032826b06ca1484106824b0172007c50c8b5108b611bc1b5836d0e2e214c49c8497079e238c43a8b5304d621a4032863f081e2c542d68ad106622f6c0cd86790d1a0a1439c81df04ea04b403480050ce6193205cc01f16a2116c1af806504d60d94290820d04961c5c429893900f502ce1358065015e0524142407b96a60afc58a85ac80f3248449489ee809b0b3402689330fcd01be4b5899c80cf0dc40fd404d93de27b449c87e6803f007c093804d00ce17745a988a5028e29245e74067940e1c5c434806700de1a9c330406f90d21c5c0378a0700ce013400f86831cf604d4342812700ca2d541358b53162a026c6b9800b04ba1f5431a877f1abe22246768b9716722a2c31e83650a4208345a884651d9a1c5c20385990b163a3c292821b0c863b844388ee11abe22246768b970a6e3dc45a98fc516a21194766877f10d23d742bb86a703e601e40ec807b1b5614fc66b8033061a21647418af106e63a5c7768b4f1e0623f4183831d117a3dfc32d80b30d9227347c88f990fd502ce5a98099101606dc1cc8330813728f45f2407b96a2046403d81bc809b1c5c434804d042202e2026cb510baa01345aa409990ca16f203dc2a1054a04a2026c06504d6238c4348717140e019c106801f0d061a145a885770d4e07cc03c81ef03b201cc4448971016604740d981b9013601ec1f481190132013413740b3803e1a0c342886516a602cc2908135024e21a45ce84c70d860cc40db407b84d60194106801f00de1a0c342857703de01cc03c81b303720e9c09a812705a21a6424780b30b16101c1258b510e2e21a420f83a300f62de40b582cf034e042c3fc8acf0376) (q (ReplayFast.packedGroup 6 0x17741f6415f844a16520a9ce851d2e21720a4cb490cda07ca08ac115022e111a098c5251725026e58a809a824f271c10f41238426096411f410d96a23b342328a6a81f728244f740e58dc2209c40e40dd91ee052205fc2f10e4a138c44486e9163a05f45428a0513f62af45e940b98e5222ea03dcb491aba1e0c1bb4079828e27b2026c717009a2d4c00f886900f2217c098807b0c2e2d5203ccb5300f21eac026407b817e02e203cc07901ca01345098bdf16a6037446e801f16aa01ec367886914b21b1c25b8123142601ec36788690dc603ec0864123969202cc30488ef0d3601440928acf0df901e647180dd01ca1a44026815314262f7c5a988dd003e2d5403d86cf10d212dc03c812717be1b8c07d8122824f2d242bb82510d360144092878b159e107207dc743089d039607d848b01ba0134509807b0d9e2d4c00f8a5901ca1b8c09381730d11049e50986cf0d821b8c067815f11c6258c093870881cb2d5425b80fb009a284c367886900ca2d2438f80e50b4212dc1df80e1086e2c64131856b05260a643df816f11d9049e058844e81f72ee402640e1857600e4096407996aa01e43cc40dd809a2d542bf804d0d9e2d4c00f8869024e2d540268a1300f6037407d80e0824f2bd40c1869110be049c0c082da830701345dc806501ce089a07dca130d9e21a425b8a5915ea06640868b490e3e03ec4be8060821b284c34186cb15761c2445984011019038606e8b55009a019411389a701c21b0410b8b4881bb2ee40264079864a1b4c25e8388809b1c5c0cd810d01ba01e4026801f16aa186c03286c703062d5430d85a100561f642fd410d80f2007c5aa804d0336186c363810d03072d4c46e87b3065e1a3c0ef8b1500122f7c3488869140e0ad4154852d030e060c2558abd10aa2eb440f81c115de1d0c2cf410d821a00e20cac7310352224a086cb5110d22d540cd861b01ba168403c86910752281c15a81e90e92069c39c82550d0a003441740dd80f21a4400f886916920ad43dc82a880f32d540cd861b16a20ea4032848b00f203740ca845f0a8a033c351834d0dea09140e7810d13a906560cd80e7003e2d4c0e580d900f21ecc0cd848b10d20194503819505761c140ef806901620014126839480f3066c073801f03962d24026819b16aa2d44032825d02622d4c07e848b0c360ea407b870501621a1c41188e3028e01e206ecb53009a03f4341819b091621a400f8065140e0aec42f80dd0262051c1f8425d90d2217a0e5c19b091601940e580e68337007c434847d140e24fc49c82cd10be04c40cd422d962a014210ec7630ec211d2026c7170099035649a853f1791013602680d50c31052636d81d081ab01341168b53003e035434788dd16aa12dc3d98b1503be1b1c50388e304b903664138b6b059d03565a8804d16aa21a406a83ad0866296425b848b00ca238c01c86f50472257c3038b490fbe036206ac22d16a6007c0268a5900ca0352091c21d0246212c128869a81ab238c503848b16a217541d6803905761c1409680d501621a1c0a484cb16921a0c383821185fa07ea0a4cb510baa1fc42f485df1032092c1068211042a0522026c01f10d2013212eca8510960942026c47d127e238c503863f004601345c2885e84a7281c31f80230d5d093633081ec846f2b5443a42358066218a116cb5516a227f2113c48b0395087637681df0d0e1b240b986e281cb0d3c2a280e50d0a281c39b4217846a181c0594213963a1aa2102c12305e907b6032824b04190736290859b129d04fe5038b49027e20b445786c483970b0c3bc41c3892e289c3bc41bf828e2bcc56541bb8a6e21620dccb4f102506de38b821a836717b42704197802e2c7a09ace83026905ee59c8aab0a1d052e59c803282032d441d486a70916140c102810103b105265f4889c826f02940b2814a826b1ffc1b940fb96aa185425b80fb0165049e4198ad68203227457f40fb978208dc2f740d98d06281c39f88e5032a065c01a40bf930a2b5a05cc3310779021e6d58b3480e7095418b401f91c6222403980d9003e2d245a9888300f208945aa80d900ca09ac0398a070e2e25c400f8b4916a600e43bc80fd110601e40a38259162a08fc44588690d060cdc06e80870c36281c4f786c9047a1a0c1f0868d0372286c0ef81bf02f624aa043c0d900ca09ac0398a070e2e25c43bc801f1692220c03c8259162a08fc43480bf109e021c341833700ca09ac5aa8a070e2e25c40a480ab01fa051c0f28553162a222c44186c9047a1a0c1f0832f0d1a227c38381df07de270c17e81bf02f6230c2158127078220242ee822d125901e611e8683140e1c5c4528aeb07c22bda039c88901b201cc5a98b15013501ce5aa80730c3601e4112887480f3019413580bf16a203645aa807316a61834309884f05f6007c5a48079097a15641b289cb043a0e2c05c85dd179d02e634a8a070f46229c07d814680f30194434826b017e2d4406c871716aa00e40398f7116a63d7430d8f0b0aea0bec6b9800b003e357467681330faa18d45cb8f991f8a11947668b49116a3a3c4838ee10202264c09385dd1b5605446da8a0712e201e43bc825900d23a946e08537162a1dd45ed8dc9047e1a344d7885903be0c3c0028643043e100c59a864709c2193c57880b8824f0194135812d16a21c5c4348083140e) (ReplayFast.packedGroup 6 0x25c47cc8d7316422e5c1098b3f16723f146e48dab10b2060a081c59b0206018c03b827681772d4c5aa80a516920a5c27d81c7016e1c5c0088b510176222446e87b303662d5458a80b701760a440528b490aee00441a5858316aa06d4112808c836b09f40e38b5116920a5c27d837106f60de41be882b0ea506ce4718a270c820a9419788450fc60d0c3488774817702dc5a48b55140e357c4248ced026618b40ab80a500222d4430b8fc504fa0a5c27d8f0b1b8214dc29486370e2e1dfc2328ecd00723d747708f710176238c4b88d7316422e5c59f8b391b9236ac42c8f9903072cd418782be814b02945a94165855a02ac19a40a5816e02945a486d3175e2d542bb85690a4201347b88f9911c6357c4248cd705fe18b40ab8f0b0e2e1dfc0088b510a6e37047ae8a0713f235cc2848183046e36ac7e2816483072d442328ee11d9a149474785371abe212429486371cf618f432184030c8e193c5038cd705fe21a45aa8b490e2e15dc3bf8b391b9221641518eed1e0625ac45e8f7f0cb6060c5a4877f1abe335c17f8b391b9239ec5aa87170aee2d4429b8ee10baa08446d58f91166a189427081711d0603041a98a3683073f14379824d044e1db433f873c82070b2c070c0ab0559029605b80a51f323dc45aa86171f8a357c4248cd705fe18b40ab80b716921dfc00885371b823d741368dab02c9029623d804d1f323dc45aa827506360a0c13e8d5f1092335c17f862d02ae21a405b8f0b1b8214dc294863716921c5c0088b5108ca3b3401c8f5d1cf6281c5df863d044a264c05d885311c6125c0a78331020607944d88679054214842ae82550d921cf442788c9014a1ecc01481b505d61dc4449820101c1040e6768f7116aa09d418d86171f8a09f46af884919ae0bfc316815716921c5c3bf85371b8200e477083310cf20a846b98be30e7a213c28480a50f662ce40148b3f1b92001442c84eb020506065a882ff08ca14dc6b9818082cb0bfc5a8846511c635cc0c0414f96a211947708ecd1b8214dc6af88490a5218dc66b82ff0c5a055c73d863d1d1e149432184030c8e193c4718a0716aa185c7e28b1516921c5c2bb85b5042219543f58f911efe22f44b58f031dda0a8c42c8dc91b5636d2081c1b3014102ee05b8b4916aa2efc2bb801116a200e42cd827b055a0d2c2c180b101560d241ca8a0b109e0a8205bcb55002202ec5a881c716920a5c27d89d10122117c48485d706e20ea43c0877d0c36104c2bb871f0b32257c4ea818b020607c405b8303134902ee5a9816516922d542bb87ad0c122c54434861b0e2e203405d8889039601443d9814f173505965aa861b0d25053e4eb86f0817733b40088b5108ca3b847668b55169215dc3d685251d1e370429b8d5f109214a431b8cd705fe18b40ab8e7b0c7a190c20186470c3620340268f710c120ea438b8f5d140e3e6438f87bd0b1616642208dab1b6a372442c82a31dda02ec2208a07057621a45a883a916aa2d2438b85770baa17dc4b68299052604a43ca833b034e1a140b240bb9f8a02ec2ee821103060d4c74184e10bd6340429f81990102227410181868177013458a8b5515ce229452489df028e0d0c35582a1099629b4427881e802300443d58b528023238c00888010e2d00465aa86170d262d54154861704f20efc3df80bb12fa2bd401c89ff0742088415d848b164a146416281250f1e053c14a834f05920a143038aed0ad22ab416a8b530b16083c5d78b070e0608044a48010855302ec01c8b550c220aa213ccb5511c609c413c82c50bee200438b42c596aa185c57a82c5169204943c78563059315d41f78284858b2d5430b87bc81772d54471897d15ea21a438b86cf14062e3c1d2813b0d0a2d4c44d8a49148e1c8c3608b490aee02ea15fc4e10141053e46480ab020a053a154cb49052e071c1df848b168a185c58182bb052e15142fb82e904c500962ba83ef0aee009205dc0bb02c900a65a481d90cc200a20b2cb49007205ac15d8971014a297c0ec40bb8d9e21a400285a50dfa1bb40c885dd017615e2052c0a502ca053a153c3a900561f7a0a0c2c502810a96504845f079d0a8e73d8e8f0a4a1c4a150c04d13590a46290859b150901be2e0806e850b27fc5ca42819d060d4a137c3510b9909761b886d8849b238c5038f89131a089c12686b514ba252a12cc8e30a422af412684bd1492150403c424d91c60d645e78aef17dd08de1d68b4914b22a04467823706c60d7c085807f04aa19941db421190d23e1c7c482270aa2000c33f897906e20842113c931104e2d2426e8931042a1b240ba8685013104fe1cf8ab30d8604fa080c0630b360d1c36389bb088616d408042178156106a093c78313b6049a109cb49052e2d441d685d50f5e1df2102ca1d13f627ba0e5c70b024208120cdcee106ba066c77641c19dc2192c3238eed08ca3b2c09a419b90060ccc4094029805207ca0cccd030ee23402050c59d0262100c0504187865e29a40ef41839dc23b541ae830082d7015c0b580e08303142476688490a5218dc7858e8f1dc236d46e48859061e2cd4270859d0262100c77686471e06193c4b588bd09de3dfc4a3865b0b821fac0a98f911f0e3e245508a9f09d6141c1fb8cec824b219c08b812515b104c67478af1026105f61df83c315ad051620b814482e71e540f783b71356))) (q (ReplayFast.packedGroup 6 0x26c43b984f304b2259c0c3404796aa2d2438b8b53001212f40338bcf0bba2c5455487ab140e026c5e588e304222ebc0148f5d15de216c0268ecd06b23f143bf8d5f08ca3b8402382bb00122d5425e8b53162a01d4080847c808f011c29288490a52335c17f862d0c6a39ec0ab863d1d1e190c20186471b8214dc7b889df1e16193c6b985091672372442c82a31dda3c0c4b588bd1f321bca023c3430792011c441879d01b20cba014c2bb16aa00240338b5309762f2c01c8b15097212f45548bcf0bba21a43d58b490e2e09d418d807901460bec00f87a307da07ec0e78255011e2864342813b005207ac0028191128101e65aa80091f32019c5a9809b04ea0c6c30d8f0b0ab218343098283057612ec01c8b15097212f45548f5d10d21eac5a487171ee211f424b8be306e201d40a783e3015e143420c81cf0bca095c2f0802f04aa05bc0d3407584f6179a033c009096e2d52020c0911465007e02e87c080132d4c004801f11422d4200fcb53003d00962b7858b0ad1007e004807916aa0094020857704a2007c004880d16aa1c5c58a8a3d15e62f3c50389f9009a2b8c5818239047601d40334079969212743cb88690cf606fa033c32f030e252c27283b905f60ca43058976804b010400f800916aa036c3698024808300245aa861701362d4a012cb49156601e200fc009003e2d4458086d50415007e5a9804100122bcc51e815f003e002404d8b15147a22845aa88e30e2e00944348a0704a201d433884e502760954085404180122d5430b809b16a5007e38b8b53003e00245aa861b0f7a2d24349813e803f00245aa834711de21a45798acb13be01341a18697151100460d4832880131c5c5a9801f16aa0044061800911c6289c15b8b9f16a227f4020823d0e420234008801f00ce02745138b9f08ee2d42046c08d0c8208140d78991013e051a020c06716aa004400f8a27173e2d4415288450f02027401c8b49038e15dc02086a70bae11f45a4861f0aee01b4153802b091211fc17489a517461cc204fc6b10f1a16441ac888509fa0f2423a8c0114ce1acc55685b70fde07b204ecb5507ea007a033c01f11c6027c5a88b5300222d54061801f009a238c03380bb144e0d0c4fe809c813f25f448f409d801208f446c895512ae0ad43b08a4908e9019e5a48b550022019c2bb801f144e11f4015856280cf2d541fa801f96a62d5404e88e30022007c5a8806f056e02bc01c806702ba1eac1198587164a0a540088233100205f416a409d803e2d444be8b550c362f0a037c59909d901b62b985db08e2279200fcb5316aa0044033806f08ee00e403682251326264404e801f0d421e3405a8bb907c6056c0888113020e15a43c38651037902765aa80110186019c15b803903a601bc23b806d044a238c057815d1692071c2bb8413009a0dc4128814509921c6c1f1406f96a62d5430d806f00da03f400f406f96aa0044434828304ea186c03380391692071c2bb8663177e08941f1809d128a0bac460406d940e0b32033c18516a600445aa80c300720134036806713262644037801f0d421e3404f8521016a040c050409f96aa0044036809f004a15a205ac3ef0aee2042037c06d00ce2d545a4857702063c2c05a8ced08c614a46af81330c5a18d400880391b5605446da877f044a3dc44fe87ab1d9a3f142328cd7015e030c74782b71eba3b84292885303861e940fe8d730a1200cc0dd830f0c86100c323864f1f3201bc0c482fb16aa2d242bb836306be296c0b9406f9d9a3d747708e7b05461bfc23181330c5a05442948635061e01bc37983c50619040e008802b0ac502d65aa857700da15a2052c549016a150c5dd83b080cf2d5403688e300220adc01c866f023a0abc052887516aa238c00889fd0f5600ac1d480f70d06281c0338562814b238c5a4857710ea00ac2b1409f8056126a036cb550c36027c5aa861b0c1a184c13a8011056e00e418d80a50b162efc11280af07c6281c42981c30f4a07f41b881f300da1a142f285570e790296141801104ea2d5418d861b004a21a401c8567177e089404e401f932629e400f40a187c6238c05088d91072292438c8771030d027e07e80a0813b23bc5a48663015e0adc503885312e21e94286837114ca027c0e7800d013a095401482f9016a0682008c01116a501e641680a080231c5c05280fd01422d5403c801116a20ea408188e3014a03f400f88a30cde00e450389e30d260aec32f81d31212080c0b585550802273c21e811482d7020c02682fd0fe61c1c2f18499065d045617e84f882072d5430d80a501fa028203cc0a501fa1c5c471807900222d441d480a501fa2d5408188e3003e19bc38b8683140e23641cf82550d8620fc4f1816b00ce158c02684410fe60824426406790ce2d441f78401006a0bf410180668207029407e8b550c36028200fc717132626440a386b1003e02ee3dd88d281431c5c471807990ce281c12980bb00f101be7478f5d16a211947708ecd0fb6100c323864f026202847418eed09ba3a5c7818115169e01ba05dc01f097d02960528b52816f124c0318500814b2c545aa8b49017615dc05282910ad102967b88b5500722d242bb80bb0576029458181031abe212467681330c5a19ac05b88e3052e13ec0e38f0b1b8214dc29486370e2e1dfc0088b5108ca3b347ae8ee1140e) (q (ReplayFast.packedGroup 6 0x1a2c51389ff05da1c2201ecb5516a6013c04f84b70056185c0508081047208ec5138b1515ea1e3c0678af50f1e289c477860705da27fc384803d0f65033e41a88e301930bb444b8b9a807b00f443d87930f121e744ff889117ce27d411f89b5159e0f2447f89970e0d027e0158b550142185c5a98081019e238c51382ed013e236c135822d0a42126a04fcb51075a00ac5aa80cf11c62d4c0408a2705da185c0508b150002171c41a8897173603240f2809f04c60ee433340cf80562d54050861716a6020447780cf11b609ac58a87b30d16093c5138b9b06862af4348802b16aa185c46d826b16a60d6c11e80a1162a0ac415e8b51075a020425b85d500da1efc01282d5025211a4252820f037a0bf43818255103e0d543cf85e281b32d5425b82d4819f08e45aa823b0c0e020423d40c9962a1b7c12f882717120742027cb550c2e013c5aa861717ae00ac5aa8b530102185c06488db04d6028434587b3144e23bc5de84b704a22e6a064cb550c2e08ec11c8312802b29ec7c886250c9225443278f65023a3dec00a40bf84fe036205cc16505fd00ee5aa8617047208ec54684cd007502d659a814d1225028611989dc8103020401582bb019a2d5419686170df6166c11d84b709210206040861716a9020601586ef1692020406682bb06fe21fc46d803d014227fc5aa84b711c602d414e802515ea16fc2dc823d0a760274142832f05922ab44e1870705fa13dc27f81910a9617143c4812d10520e4c5b840b58d9a2acc09e87b4814300ac15d88db047608e4189403d904a00f2040cb550056033430b86fb0b72171c2df85c904760aec1bf829d0d760cb404e8025010102762cc82c081032d4409484a505e60324082810f037900e6218843516bd00ae01c8611001200e44b98b5315ae2d540048a1f007225cc4ec861501022d4c46689a700560e0c24d408196aa12dc0048b53119a287c01c8973163a26fc04e8b4911c62b2406786150d8e182438f80b3129e0e0c2248081065d02765aa8009143e00e425b89730142276430a88ad16a6233458e89bf013a238c4ff88cd143e04e2050c03900122964564408d8c9e053a01cc009007202d45aa403996a200e45a488e316aa071c2bb8b530012233450f89890cde11cc38b80b90a4607344ad8b91121100e60048039016a2d5201cc0390012262452a8b550c7200245a98b130072288c392898916a211cc4668807017e27f425386e5118a21140af4039811a00e41618063092602bc4544039801226245a98b13011a018c5aa859b01fa00e415d882b01ca262c07a81470142186c30b8b0f148e22c450f855e8143018c15d8407001202d443386d307820fbc0504147800a1b4207ac84f09260e5405889f08143163405040b993d61c5a046c00911c62d4458b808d13d203d41d4850501720cc45a940f580122c5c04689e9143e26245a88b53119a201c25381af0e52239c37388c504aa109c41040dd820e051a046c71716aa185c004898916a225ec50f88e3155e11cc15d82ab076a001c5a988cd100e03f404680f501ba2e9435186070406067c197805482cb1c9c258407982661c9c03c415f9452109c0de414f8e02053a09cc4d30e12270c09c415d82e2056e32c8f7082b33a3c2928642814302840ef414f8caa25ac0838a7b028f03047c8813e828b193c4b581418caa29ec0838f9105ee04fe3128100824b3bfc18841238c023e3a08ec3c70cad046e1e38f80822b22f432b41138a5218da005c00b0c6d044629486348217002c31a41079f8a189a081cfc50c5504067e2862881b3096c16988491af614244748db515162d5c5288b931dda3c0c4b588bd1efe37245218e831d2e2d3c76a8ee91dfe251c7b28f7b1f26144c598800b0c6a18f43ed84030c8e193c32c817105c20ffc7f7405d80ba164a05ec1dd0179034e2fa81408187146c5a840bb826605ea05ac4b703fd028e388817e81431a045a4409f81e21c3a006c0df001901b6306806c813b04945a6409b862a0bfc287408d82b2015c0964081963a048a03cc0d3102d01d673d828080cf28b44a64055868606c44a7404d940e13a2023ca1f11c61b5a014c7d30ed2099a004c00916aa2d4c0148b51096e1eaa014cb53005203f4026800916aa12dc25e871710b612fc0a34029969200a414b8b5300ce1eac5aa8009097a2f3c58a85dd15522f2c0e384fb06e21f8c45384d5106e046a014cb55001212f40338b5310b621a40148889162a2f3c577804d06b21a741fa804701862ebc51388e30686255c1e4832f043a064c1ab40478d3a01345a98b5505221ecc24d88ef08f61b1c4ef86d680532d54004806716a612ec5e58039162a12e425e8aa9179e2bbc2ee885b009a21a41ac87ab16921c5c15d8029008e059407b801f14e6073c5d780ab00aa0acc464825500f201bc03a847c80f3002425e8b53162a2aa45aa8047005203dc6e0847d001212f45a98b1515522d54033809b097612e45a48039008e1eac6af884919ae0bfc3168029057636ac0a8816501ee3d747e2877f1ee2301c7cc818080eb125c60389d30f4a258c39b873b035a1a140b7822b157a296c5af85e502890156138805501461e8a023cb550012019c5a984bb179600e425e8b1509722aa402688690e2e281c4718baf12e2011c06180af123a14340408731039e178412a813b0e76) (ReplayFast.packedGroup 6 0x39ec6e08cd7087214dc0898a0f1ae602e4316815716ae1f6c7478a5109ae281c3678af501fa3e64090828d1b563dc443f8db50a7604ec5cc893100a100d65a88ecd08ca0a8c32387010c9e25ac7cc80f5147201d45cc8dab1b69008e6f68e7b1b82335c21c85370226283c5a58d73017218b40ab8b570fb600947708a0700462d246ae850916aa054c7858b531ee203e458a8f5d006a2d4476684650806191c3278f9908f633b401080bb17323a0c09a870112d603d453d8a390cb20da408380c1020218947c889cd126224d44ed83d8806b25f457a86c116fe0482011cb4b004a281c24982bb00c62d4c07c8b1502922d440438d5f10f21a0c20481d503b607840ae8219072220f407480df01c62364472802316aa166c13d855306160d2c1d981e913de07440b281370cc222540028597006a250c3e586a4810f00945a98b1502922d442328ecd01f23d745a5877f1bda39ec6e08cd7087214dc0898a0f1ae602e4316815716ae1f6c770850916722e6474187ff09b6070409a8701060e2d540a98f0b12d63e6407a8a39010e0da20a1cb5108ca3b84380896b1eba37046f68e7b19ae013c07a84dd028628e20a9c61b133d05264be8af515c9050e1b4819907b1021e66b85090efe37b404385f2828303a44e0412185761be207ccaf305350356364875d0b4d013625e8834806b05d40a181de804b2d340a98a0711c60e5c0128009169500960128153009a2d245aa80d502a601345a48b550c2e1a0c5a6887911c6281c5598b4b0576220437c8adb022e00d206ac4b71eba3a3c2928ded1cf6335c21c8d5d05fe18b40888a0f0c862d4c30b8b4d047a3dc44718a07072e11ec6768f0b169635cc15d8141013e1be44be80bb10a623645a88ecd151628947cc80290bde100c5ab8b99024102fe5a98a3d15e62c540e4404d804a054c23d8b550c2e0a3443f8dab16a63dc46f688e3140e0e5c6768f0b169a335c21c8b4b1ae61dfc15d86fb0172220418486f901c636d44be8adb15aa2b74429844b16a2286c5128537009a3d742bb85ef04a237045cc8075017e035458580f8817f3b8451c8f651d1e149473d8cd7087203c450786431d9a100c5a884650c8e034405c815116ae0a8c2858913017e17cc6af82e5047a05247cc81a281f32d4c27580d5118611aa026c8e3140e139407c8bdb0ce2270c0264153969a057c5a581b70011048615180751daa005208bcb490242045c40a8ab3031900560a9896b1dc2119400a415f969618645844147962a1e843d9413d92ca0aec143408d9dc2119425a4025969a00940a38b490d822d4c044c133011900965aa81630c2e057c5038b511696166c25b85d500c61bec146814101c6037c43f8089044a18bc50585e9136200942b483ef0ae604f410341658e5a1d543ad86f682c72d340af8b4b0b0200220afcb550c2a1b1c5a5415d8d860f7a010c68310f2239400780e90041054e2328a4a81f32d4c5478ac481a71664069407b9aba335c03d80f8829f02d42f94139890204e20a6c54f0ff62a7c1378074827b04a409e413f96aa166c09f4149805229dc4d9412d9f0e3e242578b3f0a9a059c09641458c2e051200acee90029051e5aa86170649038615d80df01c1051625b884082831bec471887281e3034408840ef81e203bc38a8532827f15ec24d413d85fa09544d183e682671c54099413988b2115a099c711066100f67708ed5033600f2096c16916bd04762168144821f054c76a403d9dd200f2082c53f08f103f6509861b0c2e25f416687110e2a0fc206bcf9101ad03de1d4861b01ed037608e80dc81f313ac2f540f59eba3d9408d87a90c4a04040ae80c081e702bc2548485123a0abc0b18b3e81cb196426f40d992d60c7c08e8b67020e3e4409f80c081af045451740cf82660f42050cf5d009d027e1e88b96809f3b84232804e812f0f44231408d95ea2c5413940519d1e39ec528807500a1020608080c080a33a0c0e0819b0289013e323808c807b2cf41838140807336146c38229043e088c01c403b807612dc5aa403b8076185c5aa403b807600ac01e8b49019a09945aa8b49052e02cc2bb8569090e025c5b7826904c500ee471803b096e2d5201dc03b0c2e2d5201dc03d0076014406b8b51075a2d2414b85d50ac20bcc0274051807a00ac01d85bf0b66236c5a883ad16920a5c27d804f05e6127c29884c1174a07dc07c81f2809f13ec5a883ad01422d2201dc02b009e00f45a4829700760a22027c03d16a2020404f80e9019e2d4c040802b144e0bb401e8b49052e10bc3f885bf11b609ac0278050819f0a9406b8b51075a2d2414b85d50f5e15840a482f301e5028607985891201027e015803d16920a5c2178b530102263c51382ed045a013e128857716a900f6015808116a62d5430b80a1009e00f42cd809f13fe12dc24d87a70782238c1a283ef04c6236c13587b30d16134a04fc8e316aa12dc5aa802b0c2e00f41e083ef013e236c02782b1057a036419582fd019d036601e802b16aa185c35c837506f62d4c040809f11b609ac0508b1505620af45a883ad16ea001401285d500da1efc06c8469025212b43c083e902f2076404885311519033e5a883ad16aa185c01285d500da129204fcb55007a185c2cd823b047215ec24d403d91c600ac5aa8617007a236c1358b53009e027c05080810f66)))) (q (q (ReplayFast.packedGroup 6 0x12e07a8a3900ea218c11a809b003a1e0c2954047969221e434188e3140e2bcc5598797098a05dc1ce4035808e2d4c5a48035169a21e43418a071312201c0ae83f0808f008c0238231045e2e9c0738035169612345aa8607143e2d4c466857712be168424d86ad071e20bc1c1824b03ae0832023cb550aee2d3401a8b1716962d4c0238203028e1e7411f80b10dce201c48782c712ea2b9c3568be30bba1124220889d0d6d011e01a8021169a2d545a582bb01ce1f0c5a9804b0aee0cbc02888e300420cbc5a988cd1696008c50f804700aa253c03280770d5a181c22486f480a3103402888ef0fee2034356879f071d014651688cd00ce01543ac82d6809700844668b17169a1b2437088271712206c1258a071232238c50f80ef100e178c39b88f900a900de5a58215111d00d601a8b4901ce2d54397802116a20ea44718a0708ca3b8476685251d1e37b473d8cd70872357c17f862d0222283c32184030c8e2d340118b4b1ae60aec3bf87c30a120a2c0258dab05322a2c0198b5710c60a8c03a87011daa0234774831f00a208bc118806f0c0e04e42b2803716bd01466d5877f1f3237b46e08537166a17cc17285fd024a03d457984e517b61f940284037825201a201ac0e716a20ea42458a07004600d4118822f174e2d2c5aa860701a6197c09c849b091a11742c5809316a6148401088e3015e2d3443c8683006e1c3451388d917361d943a4820302aa1aac02b825c812718ec049812911da01a62f28b6c80970bfc6d58db4807b1b7c06a403596963dc45a98f9916a2119477080211d9a37b466b84391ae602e431680ad16ae0a8c3808e7b1d1e29442928dc1169a14dc0898a0f0c86100c32388790d06281c07c8f5d060e36ac6da8b991d0601d476a803d011a3ba47c38f8901ea2a7c550854f024a10a427585fd19da0b94285814e804300d4010861716a900860108b4d15ea25f44528b52806b00845a6803516922a94025802280bf04cc5e7404b96aa2d2c39680e10b3601dc2bd849a806b2d545a5859b00422d340118035047608e42bd857713cd00d657a8b5312fa2292010cb550042008c5d58239047604fc5a540218042281c01a8b4a80432d44010849309b2281c0118ba7045e08c439889650af6017c06e402189262d4426c84651dc202845038f0b1d9a2d340118e7b19ae10e45a58d730012018c05c8ded0c5a02b4435872d05762d5c1258077080e1f6c4b284030c8e2d4c07c8b151eba193c0108b51169a2d2c011872d00ee2d4c58a80f909b2259403182bb080e166c249804b014211ea025c0e100d215ec18586611376235c18289b7017a0e12010cb491aba1a0c2848f99020a33b449b8069004202ec025812717323a0c09a81431ee10416386873d0e8a1d3440c405f8e1a017a07ecee108ca1c02077c9890e2a129a06ec1e70615017e0118ba703ce2d34057805f02aa1f143b2873c814326845a540878efe23c202dcee10219008e5a58023169a06dc00440519ee20142011c023169901465b380dc8047008c5a58a0716aa054c1ee403593420f72014c0ef094d00963678afa8047014474785251bda39ec66b84390142357417f862d0222283c3218a07169221e4341802516a62d5411e802300b633b44718b4b1ae6295c2848f0b01762a2c5ab8a5109ae00a402885251d1e37b473d8cd7087202846ae82ff0c5a0444507864300b633b45a48d730a1202ec5458b5714a2135c0128b5316aa008c5a58a571e1601bc7708133024200d41c4860d08ca3b3432382a30e0225ac18f80f91eba3dc47cc80f5009e28e47c38f89095e0532014c0870d82236447289ef1d9a28941518b151f3200a47b8804f1eba139408b85d281e733b400b810481970ae407940a196aa2d4c011805b015e0ae4676805111c614947478ee1140e37b40128e7b19ae10e45a58d730efe295c05c8f0b0c5a04445078643010e11947b880a112e2200476684030c8e03f406f80e30aa6198c4b282610196142c7cc8b3915162d5c151870101b228e403a8dab046903f6012805111c62d4c5aa8b4b0046016c52b80871d1e14946f68e7b19ae10e46b980b90c5a04445078643014220047668403140e25c47b88f0b00de0ae4143828f13020abc30682931b5626a40a88b5705463e6402780f91eb9032e68089350a7e04bc0c740a18046016c5aa802500a22d4c5a58a57010e3dc42328e8f0a4a37b473d8cd7087235cc05c862d0222283c3218f0b00de1dfc15c8ced1dc203a40a08133051e18341498dab02a236d45ab8a5109ae191c1c48ecd01960a8c11a850b1a0214fc4d480f91f320282065c13307123dc47708e7b1d0601d40cd8a391f320362053ca250051016e23d802316aa295c5a54051804a008c0288b53014e021c5aa84d900b5029e5a4870d154a23645a88765015e124c5aa84d905722d2c57e806312ca0552028c023004a2d4c0288b55010e136402dc1f516950146011805116a6009458a814916a20ae40d2849316aa1cb402d8257014e089407780cb07e103664b5831f01b2101407a408796a225f457a88a480a3008c5aa861b14c500d61c48b508047008c2928ded1cf6370466b84390a6e044c5078b4b1ae602e4316815716ae1f6c7478a5109ae3b840128b5516a603e47ae81531e1600d45a58b55004a008c5a981531e1603e47ae85251bda) (q (ReplayFast.packedGroup 6 0x3b84232804d10e2193c74780030a6e370400a85f3010e3ba44a8801b0ef6016c06b800f126a0112019c003169a2d4c58a806116a22d54003857d08f60cfc30d86ad0066289c57385dd0186109c01e88e301922d2c004803480e72d4421185d70bca0fb45e380fa80e312f45aa8007003e026c307401380e201fc0098a3512dd01c625d84b900e5017632a80fd00aa25ac04c405787560ebc0ca807c8037015c32c80750036030201fcb670cb2015403880c0806b001c5aa857d018a00d40038b55067e00fc076805c806b02a401a896881370cf403fc73100fd00d60d48034813301a417b407f8cc604f2039c73114e101c6080806500e202d43bd4061969a000c57a806080d302e4080406196a625f4452403581da03ac3988892803704040348f8d016a048a001cb55000e2d345a580090c2e0aec04d800304721cca001cb4b169a002415d8b550c2e026c25b80070aea094400d887902422c2401a89e1075a18843f884b303121ccc2988003017e29bc0308ad315ba0b6c07f8072806b2d5430b812111c62d340038b51140600d439981e9119501865a684c30a2202ea001c5d5075a001c001867d023e0dc412a88b900fd006e5aa8b4b169a002430b8b53000e2d242be801b0fe212dc12880610baa0bec15d830901660ca404c8a3d146902ce5aa8007096e185c0c4406196aa2d345a580090c2e001c5a4857d16a2280c36782bb003e0c24030833d0652098c449818b02420a3445b868503de07e4267406196922d5430b80b280372d345a48b55000e15f430b84b7017a0d0419e826300362d4450186cf15ea018205ecb550c2e02cc5a440bb8dda077c36485bc817329ec032402590f21a0c012406196a215a44be8060816b25747ae40a185a6042a029c2bb01c6014c586409d8296218a04dc23b01be0a1a04cc0070b0a2d4c0c584c114a616aa049ccd71ae601e40118aab029501165a480070b0a2d4c4e68b3f0d92209c022821505ce21fc04c40898a4a0142043ce8f021d01ee07e896a80f310e405c8b4a80eb3e4c08140719f262712034cf930a25019e7c8810280cb3e444e240579ece3dea02acf99020d014626b8646806712f42b1400d80260032011c0231ae6142c31980331695013e1878158809b17e40ac403380661c9c04d404785262d6201ac6770d79008e03c8b4a803f038c00f400f9b8214dc14f4007801e06dc003400f969a001c0048b4a800f2d340118035000e003c11c823b1756011c5a68023006a08cc5aa8007001e2eac5a9879d163a08fc37384b70aee0944010404796921a0c43c8b53119a1e7458e804716922d5430383cb081616c402684a0808f238c4834021900e0b1a003c021000e0cbc01a8b55096e003c0118bab11c6287c0238b49113e270c1ed8b52808f287c471832f16aa15dc2b48521129e23345a94007969a011c5a480350d92209c43c85bd0f1a003c5aa8021000e0142023c023006a003c11c823b0a5e281c1ee4015969635cc043400f96aa2d4c0118035047208ec5a6800f142625f402a852f16920224360400f806a00845a98ee10a4a3a3c6f68e7b19ae10e40118dab01e2283c3218b4d046603440ab8b5714a2135c29b8dc116a23b3423282a30c8e03f40078d5d05fe134403a8ed5011a0c7c0238f5d1f322d2c6b98509002a3c2c23d8a3919da3d9408d815b09be013c02d405581120b32027c2e50be601ec00280b4802b00d401185bf169a00841198b49047608e434188791756281c5a5809d1ae63e640238f5d11c637b466b84391b5603440ab8b57054603f477085251d1e39ec0788a0f0c86294426b84650c8e357417f84d100ea3b54046831f1dd2171c2e485371b82181c073848b0cbe01c422e85631ee2212c53d815b002a051c214401599da01ec2f982e50bfa04947b287a91ef61ddc7c68b3f025a015c122400f96a600844718a0716a237b45a68023006a08cc66b84391b5603440ab8b571d9a0a8c07e8ee10a4a3a3c73d80f1141e190c52884d708ca191c29b8dc1047208ec5a58d730efe02e426880751daa023418f8f991ee214bc785847b147233b45b380e500b60b942f98b350a12142c6af8d0103321a0c43c800f085a00547ae86971155012e1258036806b00d4025804f0c362d52028cb870435013e50383dc80972d340258af516a625f4452404b96aa2d442328ee11d9a00842928e8f1bda39ec66b84391b5603c450786430806191c068803507ea33b430d8f0b169a2d2c6b980b902a236d45ab82a30e0225ac18f804b1dc22d4423280211d9a37b466b84391b5603445a58d73017205445ab82a30e0214947478e7b01e2283c32184030c8e00d430d8f0b12d60c7c6da83f519da184c306877f1ee201447ae8f99009e03d47c384af14721fec02a807480972d246ae80470a123e6402540558a1608d2028cb5301f22d3201acb53162a2d344c38035140e0f745a884651dc23b3401085251d1e37b473d8cd7087236ac0788a0f0c86100c32380d1006a11ec6768f0b169a2d2c6b980b902a236d45ab82a301fa25ac18f8f9900a23e645a880211d9a37b466b84391b5603445a58d73017205445ab82a301fa36d42328ee10a4a3a3c73d80f1141e190c201864716a600d423d8ced1e162d343bf8f7101b228e403a82350a16340c680819901f21dac7ae811c80a32d246ae8509008e) (ReplayFast.packedGroup 6 0x190c07c8f5d162a14dc6e084651dc236ac3758a430012002c4c38ecc8017193c7478af1001a04c459780fd0be625ac59a8197001d000e002852500762c547478d730a6e370400584651dc22d540158ded1cf6283c32180030efe18147858097130e12c4766862d015a21c45ab8a511ee200343c28a431b561baa001c0050a4a3a3c6b985371b82002c0158ded1cf6283c321803b01f23d7458a84651dc22d545a48d5d1092000c30d8f0b013e033c4c3862d015a3b345ab82a310e2294407e864f12d63dc4006800f0f0a3e1c7c48a43153e153c1a88b2880073574424803b000a14947478d730a6e3704005802b1bda39ec507864301f23d745aa806d08ca3b8406682bb11b614f414a8dab05a6055c5ab8a5100a23dc400f8ecd0546000c07e845f09160ea418387df0f02008400c801d167e12c400786eb03560232010c0210b32162c0948821023100865aa834f069a122c22f80cd0576008403b81cf012202ac0428830804300b44e88118803f00ec58a8986800b2d4c0158b550576033439685d9003e166c4c580b7162a00145aa859b007600c423783390c060c8c17d8575097a154c4c3804315520102002ce7b1ae614dc6e0800b005637b45078d5d10922d2401d80f91eba2c545aa872d0496036c785859b0926033415d80b700c61194770809f019e18b40568b570fb6261c76688710c9e001478580f91eba3b842328d730a6e37040058a0f0fb62c544c38ecd10e2193c5aa872d04961fa44e681271652290c09a80fd12d6003c7b8400583a60ab43cd8b3f0162001440d86ed13b62ca4521813501fa25ac0078f70803f124c05b8805038a19943308077060a0c2c03e821680372c5459f89cd0fd2074a00acf5d001d004e30d8476802304c4011400788de0254212849515262b92001cf0b1d1e39ec29280cf14a21bac5a0800c80032d4c5aa80010c2e000c5a6861b146204cc4c480290abe26e4051400180022d340018b531232262440383f080032d540038001028a2d2a000cb55096e000c0038575169a2464128800316aa2d4c000880707020082007ca7b022a0042006c4651dc206e407e896b063e2cb400940099d1e2bc40444003800e2d54001833916a60024006849316961cb42cd80e100c6092c4c58b15116a154c25e80530942153c121400d9696000c4d0847a801300345a48b51140620ea001c003169a2d4c0038b55001e007c07b8f711e1603e47ae801b1d9a3b842328cd7087236ac068800d1aba0bfc0a88b4b001237b402688710c9e2d5c67685371d1e2d246b985090126290c57880250029007e00f847a804b000c5a98007002e00743c189db073613745c980238caa03f402a896b00d2030200fc00f000e03dc5aa401b80062d345a9800d16922bd402f802480273ba44a8803e802301940338080801f00345a88b49140620ea006c00716aa003419c8003169a2d4c58a806116a215f407c82fb169626ec2cd89b715be26f42e8872d092603dc0318be31316092c1b8811f09420fb40078a0900d6023c1ea8a0a801f0bec5918243176e13d2006cf7116aa003c3068613000e00cc0308b5101ee281c0018b53002604cc5a688e3033a0cc433c873d13f212f407c8f5d1e163b34770846519ae10e46d580d11ae601e40a88b4b001237b402688710c9e2d5c3bf82fb19da14dc2be80151abe21e411e801b1362195412a8055018204040328a7b12d61c040988a430dd6008c6e08d01015e00340b6816f00e623b401780110acd003e0018b53000e00cc5aa806116a203dc0098133169a03e47ae8f0b1d9a3b842328cd7087236ac0688d7300f205445a580091bda0134438864f16ae33b4292853700e23dc46e0800f0dd621e411e8a43003604c402e4013969a2d4c001800700662d540308b5101ee03e47ae8f0b1d9a3b842328cd7087236ac0688d7300f205445a580091bda0134438864f16ae1dfc6768537162a26dc7b880130c26183401a8cd7000636ac0308033000e2d545a880f71e162d345a980f91eba35cc5a5877f001237b458a89bd136e3dc400a8d5f1d9a14dc67680130c1a184c56f82bb003e0bec2be803d0ab212ec25c855317c615c43988965001a023c023839103b2078c05284f4807b2d3466b80031b560184019800716aa2d4407b8f0b16a603e47ae8d7316961dfc0048ded162a26dc7b880151abe21e4766853719da004c306861315ce2bbc77084650872034403c8151009a21c43278b5705760bec2be85150a3e020c0ea81e30a2214ac285809d026203f44b58a7b0cb20154060810100ca006c07480cb0722090416e8161025900d66e086eb148604c407e896b14f600fc32c895100aa3ba40608087020217cc0328b351f0e3e24257850b0a9a2dda00dcb5310a6029c46840159d9a3b845a884650872034403c8151009a21c43278b5719da142404e813101fa25ac53d803f0cb2254402a8ee90182021c08080f308f20f1403240139ee23d740038b5501ee3c2c770846519ae10e4068807902a237b402688710c9e2d5c3bf82fb16a6000c58a80131b821bac521813101fa25ac53d803f0cb2254402a8ee905ee021c08085f300ca2cd47c38f890a1614442a8852a80272d54003801f0afa004a007cb511d9a2d345a580091bda335c21c8dab01a235cc03c815116ae1dfc6af8509013a04c407e896b14f6))) (q (ReplayFast.packedGroup 4 0x2c5412482411eba261c01b80c70c9e3b3459f8008801725f456b4009801e0a8c03d4007805600ec5aa80cd00060024305846f01163dc45a982fb00da35745a480051ae636ac009806f057637b407c8b151eba001c4c38ecd00163c2c770846501420b4c42484b102a22d5c02788710c9e027c00680cd05762cfc0e9847a801b0274008400b8aa615d417d8127043e00e4005887f051e08bc398832900fa0ba2005c827001622945be8538801712541eb8514801335745a48b55000635cc009809f019e00ac5aa8003000a004c785803b00123b3400f8b52801314947478d731b5602846f68e7b141e190c770846505a605445ab8a5100a20a8c07e896b063e14947478d731b5602846f68a0f0c863b8423282d302a22d5c52880511ee200343c2809d002e276c5a980f909ba0052002c0af0116033415d859b00c602dc249898b15fa1cb402c81d902aa15ec1828261082a235412381090721000e5a9803b01f23d7458a80051d1e14dc6e084651dc235cc06682bb16aa00ac6f685250006009c23780f70c863c2c04b8009052e1dfc02484b1025618b4056898716ae3b344388dab0c9e1bac521813101fa25ac7b8800f167e012c00d40099aba3dc40158ded007600145aa800301ee025c067862d015a2d5c6b9809f16923c2c2928e8f004e) (q (ReplayFast.packedGroup 2 0x1c14b802b00060aec402822f000a02bc0458577001211bc305804913320ca402b87310aa604ac177856711c60ba4333895b0a421a7c0ec40099ae62d5401580031b5602846f68e7b141e001474785250c863b8423282d3000e1dfc01d8013012e12c40a88b5714a2014415d80cd100a3dc45a98f0b01f2) (ReplayFast.packedGroup 1 0x5a68001169600ec0018b5100162d4a001cb53000600ec4c48807094e2462001cb55019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40804000800a000008440002000000000000060008000000810040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40804000800a000008440002000000000000060008000000810040080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40804000800a000008440002000000000000060008000000810040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 59, 87, 101, 102, 157, 174, 178, 183, 205, 207, 219, 234, 243, 250] 0x40804000800a000008440002000000000000060008000000810040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
