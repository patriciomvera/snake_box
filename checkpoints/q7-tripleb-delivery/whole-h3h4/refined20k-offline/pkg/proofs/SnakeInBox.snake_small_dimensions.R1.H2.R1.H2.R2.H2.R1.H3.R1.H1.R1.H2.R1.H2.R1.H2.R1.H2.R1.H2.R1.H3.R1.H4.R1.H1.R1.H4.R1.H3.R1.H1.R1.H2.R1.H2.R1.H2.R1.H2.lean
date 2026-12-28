import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1822f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x114195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21d439835) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19626c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e434859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a895) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023c470881)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc558a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xda19426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1161bd)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de344678c7)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x20220438841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x11318d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1101e9)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x112a23)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0x10d19b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238460881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x105145) (leaf 0x1e634c59873)) (.fork (leaf 0x1111a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a472869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0x131832))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1181c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1171b9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x117197) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1181d9)) (.fork (leaf 0x1a625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be3646b857)) (.fork (leaf 0x11218d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x115195) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da374668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39462865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x10f1a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1da1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1171bd)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e635c69853)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x10616d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1141d9)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc59837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xda19422825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1422644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x11518d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc32835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xee1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1131e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1181f7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2444680d) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11219b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x2022043c841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239464869)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e635469853)) (.fork (leaf 0x19226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac2582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c69893)) (.fork (leaf 0x15626c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2cc4a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d89b)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x5602c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14545c544039202234449643ff970a09fc1d988e512a10ff630c8b8686470ca419143db89ce13a43c243c997062cbc40443c7918620cc41883b392b6255413f43ad8b6a256c498439b881a14721ccc5450a210e264ef838886f3286c50a8b9686ef0ddc1bc8260871b07ac4db838993c609fa1c3cb810f12107c27484ba86470c8c13043858c32185c06a838181fa03fc13743678a9214421b2c37506e60982022c3df00890d6e4a78b8483d72e1c4d981eb136d0d661ac835b04dd0d8e808902085af0b5c734435385ae399a1a8c2d71cc90d3e16b8e62869b0b5c73042cb859635fa1a3c2cb1af90d0e1658d7a86830b2c6bc433f859635da0aac1551ae10cee0aa8d6e866305546b6432782aa35aa190c1551ad10b4e1698d52863f0b4c6a8431b85a6353a18cc2d31a990c5e1698d4a862b002c6a142e385c633da189c2e319e90c461718cf2861f0b8c678415982b2335a16dc2db198d0c3616d8cc485bb0b7465c42d185ba32da166cca9059a0b4464d430b859a325a17dcb7d11d50bde5bc861a85eb2de42df40458c32185c02242f3962a185c3f642f1863e12ea177c985131e0fcc1e742ed97021e3c60d878c808b011406642e986de098216fcb8509ca0c1c1a542d98d861b145cb409d813a098216bce5d0002397a016c0ef005a03d2169cd47051235220aacd651ace054e0a9870302aa2e0a0a9c15317010b3e6aa8bc71aad0b2e6b982a71ae90b2669a8d33177e3432005ccfb00160b541718d2f0592339c67b8d0700160b8c0ac8d2f059234c468c8d1b1a1a340c67a82e919c90b266908cdd1776337a005c2ed05de0b8c67c82d519d60b7c66d82db199a0b6416582cf05a60b5c164800b203e407462e400b801631aa164c2c918f10b5e16b8c8285a70b4c64842cf859e3282165c2cb19610b6616c8cbe85df33ec68542ed85c60b540ac8d1d1a3e343467d8d0719ee33a4174ccd7199e2ed466842cd859a32141408c86859b0b3464442e399da0a5467742d582b20b7c66c415985c60ba416a82d1059a32ac6568ca51932326c64a8c8902b2321a174c2dd19750b8e16d8cc885bf0b7c16e82d919790b7e16d8cca85bb32cc0018cb485b733041438cc285b30b2c16a8cae85970b3c1658c9e859f0b4c1678c8e85a70b5c1698c8085af0b5c16c901d2036316a16cc00b18d10b5e1648c7685ab0b2c1688c9c85970b3c1658c8c859f0b4c1678c7e85a70b4c16a901b2032316216ac00b18cd0b4e1648c7485a30b2c1668c8a85970b3c1658c7c859f0b3c1689019202e315a168c00b18c90b3e1648c72859b0b2c63d82cd059e40548098c52859f002c63042cd859231ba165c2cb059a405c80a8c54859b002c63142cb98e20b265bd8c6c80172ddc62f40098012304400542c78012303c00542bf8012303400542b58012302c00542af80122ffc005400780122f9c0054005800a2e9c00342a7800a2e940034295800a2e8c0034003800a2e84003400180022e7c001428980022e74001428780022e6c001428180022e64001427f96fa2de45c9426f96f62ddc5c8426d96f22df45c7426196ee2dec5c6425f80162dd4004425380162dcc004423780162dbc004423580162d9c004422f96ae002a115cb3d001508a659d800a844f2afc005422594a2002a0f7ca4f001507b647c800683d723d400341e991e6001a0f3c8f1000d078e477800683bf232400141db918e000a0ecc8c50005075e45f800a83ab22f400541d39176002a0e8c8b90015073e38b800683971c3c00341c78e1a001a0e2c70b000d070e36c800283831b5c00141bf8da2000a0dec6cd000506ee32880068373193c00341b78c96001a0dac649000d068e32280068343190c003419f8c7e001a0cec6010005066e2fe8002833317ec00141978bf2000a0c6c5f7000505ce2f9800682db17c400341678bde001a0b2c5ed000d058e2f5800682c317a4003415f8bc6001a0aec5a10005056e2ca800282b3164c0014157800e1644002414b800e163c0024145800e162c0024141800e1624002413f800e161c002413b80061614000412b8006160c0004123800616040004121800615fc000411f800615f4000411d800615ec000411b801215e40054115801215dc00541138ade0022088c56d0011043e2b58008821b158c00441098aba0022078c55b001103b627c800881d70c6c00240e786320012072c3170009038e18a800481c30c4c00240df861e001206dc30b0009036616e8000818b0b6400040bf85ae000205cc2d5000102d61688008815b0b3400440ab82ce0012054c1650009029e0b08004814b057c00240a382ba0012050c1590009027e0ab8004813b048c000409b823e0002043c11d0001021608d8000810302b4002407581560012038c0a9000901be053800480db0294002406b81460012034c0a10009019e04f800480cb0274002406381360012030c0750001017e038800480af01bc002404b80da0012024c069000900fe0338004806f0194002402f80c60012016c061000900ae0178000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e12057c295015d1b463c48b808d9f1e3c5c046cd8a322e2a288c5111715146e28d8b8a8d9720445c146c9901a2e0a363c80f17051b1600388c28d871e2c5c046bb8f1a2e0235cc00111951ac615a8ac28d5f001447f456992922e12163c2c70ad11aae4dc8b868d5326d45c342e180020b8231bc09916fa18da31cc09916fa18e2351c9b7170d17d600185f48d3b254c5c2469b92a22e1234cc94d17091a36144812488130abc2044689854e1c72343c28700ed00c6140803082d30a9c0b44073800601ca342c2890db5096612c8b8284b7096c5c1425784ae2e0a12ec25d17051a0e1638b5886ab0d545c2434b86962e1232fcafb1715195657f8b8a8ca700245b0465195ee2e2a327cb011715193657e8b8a8ae32be45c545138a262e2a246c2870c05121e00485708637121c2468b9486232e0c40c843e85bb0c6c16e8d3d1a6a041469942dd8c9a0c4467d82dd1a2633f418785a30b6e0c3416885d90616324c5d68c948c9b0c446868d1119f60b72325c2010c930acc141464790e230d443a4645865a0cd413041598aa205440ac464387c628641e9464196a20f3a31fcdb70f3636e2312c41704c1186e00485708b4b0a0448285d50b4918664f489f1172d17662ec8ca68a5314a47f246138a523f8a188c3111a5516de2db8cd28b47168c670461183ca1eac5c0460f82ee05f41744601970e237451589b28bff1e1c5c045fd84822f2412245fb970e0f8c2fcc8dd13750d76767835d1da117de703881f1c1117ce26484e9081612e22f8cf1f13ca3c822f7ce07104a38222f6c9330085172e5c088ad0b961e3a2f5c7a903fa09fc002826e8bd3390c1108e408bcf385470b8e071c1237ec5f18df28bcb3b3c4ae8ed08bc727ac5cb45e1813202542efc80917051776456886e8bb719b4437459b860e11e22c2c615145613ce1d9859b04fd129e0a7814d1706229c5c0439987aa2fbc1e7436993c227745cb431587322e2a16ac2eb09021152169c0d517560342167cafd12fa2e1a162cb830c6a0f22110c2c511622e0210fc221043e0982165c4a717150566279858481f30a042d240f381e62ee407c41559d9e0da4768400b859e176c165815505b6358c169800b19f60564681831505923452005c31505920b5468c8d2d001635122edc17f1b190b3e6d08d9f0bb60b3c6c845db85b6357c19d8347063f05fc6c542db863e176c1888d2d05b60b5468d45db9a820c446948d211a7e34d45e08d3286230b6c68b8cfb05bb0b3467f42db859a056468242cd8622176c2ee82db05ba176416645dd8b6e33522edc5a319c51766651805b1949171e72780071ca1170e74480051d1516fe74b85bf1d2e0ccc74c45bf970a241c74c45bd9eaa10047a945479f6a132c7db45298a8e3f842948fde8a8f151c5c54313a0020b1c80142e3a012002480542d582b2342417185a305aa339a0acc3130b7a16dc0ac45bd8b4633922dbcccf010633420bfcd8102fe360a2d8ce7d061239ea12ac255170516be703827b1c11168e66e809919bd16867648edd1dbe3b3c7688ec317ee3ae22cfc301065a0b822cec8db1375166e46b89348b33289c5128b968b2f206c40c83b28b2b184c143898d0c4a12820b9cb810f1207140b9827e8b272e1c2c88c4d137116464d88b868b1f07fc5ca41c5970215940e287888b1b2e0445987010ac9162e78f8f2113e62e1a2c4c1fd0349161e5c58af7189a2bfa174c36b05d10bc627282f081bf0e7c06f83a48b0b0c1c2374583970a0fec2c0c055069515fe1fa83d28afb080c1028260807b0e0401e80ce8af72e54156826304b515e60a7825480bb081403b405b80ba016c5c044cf8902120c13744c38986133c5ca457792da25dc13f4575970e237450c8985161e15ce4d98b868adf099c137456d87120e842b5c9ef13ea09fa2b3c23f1766090a2b2c7851701158e241813508a9158625c8bf50965157e241813508ad157617f848108f22f34239455b854e120c09a81f502d115665178a3b172d017602e85d91709155e17f83b50741123e2a4848e8aab02841374419933e10622a7c90904d914fe445853e8a8f3f7c7f08b17170d150645487d310e914fe3908659115a11ea29ec82b172d14ce6de8dd28a57381c1358e088a2f28f450945158c52203a285c8d704fd14263908878837b06f45c14507883e1394258450193762e1a27fc41f09fb139c25844fb8e02202222ecb2708b913e637186da89e312c460184b48947139425144ed9f920ad47e544eb84fe138646b89ba89bf2c9c596843a89b72edc07944d995f630f458044cd9de63c1a0ecc1d904d913067af82af1ec112a67f584a8896f0db41e744ad90262e0a255c3b312650afe15f8ff489530afc7f944a78a362f7428844a3881612c2250c6550c05127e3ca8799172d124e15a849289333e642428f9a892712fc23e84dd0a0112464a98c1b12a1123e103851c891724b4623892a857f3fbc15f8ff089131f743ed826c88f721cc61e887888bf256454e892e88bb2cb45cb4447905610ea221c7d90fae09b20dfcbf907a106f60df81bd102506760ce826c887f2e0c4098c3b101510f63c28c310f0d10ee4ab8959172d10e64738948886f2e144a58c47129110d60e783b2886728a45c3438d871a2e1a218c47517da11da215c7370e8a0bb220cc99d04d9101e3e98b8a880b) (ReplayFast.packedGroup 6 0x16b41364843800209b2420c5a701f113ae5c186ff10321b2a0b3c92d02ce24d21c6cb87071a0e2430a84ea907f0e2413f88d70d5515862648560907b2e1c46e8b230ae520ee318848c907306142584837830a13bc25848159116205241acb870c2a1eea419cb8716461802418c8830a11209e136880501f1209610e821b0f0520865c186cb0d8e1bfc31483b2903f0c244eb839e902b1c8443d481383522f140d744fd82e213f2408c42510051df65c58549059504661d988270ef9045e08c81171729203e397817b10dd20364378c3310e9202e10982110f051ad631486b50d650b9e268813905ce05f40d342e789a204e417387ff034d20262d580f8853b0a741458874900b1cb4395826c90071ed45c088018e5e12ca3ffc17704c11ff646788e10d711fee1f983d88fef2e0455787990da10ac615882828fe715a434c81e702e51fc627f8b808fdf1c9c392826c837306e40dd86c48f9b16b407c440f8822103c13047cb825a0534346405d86de01723dfcb870c1a2c8c3ddcb8711ba1dca3dcc8d30d711ede106820b0f051ed62598bd50975189620a86248f670c1417047b1826a06b23d7c21d043609823d6c29900fa0332152c28f054a21d2213c429084e09823cdc1a517a2069a3c7c1dd03c209ba3c6c3f307b1017604a807d00b91e2e14c8789825a069a3c3c66709191e165158b868f070cdc19c82608f0328645c3477f94aa295c136477d887620841d9477b94aa239c35c47799e5e3c4c77a8efe8ee72e1c50c85728ee31c8444188768edf1cb4338886e8e771d6439d88768edb09e411d42f1898e102c178471188fe14e423c470d8aa2053c237470b9df63c52384cefb1e1d1c1e76a8eea8e0b3aa475f45c79d523b122dfc5c70b7d1c0e7068e208df3383471346f78b6e37da2f4cde11bed170e6f08dfc867f0cfc6e9417f82fe36ba2d8cd951b5d0d360bf8da8866336546d4430f861e1c34793430f861e1c2c788430f861e1c2477e430f861e1c1c776430f861e17a476b430f861e170c760430f8b620c3c198834d1ce516c62d88eaa861f1bdc18787051c711bde31e87031c4518f62ec86f91c1d17662db86f71bf116de2db85d91bc516de19f85b71ba915ee5ee8525170614842bd433f86420cfc6df432182fe0c846d5417f862e05fc6cb403d803a006c01e45eb8f4207d42f546098e5a22b4335886e8943266430482870f9a18c4250463b916e18f2311ca4b0c45171655b85c48c3b2adc5564547966a18ea294cb5513f10d8e5a9861c859b0b34388430b859a349418585471a750c5e166831706c6349a276c4ed0a5116f62de85288ecb3e547d347639f2e3e923b0cf951f491d7e7ba8f868ebb3dd47c2475b9e860d4a3a8cf1d1e651d3e78d8f328e933c74798473f9e363cc239ccef31e111cde7658ee08e6b3b3477047339d9a3b8a398c34f1d690b5e71682d68e3b38bc16b471b9c0a386238cce031c311c5e7028e1a8e2b376c6f6400b8016372a389c00b1b911c466928316859b1c441668d008e2333f468942e39ff20b8a1a3cff705c50cee7fc8ffc863f3fdc7fe42db85b636ca186c2db1b61002e16d800b1b690b761868d9885b71c4418f834706760b7416d8d608e230c346ce470f861a366a171cffb05c50afe7f682be8a533f6c29446139fae184a276cfb309d916f67d884ec8b473eb42d143539ea20d4a1a8cf4f06a113067a684c10b7a3d62260c4c11ec91c36786870b9df21c2677487079da617a675e85c38b623a9a1a7ce79069d0d0e73b8342868339d41a045bf9ce20cc22d8c34d0b7e170c73785b11cfd170e2e18e8c8b7f16fc74d42d79c7e0b5a193ce3d064d0c6671d83188b8f38dc187434d8e0a0d342e38e350bd239122e3c5c71ca51c1670f87039c161be66fa86f79bbe17666e885b79b760cfe6d3832182fe364a18bcd39061505fe2a3817f067e0c846ac8d37062d05fe0bf8d848a8f348c1b1ccfd1a1d0b4664a82d08627324c16842e386c60b8c189900685c70b8c807436386c6151c18990048a8f0b8c80644ed89da3f1c2a38fbc89db13b47e845a38b463f142a38fba8b4713b47e7435386a616f47ae435389823da21a8c3510b7a3d6a1a8c4c11ecd0d3e1a783510b623a1a1a8c5c31d290d3e2df8ea286870d0c1a785b11d090d3e2e18e92868716fc750434186820d0c2d88e828687170c74843418b7e3a7a198c331068216c474043418b863a3a198c5bf1d390b5e16b83310bd23932198c5c71cb50c9e1a983270bd2392a193c5c71cb10c661a883190bd2392218cc5c71cad0c3e1a7830f0bd2391a187c5c71ca90c36186834305ba3574198430d82fe3622185c30b06820c9c18c8d5a861705fc6c342d1861e168c2db830d05a20c2c2ec46f59f7e13a47e046f394ae1b943e586848de32e141d9827f1266078c1ad43c7800e21f41e342cf8a4e14c416746ef851604e412145e39e3e3c842c585e28dd72e1c58785fa8c070a1c30386028b3b2e1c4f3859c80ef0a1c03e80768bb722b42ed43f987f227fc1ea459f8002167a092c289082204bc09246e7850e024403b46dd96a2176a27cc28909f10176143805c8db70abc4f48a5283030a240c0814d02491b6614384a08daf2e2c5888a5515f11b561d28bed074d1b4e1d48bb90745039e07080e708a9146628c8b8a89b7136c07b44918922))) (q (ReplayFast.packedGroup 6 0x20bc5cb4aa996a209b4244866f10dd0c6e080810306360e0248cc4c51231179e70b85e71be237ea391c4210f6516a62ea87230b5203e2552c51511c609fa551c7230b492a5e09681b083f70a3c0d441f783ee07ec5ca4a9581261a1a549c9fb1f0129ce0bb8a72951f221c54f86828187032c061823c951b139c2374a8989ce11da540c6710cde09b253fc0830ee529f63e98b2f160529ee1578b9694f3025c1d24a77809e136a539c4d114e529d600183b504dd29ce02081a694db04c411e4a6b8d1a119422b4a6589de2e1212ccb8304ba2edc12c4a5f853208f24d2c221114e297c5c142bd84420af44d2880c94bf025c12a4a598ede1dfa529c80510dd222644280ff11112946453876e949f229c3b84889911200ec067483b828605dc34641df826a120c22d419d949a00b406f826e82bb05740ef819c83db2e142f28ed882cf24d40b381ed04fd19a6334883a949b03f404680f49497033403580ce949336dc6dc81f503fa09ba523c097073d02960d380a50351291611e80a7048128fe0a98472947704040818b94825304a40a1868c81d703ac1374a2d82f2069a48dc95f062d1f36293891a8e4f19ac39385d30f99286e153827e942b1dfc3dc4977970e2c544a64949970a2abc4ac88ba91632e1c4a486a88ea319945a88646869b196443c433f92ea368c1688d0d069a2e04299896f067d1bd637a88b112ee3b7c7788ed90ea10b764ba8da51702364448982dd1b5a370242bc6f510ad1d6e458875a898322c4260470f92ea1c3a2dfc8ab0b7d0d0645583408c7b25d4168863d1c4d0d0e45583428e6322ac398430d92ea0c32508c97505b905fe168897502fd0b6e4ba82da8def25d416886f68bb325d416885d894130b444ba834c940b0b444ba863d1c4127fe4ba82d1067d0c864ba82d106410c5e4ba82d1062d0b264ba82d1059116de4ba82d10b6e37f238ac00b0e2916f637a85bc89db1bd427645a38dea168a3afc9770ebd1d764bb875c86a322c41a8435391623d141a949fd92ee3dc24fdc9771ee527e632e866104d927ce516868291bf0f74068454d91be2e1a1fbc54d09c60fdc160848693bf03fc01d80d4939f053c34649cd84c20ba44e2c305073d26fe0d38049035926ee5c3826d136223442b949b98a5638524dbc3ef079d26d6147817b034d034e0698ba901a126ce3548c3f0d4526c64c5898d04d926be1d780e304dd26b627781870961252e50e894a876f381c13c8e08875f0ebc1db8b9493532e2c3e98b2f0ca126963e98b828d7b34d435e8d328a831f4c2a088a9186621ba4d0cb81115a1b3a4cfc4d102f6266e2598c070969266651a8a12931f020c2b94987819e2ecc069426780fe099c122498386ba26067618ea51d590b3645487d1059925ee480890504d91c4e19283df037f06fc1e9400b92ea1c4c0058da31225002e186800a92ef3dac2128f6c92eb355409e8d56915722ac5c3483f907e2e1a4b9c06500c603424b8c17b09ca12f24b7c63f1b2125b6183896989ca11ba4b3c0350992259609c81a68f632e0437f87a10d7507760ee87b092c72e141ad8961838a0eca4afcd35020a34ca4a9c19702b609b210bca19042d015602a8951806a00c24a7cb2f0aa60ea2424cb830c5221224a6cb8711be252e30b857292933074280494789ce12f24a1c933126a16ec26581a68db318bc36c430386060b8201cc039006110f621e8b80838f071c2ff4893899e10c2360c08911251afe36086bf172d25060bd893f899212ca49ec32f12770fbc1e748618766218413f492988de11dc17f8927815609ba492cb810f261bfc17648a5876622923a8ceef1e0a3c5c3a84923876609fc46c8934923f054c17648a3914624d21b0c36104dd246e2a2851c923312fc5ca48cd8f2609fa35cc8cd0d71245e0a38483086120ae41586c68a2b381c4148e0886172e0c1d985970a290b3631785de85930b34164830a8627173434d42d18626010c16849159d5a3b0a01fc0d1007e0332489cdb703ca36e247fcf1f07763c82409c03b102523f6416827e91f701fc26748f99b6e1ea46dc48f79bf623d66ee8de491e72e045c186ff0d76073c256431186222e0a478cb8117061bfc36581cf0d7523be09c823c91d7149c28e48e987e603dc06f838091c7381c4168e08917f054c18488be919f3c7c2b58f209197068c0cf86a2837706ec0da86a2919304e422b48c78d8e071c2ef48c58a0206dc2b948c3860a11ba188c6ff0621230646886b889ef13dc5c048bf8a7211fc239421791be059a10ac215042e098245ec20b041a098245dcb850d3231141ad48b98b9a1a6245bcdb70f4236e242bcf8909321d847c88fa110ad22c67a387851e9122ae73588df1cd9216e0dd86c688fb11fc23e47518ea21de43ad8f3f0eba0d4442d481d902e2072452c27f09e6235c451cc17126513864f784e087fb0ff430b80cc91431a14136489b84fe0e2447289da903b20745cb48959e2e3cb2449c0790d0d223e7968f3e906f0cbc41b487189ca12ea076c0ed1729218e5c283b304fe239434e486191b224c242ecaa10759216e3b08f7310ae3e047c88fa090b30fd41e748578b7a168c15f8613063e12a41a3447d88fa2e5242ac81b04fd214e1ea8bf307a121466f28dfa909f24bc61f8930909b1834246483989ce20e2424c81b0d8d211e30a89bc908b) (q (ReplayFast.packedGroup 6 0x4bc3464bed8272149c2284107855a041c0454beb87e612da076c45501da03c622880f108a92fa62958df097cf2e2c165821106c92f967098ddd0bd107460e8845c97c71a5449641518aa205425f0c27117292f7637c831889af135c0d34bd9825e069a5eac8dd166d2c6e5c5898516352f3675c8ac31d752f2e7f385531fd1179e70085e68aef0ecc2bb8b8509ca0cbc18383ef06a921ee40288ad10f509d613c827504dd26e66e682091b9d1f565c18df31bfe26e2104c7d504122e0a5e4c459179211525e3c56f0bf92f062a486bc977f2a4c7c8490f86f214023ffc17d0ffd198e38185be8b53198c48785a8977b0e9c5de83a88487149c1214bb982722ee25ddc4130a4e23225dcc29904cd2ede1fa83d2976b0fd41eb432199f634844af832096671994599431799f60c5c48d4bb39bce37ec5b94bb18f463b1a5d7cb871452185c2c848c98992232204ac261012a0e7a35ec41306da23aa18bc31705921af46904b37970e28642804b33911621ca158c18505611fe61ee83d28c6f05f40bb8376845306843fc82290c6e2ccc31d8b3693f702344fd4a2d806a28b250dc3b513de286a5d6c03b005e06925d5c043008224ca5d3c5d5174d291e2a88a46974f198c4044ba5910a191a5d1c3191c2238924fdc3bb0da925d62fa827e9297261c06a8a23131d22ae4a58b8689832e1c30b8ba0861f053c09242d193f613044ba88ab05a20c3c79e431993f60c622dfc9fb0b7d0c9e4fd83268e3b27ec38e42d793f60b5a5d0cb87162a15ca32dc65b1442284a50dca1b04dd027e050809f035907f65c28a3d0fe507ee01d81fd03f51bce38086f280d30ea4034839e973f2e2c58a897d0cbd2e7619784ef09e12e6e5c58b51132619425ccc21306ea2e4e0498076972304dc2418456971f17c478548f59c2a179c2fb88f4971b01640794b8991fe233c00184ce96ff2e2c3e98b4d165a1932279c3b309e616d442749a7836e26ac4d3816696fb149c2a1836d041e14725bdc5d116b91b0e5c085cf0d8523ce268817b096523c65c188f3184223c25bccb83114e1f3c136870109592dde6f28de71bba185c19f4b759702175c45681c496e714ac7084b7189a2200a438c525058d0d863de88a7149e309c41841559d9e3b440aa83608a0f21c45e9850696df1b3c35d805b09d20d2a5b6c145029620fa5b5c87f111a2e5a5b4c5cf0f2e1b42546c00504fd25a64b484e50147028c23c471f8fa62d4a371c11f02461c7c371870116b505460a88a8c84c709a41318b9484b32e0c132814904b12d9e76785771da12b4e07e8ad296cb025c1f9839e93f738cc1508e3085b727ec16d8b631b590b6e16d8dc496c736dc6dc8da517b2368a5b0cee706e23b925afcf99090a3e6a5aec66110112d6e3bf88a08197032c06481a496b30a2c0bd864a96af080c21189ce8f031e0449a4b5587b20f841ee8b9496a7229c397886e9687242c4204871883e21c202ac17d00a92d06333866b04d92836305848c80e3283419983d080d7053c239406380d601c403180ae967f06141414b3d87e600b259dcf2d15fa2a4a0fac13303ea06b2158c20105612ce65668b359e523cac2f88f0b0e112c764c28b1c9643381c13a8e08963b2c3c327471b915221ba38bc71b0e2e381c7048dff1be62f8c6f84ab394322614509475f8a622c3c28c464f971615c461d864e830304c40c0475d86d626da024c455035a069c02484ce8eb71d6c3af435386a61d7a1a0c3530eb90c6618c8340861b0c346e249fb85b6371a3afc9fb0ebd28564fd8f82869f13047928f3c86870d0c455834f1d6d27f61a18eb28f470d0c75844c1898227f21a8cf4106a113de5c388cf0f4e1e8c2f144f589ea2e1455984f68f6f0a343db823c932f04ac50a4995851a061415842bd856e0af241dcb8b0f921b5a093c12710750d36456834c903f2acc20584ba863b0fbc18e83d68fe3154c40f47cb8e421ca43f8477b932e1dea3e3c7c70c1a1e1a0b5c16b0f950c0e27484ba82df0cb4181405380a605ba334c9950cd12a8e2d68aa2936726cc5c346058f821814313848c859b0b345c142f781060bda2d8c70f0b61022e04580f496372c543264b17965e1932589c42108460982586c5b312652c1e5878b8a9603237459189bc95ff1dfc32f430388420c0a57ecf3f06a12bee2eb856495f32e0445387f28dcb1c043724af792fa2e2a372c6e50d091b0e3cb86c2883b2c84341441b883610741304af387ea0f62578c0f5175e03da575c75b0eb905be0b7895095d300d406a4ae1864227fc29989131b452b561c080d080c7018c033824095a701fc1694ad19e522b364fe8f3b09812b263e7886e872f0e5c785407180de0204120406b80d601c412048cd8f2e23323e7c7d10f9e09b2085cd35021634ca447cf17111e0d42563c5e517092b0e7678bf71da12b061fd805901ed2afe39088a710ed26264c48b868a9f242c2a74abd9716144c5fd86cc9577175c34c4ab9913a220443a4ab790de308c43b46c98d8e30bc3644907856603d20bcc17502f20982199c333120e2e12036c23d00da090a55acb831be217dc6fd8e10955b139c23a8bed1511246e686891a83c300ec0f081b092972c544a5456f84ca15ba4c8cb810f261bfc35d451997161514103851887932e0c31987d9079120be4c8899504d917be7038e090bde) (ReplayFast.packedGroup 6 0x1c1228cc40d0a4e14625f0c66f19a128166ee85d90cc62fa45024a0d820e11f24baca19166e307c35547398cba28322d7ce071c1216bc5f0471d9b22198c50288e30caf320c6db44b79b6e305c6dc444387de12da112c12b023a110a0f7c9e703de27a411289748c27241432b86128dc704ec3eb86e283031044105818086871c741a142d785ae0d0a398c71d0e610cee16b8730857f0afc19d431f857e0c7a044c0890e71314e0448f0498070224781430d861a300a16dc2db18050c9e715832697ff370c5ff438789960e1a5b7c2ed16dd306650c840114560f52291c523170d116622c8b8697e730645c34be598b22e1a5d3c90b174d2f061038bc096fb10345be4b7b8e5a2dea58ecb1d1715265e0908996928f102c0b884c9128d26561008994912f0a8444b4bb397e62e1a393c9050e4d049e21181268c7b18f45f2470398a62e1a2dfcbb317c9127638185be8937126c24e838099a328644cc4ccf947603d253bc0ff14ed333603e86e684e309ec13888df9476237a289c5270a252136319884c940b28142df4ccb86da2b0a664c8a70f7a21ba65ace1117b918f665a8bb2863318f418c421984320acc14144538a62114a621c1b513652db66218b6c91df149c4774cc78a66170a662c5e918d214ca381c6f70a561c0a661c5cf0f521b4213ec04908aa2934232827d02492ea60a1847284830c6419f8240835706b45d481aa85bb0b745ff4c059db63012660c7bb10662b0a65ec381197932fe4538ab6997b020c069451f88fa147a65accb51c21321e04c86d485f70c2417d4bc588c6321228fc51f08a527d61fd8c8688b3235c4f78b3688a711645e2845289ab025c5a1805b09a9148e30a89f5136513565c2839f033a0c2415383b306b50a8e26a852307c20a8c163471b96821c6a3e3c62f0f8d32ee2e785f49973235c4aa8932996f2c545c54cb58bee37ca1ebc3f307ad32ce1f98a7896e72dcc5c14ac387e60f5250aca151f2107b66028ac303d932c67618626995f0aac656c8bd0505237e46f8b94995704e426a852f08a132a6296847f08a5329e5f2852b1c2132962968a3a99470e0447d46f987e61be2650cf1f1e42327e1d883b91729135e02084d6981f2e2c2a18c0e8637120c18d88fa993b118c230848301d5326e7968eff15fa3c4c1a98ad110ad32667148326992f2c8428a8a74992b0a1c2e94a1b8776286a649c7b304c1090e09c8242938b150c1308365138932466e08bfe991f23e4552409585d20252646c8bd182111ae23584611791322e290851c991310345f64c8786ea1be2642c08d07760e82641c5eb1b71189e76c8c048c07189c3014c818422084c130491b8592246c60e8d2098ff010c020892c97873c7c7908c2b07720ec40fb46f981260e7a12bcbdb04ad0e661f98398848317a437c423f847e2f0c1204c7d8a66379a63dc12d035d31e629985e898ef2f947088533076e292263acf1f1e4223fc50d4c739d5e3b0a50dc9f5143531c62f4866298df3b646028efe98db0924125839e98332c3c60c4c6b982600145524c699b6e36e45248295182d319e7858dff11ea38a419387a31bf6384439a8ec71c4a3b7418c80891d5a1ce476186f497cb379c6f88ab51bf62f92632cb0f1605318e712831898c314cc6f38dfa81d70ea403480ea90e30c04170429b853621c220dc41b11d5317e04980ee98bb16cc4974c45970a0e24431827f0766311462dc8d70d5d24965c088a7124923ee4c3803b11f6034a62cc8dd161e231262bc221114e26945c18bdb012e095a62ac3730e452da65b48b8098a73c047898ef51669313e0468af08ba72d0413685d301f1167e2cf82609687025c077464b851a192a2e4c5c91685312e298898e8c6318c43e34c4986ba3a92621cc1f071930fe1f082c6987b0f845ca4c398e0a1c1a61ac1e903c614023fcc9e313651b661f487f88887110c36c43af875e02ba619c1310d191ae647086b898630db41ef87fa8d0b1c04342436786da0d9a506c7d11419308e6d18c23170128363198a0c984728246114bf38c2e2fca616ca2911ba24b2615c8ff04de30a678f83b51e4130961088c10984714cc4b78ae08ab315645094a759e3e3c8447f8a75119d307630586d8983323742b94c178f421ea413f4c15825a2d5a46ac8d50ef5304e70382751c113046096868c981f0db416549918f6226440d64c0d829205a2605c13916c1071e0e781c6936f0dc44c289b6837707ac0dd827e8adb15b44584033945226ea018c03300612f2e5c085d70b1920265c2835b18321a72309c5d31011167e1b2859e8953184c254451f8a3e148c5ca4b7791ce12425b0c531161e114248dccfb1235215e5e58a1510ad26e64dc8cfb16ed2b864dc8cfb15c10b465b089b919f60b4237acb6117961bd219fccfb13720cfa604cbcb10ad1c1e5b087068c7b33ec4dc863c8e732d8439c44cd96c213320bfccfb02fd1bde67d89b90ded176667d89b90bb1282667d8a08940b33ec4dc8a0493ff33ec4dc89fe859333ec1644533937214ca2dbc9b919f616da38ac9b90e29002e4dc800b1bb637ba15fcbcb057d12a65e584a8980b2d847774c03937237625ffc9b91bad02265b08ef080f7022403d868697fb054c35d4bf78a62149c2b84bf58b5616925f9ca29107900c6023803097bf2e2c28d8bdf0a25215640c885497df)))) (q (q (ReplayFast.packedGroup 6 0x17946c88a1105b6368c6d68d0d062e0cc45ff8deb1bfe3854005871911fe30a452485330b7e0c9c1a18737099a2c547d48b811c3a318c4fe8ec71dba300c78b874f0d821fb46798d2112be1bdc3318eaf1d86189c77f87791e262bf43ad8857159a2cd438387051d4a010438983df053229fc066422989922e0c2fb8df11b22284416d8da31b5a2ecc686831706622ffc6f58dff1c2a3bd40c6800b0e3213945c285e51f522e0475c84e309ba301c7e98f0b0dae0a3c4a083251d4a1cc439b8229047213945c28b831702229c60384e90bae1b441ed81530a3908e6690895f067e16fc19387a30b3e3ab45ee86f71b7207e409c851d08ca116c11c852d0a5e237a36bc4c9170617dc6f88d9114220b6c6d18dad1766343418b833117fe37ac6ff8e151dea2e2c005871909ca2e142f28fa91d72301c7e98b811c3a32641a18737199213246c88a111b4636b45d98d0d062e0cc45ff8b8b162a2e0c3e98b81114e13945c284e309ba301c2748df10b7e14cc6db8db9116e23e40fc829902721e943d5895f067e34842eb87c714b21da42c683db198230fc5bf8b8b0fa6265c52a86d7117e197c5a38b95164e29ea660c2991682174c43c80430fd2069c3078cc09993318c4fe859f1d5a3a94192871310063322479c32511e51e3619284d107be12cc307878c96e30c945b84cf39702175c5ba84f70da11fb65a3888710ed1b067908f1f09921cbc14c8139035a26fc61581f103be14bc64f451d86720cdc0bd828f099204e445e81ad0d1a1e0c17486c10a3a17aa114cb8b0fa62c545bf886b10d2212c396864f0c9a29a43bf85530c1a1f1c24682290fd933265a8883b199130fe2978c3e8ed32e0c3e988a70ed220144cb88e104fe2154171c62909590afe15f82e296772cec6044ce5811a03da64bcb510a2d06360c6841309922fb2649c2210389321e3d485fe84330ecc10c4c5984360c3a5efc531162a2f7a62ac8bb0b9e311240ccb83114e1ef440c4c43866612ca409cc2b1786204a612c5af0cc530665c2895b1176057e0af89328ff30db43fc418d89ce301c0c64a798baa2d72149c7ff09650636149818d067a01743c18bea8ff30fcc53c4293831a0a4a292ca1b0da91476591861519810f2630a87f8852713a4272836d182a303c587854311ba3094257880b0a3a14941498b830fa62c3c1b68b81114e2e1446e8b2f0792269c6108c1885270a4c3c28cca852714044c78292984b0db41f983ce9833228460c89c30a0130865c1862d13c6310c3634c1586660fcc1e74a599702175c4808a5897eb23140b3850087930a1c1e48ce50f052af60e386ca8f130e241d9878885270db42a1880b094a12bc27184dd07e627ec53e812d184a11b436983b5193e0a4c4df812904dd29f654a878294b325ec402858c934f2e0c5c088a70fa61dec40288f08a2f19b428b418d89ce0632373c9fd1d8d14861b289c5043a1b9a247c2a113bd08662e7835a831b138c26e8c07031a2374103833d157a29fc1b6805d0432123c3c18c5504c205f42908a58929f2e0c4ad85971436321c256481997061bfc40c8bf4908f278c42348a1970a0ecc43187898b9e22ea31bc805114106365c08c0709ca2e1450c89030c6e2e0c45384e309ba0a6446e8a7d161e2d445f987d314fe2f544a7836d0a8606341b687d316a2301c14c86710cde1dfc1f98b9913f61e240be8177095e324a0c6ca13101e10044fd8c9b0f122b8c52a8a590a421474405820f096621bc2658805134e06344634a7d980e303a290c5250a41296606983c5099212ca4a7cb51161e240c46e877b14fa295c62c475f984212b231bc4e5129e2e122bdc6910ea10ec60bb8c10853b325c3314219840e19945c08c0709ca137427185450ebe2e145ea89030762301c10385450ebe1eec305808309ca2e144818bd50cca229c10c89030cca33445a88511079a18dc25984c884330db46078b510fa62acc407829d080208644fd8a590f110ec61d889030cca33445a88511079a18dc25984c887630db4607848f16a22acc200809714f20ec42bd4ba78dfe1b2a4a7cc0712062e045c188a70cca28644a78c07120619946688b51181d253e1b68c0f161e2d443e98bf315662f54407829d0106182c20089fb0f1229543bf8805174d1e266038c0f06da2c0c26484b3066e0ce44058a9504c204b40948c25137e11b413783b5129d0cf60bb8c1486470c8c19e878894f3152453c4abd8a622c3c55e4cf185420a3c67543478f7a21543f6431f863e0d1a677c52913ed33b63e488850ea133265a88cdd199133ae3de88a710f133a65248c9099cf182c2b94bf5895a3084275479f8e7227e45fa826c8f3b1e743cf8b9699cb054c612471d8bd2198c1db871c99c70b2418b8d211a1a3386442834c99bf0b241984ca79d8e323e76e8c0286ef0ddc18a4c77994e31dc7088533000a323a2cfcec71dba022439f859e993701041ef80cc8a43148451d41179a6a045c699459f9d86300c3138f1719350a5e5cc859e83530a5c0528bc3035133763378a81100a1bca4c0c9810c4d336e04980f699b3263c11e4cd79bba37942e18ca699ab0ecc2f64cd392be36446868ae11bba17a45088dad062e0cc45ff8de70b86329c63182991d5a3abc7528ad30e39320e78c8f2c98b32a0466841f99b6e07e46dc4c1f8b8e189c60285e51d76) (q (ReplayFast.packedGroup 6 0x1c12078cf791956132409c8563179203c424084651dea045c0fd823904fa05ec4a08a2d00920cdc45e807f024a08a42fe427d9b22284416d800b1bba37a438b8fa917061f4c5c088a71b4637c470e878d1d4a0cec39b84cd19321e8c7638edd18063c5c3a78f2d068230245498afd06a23cd47948b510dba3c4c55b8d211dfe343419f8cd30e3a307a11ccc2b178600ec0d241fb9c2a23d41db8ce883bf1dfc32741c797161f4c4538b51163a294452b8a55155104be5c08b83114e2e142eb86d117162c3c5bf87d3188606b40d387a50f521eac021812f0c522f945138a250b321174415412f970a2dd45c085d717161f4c57c88611466298c54f845d0cbd037e6c88a1105b6002c0228ddd1bd21c5c6f88dff053213945c285e51f523ae4603818d1fa63c2c5c0872f16e23a940fd818d17062e2c3e98b0f16fe2e046038b710e5a1cbc02284e51d722e1427184dd09d23c2c06f8e1d10d621a4327877f050e180c46e8299099204e44b38a6914ba298c4a08c43136a06b419b8783008631fc45e884f144e04944aa83b30232054c0ef40df9dea2e0c5c587d3161e23745c08b711d4a1cb46c88a1105b6002c6ee8de90e2e37c46ff82990bca3ea47e98da31b5a0cec39b84cd01be3cd450c8b5112061eec58e8a7f0a2e1dfc690891b0c16257c1988d0d067e334c4ef8bff0e3a16fc47a8705183e0c9c38387a30e061c242d08c031e2e1d3c3bc835106a6215c1a78f1f185211646348c1305a1037e2f28d911dea368c11c8b810bae3bd446e8b8116e21cb439782990bca2e0c3e988a71b4636442648139188606b40d380df06620c5c48d8d0d100a1dfc51489430ffa2f9463f83b3182e29bc53881c7025d08e669082c90662037a0fdcf79099204e44b3856310062f2402489bf1dea30ac19b8465076e01fc70a87310e6e133439f81fb1e6a2bac6048a9315fa3cb478b8c031dba3b1c3d18c991c3a22f4092824504531e0c174806700ed07ee1e683cb1939077e60b8688825f1bfc34440df97022dc47528d9114220b6c0058de90e2e0cec39b8df11bfe3ea46d18dad17062ffc6f288f51bf6326463b87a318c63ab4360859e808b08e40228c070992158c0c68b8b162a3ea45c187d31702229c2728b8509d2077c4a0817b11e60ccc0978a1916a22c6c1e683cb0a2e154c114878301261b543f880df0a46258c1c0851c825f3a9419c817b051e3bd460384c90ac63de46f88d9114220b6c0058b830bee1c640c68b8b162a13945c285e51d72138c7e98f0b1b4636b479a827d06720ccc0bd828f09922e0445384e5170a301c27485d70f8e163436881fb05560ba409789b5009206b40218295182e174c47089628557301c56183bd193a2f2213ecd2112be0fcc164822906621e0c1748bff01262b0c6f586d514560f846ff85230982204c70a8ab50e620c9c39b87a3099a3b1c39f8edd15d6300c78b8f2d15fa2a4c60441df847201146f88d9114220b6c0058b830bee1c640c68b8b162a2dfc3e98b81114e13945c28c071fa613a46d18dad1c3a338c3c687ed06623a945ff833b1bd6077c50c8b5112062c6c36e864f14a221dc4378b2710fa281c337843b0d321a742e78c3503b6215417d8b7911da232c31d863883bf3c2c77a84e5170a179475c8737099a2e0c2fb8df11bfe385464c87a31d8e3b746018f170e9e13247bc8fa9180e13a479a8aeb04fa348415581df0c1e0f0425941df855628ac1f9895f1e6a12642648f79170617dc2728b850bca3ae46038df1079e12bc0ef878301261b5429184c11f12319a28ec05b19b513065c08de7137214cc0f584b685570fcc2648c0715860f4c307836f03be1e0a13ecb81114e33cc59d4239808a301c2648fa91006301c26484e5170a2e043978c430e561cb42b1818d17162c545c187d304720a3c435864d0aa609f450c83cd078a0f2c28b82290f060a1c04989bb01be020c30b8ad484fb06345c58b1517061f4c435864d0aa6212c434833917021cbc60384c90ac6138c26e827d170606345c58b150c9e13243e98b81114e13945c28c0709d2175c3e3887b11a2076c2b4880908020aac097845508a21194118812485570ba41ea8a2b118a14041d986ff0bfe07ec4a7427d87e608a43c182e9050e024c1ea88050daa067451583e111a20aac64f850084732e0460384c9031a2e2c2718e1d047233b41e28bc919560c6a11ccb81180e2dc47528df11b22284416d800b170617dc38c833b06721cbc24c84c91ef206345c58b1509ca2e142f28eb91fa6368c6d68f3504722e046038b711d4a37c46c88a1105b6002c5c185f70e320cec26484e5170a12647bc85e5031a2e2c75c84e31fa6368c6d687c71f12201446880f91a1a0c5c1988bff1bd6319c6f38533179204e465581f906360f7407642399a42257c164833117fe37ac0ef878305d20a1c561880514563e2446885731372319a114c28f025e09f20efc12f08aa11442328231024903e651484c0808b23740c68b8b162a2e0c5c088a709ca2e1427481df1e6a28643b98b5112061efc41a8b1d1076298c3bf8cdd100a175407c8cf110820714022892283bf13245c185f71be22ecc77a818d17161f4c46e8b1516fe13945c28b81114e3ae427184dd180e3f4c2748f0b04523c7c7908239051e25040bd8337067204e465789bf193e30ac29781de8473) (ReplayFast.packedGroup 6 0x17540d086390ce6151c33b422387621e0a10fcb83008a2e0406f898517d60cdc19c821f094a13945c28c0704fa322206fc0451716037c4c283710731037e06f84e51709037e2728c0701bd07d65c085d70b1a1c6a06fc2fb1d72037c0228b8b063a0bec70e834f1f520bec70e8eb90bca3a940228b8b131a2e044c5880512fa3c2c4c28f3517061f4c7e98d911422368c6d68df105b6002c0fa85cf0bae175469089b10efe0a7416487010c6e377419886df1bd22ffc11188cf1bfe1c5c63188f506763ab464c87370f463bd42cf41f5970201145c5897d1706229c1b8898507e63ea475c8ea5131a262c4028f0b1e6a3f4c27a8d911422368c6d68df105b6002c1ed81c50da21c044d88b5d1a1a0f3c18b84af094a3bd41988bff1bd637fc38b88f50676326439b87a3053207d453a859f1d5a04e463189bf04463274118845a869f3ea475c85e51d4a2e2c4c68b81131620144be8f0b130a3cd45c187d31fa636445088da31b5a37c416d800b069e173c2eb85d51a4226c43bf829d05921c0431b8ddd06621b7c6f48bff0446233c6ff871718c623d419d8ead19321cdc3d18ef50b3d0d3e5c08b8b1706229c1b8898507e626344c5880507b6054c1e783b1067e1e0a06fc4c909323de42718fa91c3a17947528045171625f478589851e6a2e0c1b88fd3170236445088da31b5a37c416d800b1f12037c2eb8d2105920cc45ff8deb1bfe1c5c47a833b19321cdc3d18ec71dba022437a8ec31d5a318c2df853303f22b0c5e48cab0681037e5c08045171625f45c188a706e226141f984c90ac612647bc8fa9063a1794752898d131620147858f351fa6368c1ed870113622d74686895f079e12bc77a80df1a42174c5a0804308f60a8409c81a686830f7423e433f80fa29f218ec33305dd0bee0228b8b12fa0dc40bd82fb09920a2c2358bc90272118c02483f300d10bee0228b8b17022e0c13e804517160834105878305dd0aae2648139136909f614588dd02f626344c5880512fa26143e98371114e0fcc17783d5094a28ac15585d507b6054c5c9827c855726c43bf82890e021a143c18a7d07b604f404980830b9e26fc36a8a1b0b250a764c689b10efe1b92120ca290b56122a114c3df0639088e6ee8df117062ffc4288c7683af2e1475d835d196101160228b83031a301c15584e5170a17940228b83031a2e2c5978eb91fa6301c1148f3509ea17c46c88a111b4636b45c08df105b6002c0eb8f790992302c45387d304821324603822904460a746214223808a13d42728c0703ae13245c1818d17161f4c09c8455090a08a46058b2f170a2e044538c2105f6132414c8c070ac61154240838108ca11442578339034e012406080c9011a2b0c1c182e9015e088c60842fb900623c41d98c548483343418b833117fe37ac6ff871711ea2f2409c8ef51842120424282411c3a32641a18737099a0bec63185bf0a6622dc47c8c6907660e244728c5a85f73ea44fe8ec71dba300c3a48aeb18122a4c57e8f2d1e323bfc3c6898085570aac26442d187121e9c1b442ab97162cbc3e98c0b0c9909061458240853b183c60a424197022e0c4538b8502f621ac62181ad11e2330c62241d789ca01140c68c07045213d42648b8104822e0c5c58b0f165e1f4c5bf8b470cbe075c621817d02ee0ba460a41d797062e045c287d3114e0a6446e8b0f165e075c31988c7053a28ac15580830c0e326c06683b3008622ec49885cf14b63112155cb8517062e044538633118e26cc6108788853b0a6446e8b0f170a263c64d8c1907121bac4de80cd0c0e335213ec17b09660cdc19c8c8d0f05075e52a8b830fa62e044538b2f170a1dfc40289a70baa22ec36883b30c5a1b1c0eb844684832e0c5c28b8b161e2cbc120873914ae2954402879e84831f4c32f4239946e2cc445a8652845301145c1818d17162d443e98b2f1352193421284c9181507ee4df8c9c838f0a644b2412f87e60f52092c9f91749045e19b8415096503c67618c6e81bf36445088dad062e0cc45ff8b831be20b6c6f58dff11ea002c38b89ff0b7e0c9c1a18737099a3e243d18ec71dba1bd46018ec31e2e3ab43a78aeb18122a4c57e8f2d11fe30a453a8a490a2a1bdc5ee404589ca3ae45c284e309ba301c0c68fd317163c2c6c88a111b4636b46f88b8305b617940228ddd053237a46ff80df01e2063406f80451bba139460384e91e16045c4798ea502f623746c88a1105b6002c6f487171be237fc14c8b850bca3ea45c08b83114e3ae45c58da31b5a132409c894112ce310c09789b5132206b419b88bd1a420b241988bff1bca23d46fd873118ee1cdc19387a3024a28645a88b1d14c631fa092c95f1d4a3bd45c18b8b0bca3f4c6f88f35024a25544ad83b3119e2a945f2859f14520904756412580862e2c58788dd0fa62e044538bab109e28ac5138a2514c62a64561865f05d2117409287a517f9045e0c68b8301be01146ee8fa91702301c7858e1d0f1a071c09c8ef509ca2e142f28eb91b22284416d800b1bd21c5c752833b0e6e13345c18df11bfe0a647e98da31b5a2e0479a81170992139460384e9025e12bc30783f3079d045e69082c906622ffc6f288f51bf6326463b87a318c63b1c7568edd1d86167c601862711fe30a478b8eff14921d3c3bc8f130a662bf42f4835310ae2b3459a8707053a))) (q (q (ReplayFast.packedGroup 6 0x8660a08218926328d44984533846a14ca1afc35f170913c644584f086af0dc41ab44bf92f212fa4d3c72d14f121364bf884c9323199456943c987922e1a07cc0f9170d20b65ea8b868d931b245c144d989b22e2a3afcb830ebe1b2a31ccaa70c7116862d08b8684eb20b413a4205840a333202ac33500a9146628c8b8a8c6325fc31843f987c60fe24c4cabb1709260600e8019149125d6011801f149125c602180cc92cf25d45c3492788ae249c0d64355854e157c13f85311189036650d89f680f303f403c80d2813b0bfc0a4838080570364015809c86970d5401b834a92cb025c59e46fb89622f4c25d44ef89de2e2a36fc6fb0dbe18da23ac479179e11d24a7c95b0be924c620083d4924f26fc4934649865e2e120f3c2150c91078e0f181e712610a5e205832f052d24ee1f1892c87b70a341ed487390e630dc437491b853204e40e38bd10349243e08286b291e72e2c5a889930e3a31444d448ed8efe2e2a470cb110cbd237e58787a685bf2e141f782de9197005c00883650a920e7a051c0a308dd22fe26e84e314750fb608183ed01e905660ac826e916b0c1c4b447718f921dc20cec14903390af615e8c629157100451a83a48daf09bc26786d6887328d421c487b9e562b322aacad70bb5017e02f85548cef191433b41dd82e20772438cb87130a22aa434c0fd19c921660b8880f1701215e40285da908f227c457836890770da4487483992062aca202c985080a2e2a41bc90309e5019603a8065074920ae6f287d51c0223d23c7c4c902721e3c0b881aa83bb13240ee48238aa20eaa31ec4cf04de15bc6064459823e1162210c3ef060e01a2139c52d04e50af618b870f1b5a32446f385b70c7a0af20a8c30508420542409c55100ba0cf44e64803860a291a3fec805197d1efe1b883df06ad1ea629688c88f4f2e2c5a889850ae11e7e02e833d0f051e3602e8b570f051e2602e87828ef3067c0d189b28edb28ac5fa476987e60ba41e7475d87e61e0c0498af08e73256c5864729970205c4264851a8c5703f462740bb948218ac4ed40b7816e02ec0d34711884a104c32f46f580fa060a314cd2112be28222ecc40b099e23220c0c40b03021e0c41c45339046046228dc40b09ce12e2165cea5059509764c489850a86146a0a7cb8304c215f40a7825c89e30a8409c81a689df1f4c32843938532259a1afc959155e0d6a1abc98507e60f5218ccd0d1a42257c50242bd862e1c3c6d68c91066214cc66b8ddd0bb20c645f48bdc852f13244b84051865e01420c3caa106a1056626782fd08f101665c58b0f030d01461c98297171601440ac82bd07ea0a7c5268b8d01fe0164277840b060e133c48b871108f20d5c1c0854b06be28ea25fc90319a10b0e2a7865a80c704dc031415988160564161429f898a0a7c61f42c38816014414b8b8b07262e0c41b854080a3102c02841838272297a028c18300a213bc17d83070e2212ec1fa8059097e13143148c5f0586336a0c1c1831739061e3bf85708307060c0c3866d07de0ba41e7440586f62614202429789de13c42098051030e060c14b468380fe1db217dc36b05f514de14c8c9a84d3133439f425b9706081c29b826904b5181e45486068cef01541304639911a1a0a303c7d1101916fe30a83468b4325e458c89e117a90b0e1618a3a8727102c1c9832f09de26b4258818305d10e4e1c98b8b065e2d443034513962a0e321c9c39316a219da221cc810a250e4e197844284cb132c25d40af84f202ba028c32f08160142031c56f00c609ba028c15909de18e402841df945216e4245408d97162c3c0ef40518e72016427783fb060e09942d08b8b0e52153448b839307f601641c08ac1171a023415e805114061bd21c9c4ef122e016427783fb04ca0e0449d8cdb1582031404683930b7e09bc4b68031029a0ba239cc5a117062e2c3e988a9106e1b7449d875d06de18a2394c5a1171613bc5a889ad0962060c174893a8e3b2e2c3e98b168d07289c5a38b0b0d0509ce139823a8e0f222c32c847a86b325e4423405184de0d6402883568e07132c25d46fd8f7a22a443c45bf830e16fa37ac34b06ae240c4ae88a284e709dc139826e82d708440b546e5913a21da2d1cfa90b451b5e0a38a888d83084c03b469d80fe035234cc32f10b119de20f8c0e80c701fc03146538a8625b2202c2070a92101231dc2a111160332132c0db01c20d5a09bc265026d18e639484b08c5313bc4d685bf0961181e1fa83ce8b7f060c1304137826e159a2d0c413065e13bc25881708b3f104c25d4569930a0dc449d454781fa022a28ac3f3033913d6708832684eb20a45468274898328a45f1445d8f46329a22dc7c71a41116637e86df16b503c67898eaf01e1111e31a86c687d30f741f483d487b722f459f404589ce0112190cd0d06410e6676e80888707281437b85f70cc50d7646e8bec853b1324145829c86a32374496434f91ba24da195c4130ac1086610c8b84863b298c49642fb865621c2165cb851d72179461c429d827206b213ec8e3076e195a10fc8a7054233c4613887681bf0c946184045843e011406f837b0a86301c165422387ba0fac1ea421f808a037c5c08b83114e13d44c2897d15ea26344c58aed15ca20142728c07170a087c55b886f03ea0bbc13e815310162e64111427d89ca2e141ed86cb0bbe) (ReplayFast.packedGroup 6 0x5460a88b3a80af1cbc25c4037806e015c26d467f8c4e30145e68704858b2e0c4598701058919a603e8536846f1f6460e423584be094c11b82350f2a2dac362465b94521ce2329caa110c1190640586bc8c27236435789ef170d17a60b88a04885b10b460845618c4a15822eec1530b27107c329457f8292120c2394215842a0c3c1304579962625b227ecb69185e1b0a278c325133d0f6e1f980f4844b0fcc31541d3905209ac5c1413d9e3e27ac79040e7865e15fa061c4c90bd102465c185450af101565c3861303190026004888b1b2100264dd800906e2024434a867f0d2e0a841f9888b05ba22b40978b8701920f7c4c5898d100a0154004809111160dc409780c90555015602a8b870d2a19fc4c6898b06e21f6c4da85d080ab177434c83cf15b62b9c5c283330bae132465c8acd05122e7402e8b830d0a1c0409e81a1034a1e6c60b86ce8013024450880c311160b741ed8da31b5a324444288911b6e36e43d581d307b61a5433f86970d220fcc5c3805500ba1ffc14f83930c4a15f45dc86570992039c16180090c31039e3ff88851b7236dc0ff86970d220a8409c84f10726189405b80c9018215f45ca82c317e6091407383b50b25015602a84c90bae2e0c112871309fa0ccc4bd881f0a6501565c2832f00aa1a645db860f05d20324264878a888f2cbc22346138a9a15ca2c9c40904c513f65c384c90bae2e0c4568db71b721eac65c84b70d6a290c205861905850f6e0b884c90a350bee21284fc852f0adc1ed40c587e60dac1e740c38186082444582dd012219fc26488ad018a0fd414b42c3970e164c351854d18150a5e19b836b025e1904064880f038d030e44582dd012219fc06180c589922e14456833700020fcc1b5812f0c8203240e3872f101e184c24440c3866e004400a80910c4a132434b8691170e04e406185730a9a0bea061c531162a302c06180c51769024614b8a1316a202445ac8296812328f448586910cb62e141fa80550cd2196c5c2805507ea04ec09588f50586024451c881291eb000419e82608cd323d42448bcf0cd20264409490b92162dea5e7c7dd0f0d28f64c28b869427222c16e4297979e2d4414b86970cfe2d445098985170d284e51e890314250a5e5c2832f170619fc14b871f09452f3e44582dc972b15f45248bb891eb122442b48cb9702368c31f8b928e6b20ac64c47338faa23d46ff86cd8c9637c205dc9e301750d2602d8349086d1ace26e84e31729158e20585628bd3104c1ae45bb8a9a16ea253cc230bd110a60a984a70ac903ae075847885fb0bf4240847482d710a40b5458d8a4e103436642518e661cd45e68ec6849f093c12880ee86030fec04b830111950cc618b83308a7b18d452086b28a671cac2c6411992b2255c299853d02312e961b68b6492470ecc62e892295932b242f641e583ca1e425b9cb7318c52e763c183ce972f036c07183a8972736b464846df823e048c09d87db0dbd22c65c38501145622c25c6c0830ae92dc63e98b5917052d7627484e717021c84368434187c20d025adc903192d2d5e1568cce967f0f541118c3c96632e2c5c38b151662180259dc33d04c12cd627484e515da2e12598c60d00b11ebe456850886cf2e2c3d78366963737fc70a4b19869603aa545ca8715162e5a58bcc2318e10e965c28eb90bca32c2040cbb31a19019e033808107492c466db8db90f4a1eac5cb49f391222d1c4f946558fa61952053c0a7015206b2586c4e5065e12c2585cb83115218d4463437786ee2e2a57dc6ed0ecd2bd609c89be95e302840d844d78272135a576cafb1701273e09889ce95ab14c44644acd84da25ec4d34ac9988224ba560c14908ed2aee2a889cc956b243421c4aab975624d4265879a9507231428089ed04fd0e6e2a1839a8653229c564403982fa0ca401c41a18d9606842ef45ad82f617ca2c2c40d08fa115a1a3c3330965072e4c2898b06e226343768b110f92220c3f78aab127a2e1456187bf05de0f8c1998339066e2a8446e83ad030e228c54185ad12aa26c45ad8289039609842c28205068e2e0a555c98d130a0dc452b877f0e2626d42d6818714562b0a553c5ad030d167e263859e952318b44f189da8937126c51d443988722e12148c291058d0c5610487c906292a365c18701114e21543af465b947a240c32d42b385662d0a544c4cb09d212e2478c8f1114102962f680a494fb2e2c4c58058922f2e2c4be805881e7102c27389170aba1b5c1c0804d01e5014e19c8052895b054c2564a7b988224ca53cc28b195929c6264851a94d309843128bee94bf2e2c4c2805891732e144ad88b894b328641a848938816224a460c32f0a0d22c635488b10106033212bc97b1181095612b8254946f082428686508b7716ec1a28932945b011425c4a0589ce107c25c435d8a9a0d724ffc551012927e62078c328a172e1c28087790a1526f651e883893772e2c20f8c0e8e1b0fcc1ea448787e2121a324c3070e190b7e32482de84cf080414682669373138c23e48e38a56238c5c142cf8a4e0b3c5c546e98dd22a4454145d184da174441349b592f6153c49e8b84861b0c346db82db142236445eb8db8935b132c55542f580860bd23b6c3df0ed920ee41d8b8686472fc419149a992fe2f82142c285195d250e45189428f9b081c3e642bd93fe0af2221c4431715)) (q (ReplayFast.packedGroup 6 0x1f5653d87d4881f103c1304c6392fa193262fcef508b912865c28a4109413176254831e90c70fcc31541d783ae218a62dcc9908ba225216cc2d904fd31564898b9296cf3c4c5b38c6e82ff244c0bf4a939d722e142f28736874b3a941d2476395261d8a629cf191e5d1d3e78b874e8e333c5c79746a78d4e1c62005c00b0e311c5e3538716989f002c38b45bd9fa616f2276cfd309d912a67e984a8891b020c2464a0187c628041ea4c3396a22e2a4ccc88313312f860078c8c8b7f04fc2df47b982561ee210dc9dd0435186e271861a8dcb1ef43724a7182e229c2171c2e3170526a65f08b8684af04ac12b4925801e26a222cc13b08b1170e4928b8084ab09545c1409181222e0a214c5b10b8510461088428840710441014a37824228da4c1c983150916c618b85b082ff05fc6484aa7899a1d2245cc3e307be2a9a431cea51865128645c886285bb3644164831705ba348468684a1101d16fe0a585be874b3ab41d28efe8cdb19b4454880c9883132c25c4c3f866e031261bc44f0355186e2a5861a9487002c521445d9d4a2e1475c85e508b903ae13782ff01d51ca64028728906f286441b4c359a1a18a2619cead0749287e5a48a1e8b17175c3c8413d8b1604f43ce84f698630fcc1ea4a859d722e143738a84881f103c4614c2f86da0dc432741d79d5e3b0c0eb46e590fa1b924a1c1391285055670481d31c0d008e011802102a92d9e09f814116cd2a1e0a5815716cd006600c801b02a925fe5c3838912fd2a162f28c8e94d3139c20586c282c31ac45438a8482bf05840af470985961c2250fca1f14d120be33182ca85c7206c17148178666190a302c82f0c091b1643e889d102e1b124bfc60d12fe26ca0dcc1b90c311816302826c9847331c604467f8cfe3bfa59acdad166930363e48b8a93fb37cc6068b8286ef2e2c20f83768c4f189c4fe48d38cca234a289cb8712fa144a469cb5111a5260e373898297ab3ab45ea4c0d98fa3032610cc7d198d2f565468bd4927f104c49f43a781b6038c1d3477b92021dea469c99311a5307e017804b09b5307613087ff0725031e06080c70bf930562678bb49607161c4de8b0295e304cc5784c0f93f2127a547c8ad1a41260e6478983151d30366fd8c098a562e8a603cddd16f530161f98b4285fb139417e469d81fa1a72601c5f11e163c4a5ffc013001e05dc2b045138a262e1a5fec4e7112516065c284e50b012fee5098ddd10552a0e7568a8297e305c40f043a787422fec1d3469381061a4c11a4bef8a4e0e6c4058bee891f21dc55b848e97df0e6c0008c8117d313245f44beb8f06251a5f4c17d13352496390892497c7132c28d4a2187c60f4a469ca210e69171e75785c6906313245f645118f9220c21bdc37b130a14423bdc8d30ef506260c4872f17012a16542827e97c328a45f94bdd899226fa563c32f09ca12ea0aac155158d2f5e18b88cb1b211c566d1871497ab323c5478bcd1d8529de1fa8a7695eb0a2c57a4bd1970e26346734589899216225e4c32f0816139437d4bc38a9a259a379c72b0de513fe3c184fe97731e0c4a04bb588162f225b1c4c908162f223a8c7d30ea10c5e18b8c9117fe2d8c1984a4f8f7a293a5cac663149231e25bdccc7174629f459dc52b15c12cd6648891293eb31e448949e191161422168c543060e27d210dc9e10f3a0b42048c21b01210d9e18283668b030c1c1fd8580963f18644664afb8e1e1f522c0cb850c8a16041304ae791ba286449a46b5970a28d435a4ae19be231e2268cb83114e177a149c4d105251ee64bd87b895570fcc401403380662e1a202c9851716149c20242c9859232445ff8b6319bd1c5651e8dad17fe232c6c88cde83db16c463e8d910c7e07b216bc71505ad05fe51e817e951f3b7c60149fd9dbe314a044cedf011109464fe8250951b27f476447a38f460942541c7a31d910c9e709832694fb384c631430d861a37a253dc30d1bd5002e186800a85b70b6c6f4470f85b637aa353c2db0015170e57085c28b632b846f34317862e16c2352c3170e1d0b2616485b0842b1a945c28b810bae1a9c3f9417982f208524fcca83170d095e09d82569353004c4fc470d8cca1c323e2c7c5151917465a085d088b31f5c22c44fd920626a2216c4fd170110a60bb842c829b053421449cf89ce2cd22c6c58d1715237e46f8b8a8407080c4e74a69963e2a3a51bc12b14f91f3620687cc843304fc10c434989d20d223e8c36f152908de4c682368dbf295c36f47878c5e1f443c349a7884a28da426c905134d1f063e0884c8b6f34844af85b693331c844668afa8e6b240c4cc42d78e2e1cd416b4a43970637cc2958718947b0b243874a3986d61fea509cb831be217dc58d42fd88160bf20f9cbc303e207cc6504a05867a2aea4f7c4e909ce15924dec98517d6202c293839a8a6b14d464542358f0a034209bc207026d005644f8234801b00540068c810de926d61b6893c8bc3178403b41b587c6280c1ea419f833e06d43634923876629ec491499f91462aaa493ca2b1432332a47ac8b3124d23663ff8a6891670394228486184de0e0402384da9053081c475480f900a33823eccb8b12fa2cbc26c47398cda2d444de439b86da0e6a382c877184e21e2361c4c902e212e235acb85120622820f6c9131701075e0eb81ed0c4d1a8e2a985430cbd) (ReplayFast.packedGroup 6 0x1e94308851306e22cfc29c8b9683cb0ecc0f28d2112be1ccc0f387311be21cdc48484f50522237458a8a691702072c3908aa1117a213c3b680430e961eb437642919b220cd4022804317561134227884f07c6289c51281ab14c60d5c14881f309b22dfc6108b27122a2c442d846ed99360bb20f2c40b02f613c42648347170a16b41f988dd12820ce425c8117051e229c2eb898910120c243768179066a01140218bab0882113c42783f90356298c1b88c2f0d4621ac51f81e48ddb2a845ae874b109d144e5c38b8b16fe2f944d989f10b3113e617f8a3e89431a7432b41299e162e1c27c8afd112a29d445e812885671bb444185be844f2e2c5c38b1518a61ef45c284f102f629a45c0828f165e1f643ca897d084a2d345a383c9076613242d68347094222ec450805b0b9e10045188513071231141f189b3186e213c113881d13a60acc364452580b6175c474403f970e2c5450c898510e21dcc1e283cd07961404041803f0a4932ae5128b1089572e1c50c89850ee60f144628c370955059e2788b8711ba05ec1478b85120615d450c89850c2a059c1d984cb1266266c1e28c369923196c6864c7d8666240c0df4c5d922a30865c285e504d2117444a8c208d9b1b3463045b18b6232d436686f698a72e0c205879f1281313e1a4895096cf0c1423c496f912a2bf44b746bf916e1d8a16cc6bf05b11c665b381410e310fb604b83ec956b2ad45c24c3781061a3c4b84c09828610c259cc9cb1e151c2e77a8b870e16314c57e875b1672301a600c54d1189226e31a8b2f113525be7c4896e950f31bc5438c088e333c2c77a8b87112a1c646008c748def34844af86f68207016c2eb810301ed0276267840b1126027423a4c03947e0bb227bcb8111fe29d446784f70036173c1768b5d02a6224a5b6c05b10d12d9e77a8bd5122a3bd45c388950e322d9c46748f5899204e447a88c892132f5c6d18b81141224224ccc5b5133129be6868a2d9a421c546d18b810c5224224b7cf79093213e2484ccad12de3182344c4cb17061bfc2098a6f18821a2402287a1186d0cd626483351459166e272859a86b32c8c50c88dd06b1103e0a9840e8d57286448488d117e9114e355845313651d8e47c8b6d096d059e0b3896689f32bac27c449b9906300c6294497892e126a078cef501e22e1a27ccbbf0ec6313a15fcbd5099a2bac3b085bd057e12a42d184f9177d006663780190cc5308657e8c6f184131564268caa989f168c2768c5c97fb28543b285bd17fa0afa610cf1315a20d4c6034c0983ae31bc6488662980f28543b285bd063e2ff62548be18b46126259ac5f717452c7e5d185f703d92c5e5df85a286f72e1c25c837b00a903c644a8719172a03c2570c9f5189d2a361868c4e94fb29ec62749f5921a29ea4f1c74f14f5008e6108c0915c229f200cc0230032304a47ec97d1522226a27ccafd112a1c645ca84f88a5737cc5c1852b0d4d211e4f1884702e51b3e47e8c608cff171c33f40898d9e2e3c04447cf962227c425b41d79d72075a0f2c1e50ac913e62e3867f1e250c9e3e784f884fb13d413e832683db37740f6407b86de083403d4175802e05d45f0490d8d4a31545eb474f8e2a28f459a44ed9f4213b22d1cfa10b451d267578a8c8b7b3ea42de439987321d3a044c0890e9d1336266874e8e7f0e6439f46cf81121d222f3cc7d0bcd10a65a883ce858f0a8416341cd8442073436741ed83da10a2470c1ed180d1ee64fa84a68b6f04ec3dc45b18b6e34844af85b088b3048c22c41ed828e07b246ac34315251f0e16b8a928217377408583b7162d19263ce868889f313e41364301883e2e14168830109ca19242c0458f9b6e36e40fc858e8f332e2c3e188e08f2b2e2c58a87c318c5186e48688d482ff1e543cc8b1e828f05fc5eb401f803e006c0a38bfc85730ae430d4c51943633ba229c54d08a50cd6264844f034d026e19a8645013615e2603cc07122510be217804489f31c0427c4651971631443284b0989ca102c37d49f396122a7c4f94c5198a219322fccb87161e17e2657cc2f084132b62d88dfa99572e1c4d88bb289d7229c2754aa5970618b440d86c88d6f2e1c51485128b6716cc35b494f82f6253a4b5c53108ad253e0c48ab68bdf2a944b585ee91fb368c19841d383a623f2346c13104161a32223c44717051ade35b85cd129d134e1998903079d125e269845108ae039424b826e994f2e0c13687cf0e021d7a162c2c51705327e2638c1496772cec5d14c019e26006463746cf80b61b3a238c9af075511be2388c0108dd327602581a49937054c46c4b638a9a2d8a64bc8af113e178a3ebc36f11b10b163eb82c496772cec5c34b959bba23fc6148b3b17292dee6ee8bd71bca368c5c08d9106622dea648c02319892cee0aa8b2114e905e60bc801313fd0c9e27a8b3b064d2e9e08c8ba6991b1c041764c8b9702178c09e8aaf0da12cce3908b3299131e0c4cd48158cca2d4440a493792f624da0ebc1d71dfd321e199899a8c370fc430d4c718efe2c0a0efc8dd1542077a2d4c72b156d09565a886650b52122440a414982920952611c49f05d9130e26186b3097110a65bd8c71184625bc214431d94ce0c72640c8f918d531de635866298e330245bd4c679702173c6434b7b9be237ec5c18ba304fa2dea5ebc6a517ad318e5c58b2f18c5))))) (q (q (q (ReplayFast.packedGroup 6 0x29a45c08b83114e1ef403c8b870f8212fc0bc8b5116922d3c382887d020213a437d83cd06720cdc2214101970a28d4481881917061ef435a813f02962a943e28b29087622ec24885d511ce181203cc41f170a00a401f8a69170220645c188a70f7a309c332866f0ce2282c5018179043e1b943828887020213a45588aaf0df62e1c1e2833706d222240c685f30ffe01e4267896708a623443f08ca6831b240c46e835916020ecc5d583fc82f32e1451a89031706229c3de880511ce12442cb875f0eee1dd421c41018ce219bc6138b85146a240c40c8b830f7a1ad411c8aa50c5a206c5948b7908762dda014ca69170200a4397879f127d00a6014836d16a2107c3be4029807e00a4080830110e605e420f8549174a281c3cf830906ce1bec0be8c4e82f300fc0148a6902022e1c180841f1432025c2a48b810f9226f458a87710e0a0fcc15084c9179205e426487c9162a26f450c883d105a020c24789030a922e943fc879f0612286c40f821882f31f341ba83730a0a143c3ff855f18b212e41bd8365031a00d41d3838482d30bb4557816882032e1c5348b8102f21cbc3958bc9170a04045a88bef028105e65e485450992104c5c38979005200fc5348b81170a240c51a83f70546025c1f9879f06da207c18a8bdf0e0a0f2444187f30d6a05e402d82a7180a21a407b82ad01fe0e0404e82ff09ba11c40c6419d8fbe1fa4382410198b224fc19c882506ed02464c18bcd191d00a61108a691702229c0808097083e22b41f98b430122009c01484b1096603d4262825b117d02461108a691702229c04b80910a8a22b41b289c5043a067210dc0970a4104065e48097170a28d420f8a69170222b4110836d0f3e30141f983f70ff60fb452683db167a0f845c3810112f22f7c1138b8712f20f24457889f143e086a113c09d09ba0d2428f89c71785086e46e8979170a240c51a85a1166e10ec41d89dd04362abc54c86b1151622820d4c1a91941080e48a8f0b0e31067604b8a69170208840ce89a480eb1994069406f92e60e841dd806f00ea08d428041fd98e619fc6248c6e82e708840b941e7970e0e2413f89b3000a07961c0869283c713845c341b9970e32ac3b14179970a2e042eb81fc82d304f437f86d10b9e233a0b3c2311191050650c812993262a0439a411784061e2204fc483158100fe01f832f161100fe5be8c53170a13c40bd8a6917020a3c45385f71b462e2c04f8141116e170c6c88a11172629ec53e8b871dea13242d6840b1282045c25c8339014e348439981e719be206418880450d9a3c2c04c854d007e3cd4094828f09e22e2c2058941013e05045348b8102f6132408b833918a62e144538b870b5a029c0f388190b8612e4022854d0622026401f8f351b4622dc6c88a11172629ec39985f71a42337c36684f51e16179475c8ea514fa1cc439b8ef51f121bcc62a83351a1a00ec2d88c7518b904a61488af518e9029e5c086ff0b86175c2ff87a10539027e5c584f102f60a3c5c28c530bee29a46d18b871dea2c541138f0b099216b42058941022e0d1c25c833902ce06e41d980a7081605ec27884c9068e089c5348b81170a16b40dc83b307e6059c4a083390972045c5c38b8b18a60a3c45385f71b46175c39c8809061205e46f8800b013e2e04390842d16ba09fc3a6874b03c5027e6c880450a9a06f46868bd713ea0cc4509809f0d9a195c07e869d00fe08d45d540a79a42257c0f3871513c637c453e8733014e368c690871514fa257c5c28b810e4210b445288cf143228a479a8d0d145a0a42053c0450a9a12ac0de8a6f013f2e1427885e51d723a9439887371e6a102c0bd84c907e63de425c84dd09c6250419c811709323c2c77a8b871f120a3c14884f51e3e3c8453a8b89176211741dc8135014e027c0b481f1073204a41748b3e837b28a44a141b982ce102c4a0833902f6132425c84f1068e045c1138f0b17162e1c58a8ef518a61ef45348b81051e229c5c285f71b4604fc4af881b119e079c6f8800b037229a46d18c530bee0a3c0bd840b12820ce4264811703ce37c40058b87027e233c30a829502ce12e41138f0b17162c5477a87bd09e22e044538b850bae1ce442482e303ca3cd42a987011b2206f45c3884d0b2a00ca0decd0d17ae27d4198873305221b344c08a49099e13e20dccd210e2a278c39981bd170e18545c58b15110618e40f285bf0baa1b843a087530eaa26c44278b7f136625640dc41bd808a15342558f35052224246868885109a03e45d782f31362068c0de4291970a17947528eb90e6213d439b845d099a25ba0f2c88316ba1d042df416782f6132420584b909c6250419c84f1068e045c1138f0b17162e1c58a8ef518a61ef45c285e51d4a3e245348b81051e229c75c85f71b461bcc62a816711ba343479a8bd713ea2b840f28a691b4613c45c58b851702314c3798c551a1a2b844fa8bd702ce3cd40bd84c9081612e426e84e312820ce41a381170b5a089c7858b87162a3bd42f28ea51f120a3c4538eb90bee04fc14a895f0c2a0acc4678d9107e61ccc0f387311be20cd402287370076110422781ab05222c5415982950f7a2e145c085d710920b8c2a98b2d164e054c51f830905fe0d7c404843704de1a7c053855b078e1b4426f859910d6212c54f841c852328b427a8c21122a16c46dc81f91492) (q (ReplayFast.packedGroup 6 0x294298852f0a5a153417688bf0e02252c13680410d5502d603f899101fa08d448184df125d02a617f855d0902300a052c40b11261b5c48f40a1914e30ec5a88877054221bc3378ab714a2154c05088a718762d44437866f14a2001c3bf88df170d02860548139099213a4050807f01fa01d41e2881e8143028400e848f00762f742c4878f00fa05f40bb80a48153229c61d86dd16a221dc150886f0cde2adc5288553081604e426480b5027219bc4538007187601fc07e869d046a01d406f8903052a14c422883bf0a9a18ac05440df81be240c14a83bf0c5621a402d81c50aca0ecc38081d91755037e3d38b86816b028400e848f00762f742c4878f00fa0bb43ff8701108502865c38985143217645c384c9182a1534296852f0a6204e420582a1118a15cc4c787e905ee1884311861d0b8a2264050822f135a094c44b40a1816a010416a82d3034a09bc45f80a1125101e602087ad00f102d62a6848b1206085c17a40a990d22eac02d8960814b103c17640a38b860ecc39088a70bae2d043fb88d10d72228c16c88cd0d8a166202acd0d0e0e3482015c4a50c85009609e81690bc500361b7860f17b21e0a003cadd15962b8c6178007066600945c2890307e60f3a003c02b053200345be8025170a2b2c5728b2f1876154c5c380070f7620b45c68a1917320fcc02a84cb153e2a6420f85e91702028c61d8add14a2229c597855316a606240bb817d0ffe19bc3828365138a086c00083050da602644f581d116f1028e2598c41064615ec051846d08221e0a051c3f3190a277c039836d075101565be8ae5004a2e145c3800717322b2c00687bb105a06dc50c88dd00560a6456e8c3b027231fc264879b034e06945c08b5303121ffc453866500021a7402a8a8080e723741da8a1b04de256c05240558bd63232003cacb001a2b8c0158055000e04e456e8c2f05321c4c0978b8711ba2df456e8acb15ca30ec1f186010eda24b463f84c917de1e6c0d38b8116a61b7c4a94007804a2e144ab8add15962b8c6178ae5165a2c9c2658a9f123a137c5f283e9000e22742bb85e917021bfc3ce82ed0e5e0404039405595ba2b2c5718c2f00aa1e141f983d480ab2df40068553165e2c9c5728ae315962b740158c2f00aa132c38983e9170e237414c8c3b0bf22f945f9898f126617b43478c3701aa0f84051868f099617a45c088a7083e2a7c05a804b00e62d4c0c4815b032e21dc3f482f70c3e188431183630a52171444c867505ea225c339814502be05942e5825f13ee0e1c0a983bb095e24a2051c1a5027101ce20f84cb0966310440585350d6501565c388dd00aa1e140df880b0d7901565f9898f126a0d3c3478536805700345c388dd00aa00345c388dd16fa2b8c56e8025170a107c5508acb15ca30ec2a9866d14320fcc06f8ae7030e2fd44ae8043054e170c374855d0c562ab41c080f30dae072401540558e2601545be8b870c7200945c28add165a2c9c61d855312ae256426f8b6b113a21dc3e5880b0d79015649388a2805706cc039400d970e154c0d78bef15ba2b2c5978ae3185e2df45728c3b001a28645fb80c307e600ac5e887fc801b2df445384c9004a2fbc2068b8515ba2b2c5728c3b0aa61c4c0518055054202a45138887045e003435e8139018608444058c7f17ea2fac400881f02b102a656e8acb15c630bc1f482a309922b9461d85530152001c43e800d17ee1af409c8bbb042216144dc8b9d0226121a054c02515ba2b2c5718b8509be084c56e8acb15c630bc054871301462df45f78ae518760fcc1ea83e30266030c4994213985e1c4c1f983d507c6030c49a41af970219044a341598f62069202ac87510ee015c4028197124e0152099c4c9008624842b981330e5e071a099c8a710de254c14486850f061f9c006c527001902a61f983ce81472df44538025170a2b7461d8639157e1cec43f875709be213a04dcf0b15a221ec5ca870880570a640618b3714fe27ec4ef85d8804b13942a98307136a00a404d8507004a2b2c57280a3083e00ac01d8299078a03fc06b40a3843a154c20f8158805729fc5c384c906b9009614c80a30266084c281850d0ace109c01580a9004a06ba109c21300fa028c2818a448137014427289b518762b745be83fb060e2b2c5718ae517021c8455f8a51114e203433785dd01360ccc5b787930e8a1cf45c386370b3e1aaa04dc55315c62b744da8b7d18762e042c988a70e422afc1508a5100522e645658ae5043e026c3228289010a2e1c5548a1911a22fdc66c421f8aa62c9c5968add043a26d45be8c3b09ca2e0455f888d0e42229c06f85dd060e107c4b483fb0e062dbc3a1849f142e24bc0ac89570695087656e8acb15c62cbc2a98cae81cb2eec072883083cf05145508998833b0a640f3418d8f922e045eb87151a1a348429f82dc80f30a6402082e6805301e4209803f14d22e040148b8306c2150c2c68be702f305f41c94079807e2e1c03c89bd07e629a45c0802917060d840bc84c90826286445385430532149c5dd80c31742259c0ce872f09722f1447a4179831a01e40bc418d807e29a45c0802917060d842648413170e2c8c46e8a19114e2e1448182990a4e04e412e883d106a06743f587e50e5e069c5d58c7f0d120eca0bcc2d10a0e0cb43ff832a82030f8414d40799182107c5c28029007e) (ReplayFast.packedGroup 6 0x54c21883f30055036602d85d702a628fc21883f3025e138c434838f04de03dc6528b90819b102c55686d702a6162c43140498bca00e44538e1d000e2cb45938b2f187601245278abf101a1c84446887f1bba222c26f8d0d0d4a0b6c08980cd0bae05644158c9901b2234446b871b0e0203cc7bc8d0d1e6a38740288eb90e263a945d8815e81e7170c3fb89a105b22dac0d388cc81b33de479a871302d1033624c8f79149e377455f888b1a1a1a9416d8f351c3a3c2c7c485531a42257c0a382d710563bd464c815702663a9406687a3100e1fd46f88e0910a22e8c15f8a0914d2368a066c40b11160a8439088a7019a102c39088a70e8a10ac05482250dad033624580430e861a7405486d705d901260038c3b009223745878a37019a201406c860b0ae503660038c3b009228dc06688050e5a1cbc587864f084a23744c78b2f165a2c9c29b80d90c0603cc0d780cd0e5e010c08041af8992310c49941a794661b6a0b4ce1d149e377455f888b1a1a1a9416d815910563264453880d0cce175c39085e51d4a228c480897b0e0205a4028894503e905a675c8bb102be268421587430915057e3528ddd05b61c5c19d873709323c2c7c4801f18561cfc57587610b7a0c7c25485a3177e2bf444a8ef5191d05665eb8a6882af38745278ddd1116343435282db1a42257c0a3882b19323bd416b83f309323de415087210c7e3c2c7c4854d11ae051475287a302b20a544318869149a23346d181cd0c52201c011815682b3305426441579be20afa0a2cad3193d04ce205888b0542131c1ef8ad3193e0bac1a2826f0c76312c5c84113800e30ec3718aa111ba28dc5f9819712a624da080c4c9038d03ce46e898f0a6e0a644aa895712b6311c2bb80df091631fc17a88b118a2170206fc6ff12ae296c54f8a610232192206cc19717e503360248007161e193c52b88dd131e30ec51b88a7165e2c9c4378877156e14dc2fc8bf317ca1fa40cb82f712a625ec30f8cb9126614a44ab895b01b1012601c88a7000e2cbc61d8553019a01246c88a111876229c0668ab71a1a0c5c38787170072132424c8f791e6a38740038b2f1e163e242a9854d11ae305401088ff00fe3bd463485371d4a0cec06f81710c1e368c21083311526179c1348c9915d611743b0889515fa2efc276831f0b4612a206fc295099204e42058299114e0e4c0d68c1701be011425c404982022adc43b82990bca3cd470e8f0b1f1205f4307811302ae05144aa88cf01e601fc21085370d3a2eac1998049037d03ce00281711b46343420584991ef2364470e8f890bb2133c5248ef50a62166c4c7853701e5044e6868d9102e2368c1988a11062e1c3c20584991ef23cd47858f89022605c46d1860f1a1a12647bc8d911e16008447f807f084231a429b8ef501e5044e2ec84cf1dea14c42cd898f0ae6231475c85370fd212dc7528ddd0bce008c3e18c9917aa13341018aeb15fa1d845df84ed063e168c25441019876229c55b813909920a640d381ad0726135c01c829f0816179479a8e1d000e2cbc7c484b909ca138c0f98049016b138c20580b506361ea445f40f39e6a3a9450883170e1e1c5c19885e70e6232643d18eb917621cfc575876108ba225457e8bbf09da0c7c2d184a881bf201c02e815105d90336264813908161cbc02b8393019a1534022833d00ba1e3417487b31839033601c85e5165e3e240038e1d1e6a0a6439784d7072604e426481a70816015c27281ad053e138c0f980491d723a945348da309323de46c88a111e1604bc06f82e91dea0cf46f880b501f2377416d8a8d06761cdc1348aeb0ec216f418f84a90b462efc57e889508ba32645fd8b1b19022e4a05ac40b063603cc06940499d723a945348da309323de46c88f0b01923bd4686831715c227d419d873704d22bac3b085bd063e12a42d18bbf15fa225422e8c9917f60cf402e82e91556307201cc00718762d4452880390e421cbc395841905322e1c024866f1502297c205813909922f7450c88d101be01d41e288008093033461d8b51009203fc01d8647016a261a03ac40b0cca01d447d80f395aa263a066c0390e5e0f144cd84c8809300e43978049078a266c264404998762d4452880390e421cbc14c872b0832033403f8b8d0bb2102c09c84c90a6203cc02440cd98762d443238b8700720a64528872b0832001c5968b27016a033406889710a6e240c50c8839099228bc06f8be5163a29645648a61045e296c08c85770dfe1922079c54d14fd037e07e85d908160a7c29688bf00ad02d659783f3170e00e4390872f1102224450e84c908160e4c0e380571206137c2dd8045012e204a050c95f1a420af4020ca691b4500e64538c3b16a221dc2a980a10e8e00e420580a8807330ec4538b5110de2adc43b82a101421d64446887f0eae02d461d8b5114a2001c453886f0cde2e1c52f84c90272102c4c2887701421d5c3a3875905422adc5968b270aa600e415385c317e209ba01cc0390992102c5c3898516a221dc3ab874710fe13a460d8aaf16d60de40f782c30106123c05240398082132409c840b114e21dc150886f0cde2adc52880ff091e00ec4c3807d14462fc436882ed00b6054c380826d08060f941f3803901be000446c826109c61ffc1168a9703ee11fc46440df8992102c46187ff097101062ec8c150dae))) (q (ReplayFast.packedGroup 6 0x6bc5438b95005d00ae37581b313f609bc01582ff00d101361ab81b3185600ac02481af1b222d1c07980a0805f0b2c3854015914e30ec42686590cf619743408b870992013400a8b0f17e600cc56d85a8802b00bc0d4802b000629a400a402f817a03240d48b8707e60cdc4538c3b020204e43ff894f0196336c56d802f011d01360d48659170e132433d870d06ae183c4d4808f009a06d20e3c721000e30ec3bf8a37064d05a67528e1d14fa0cec53d84991ef220ac64c87a304d22bac3b085bd063e12a42d18bbf15fa225422e8b0882673a9470e88a70e4201546d18a7d067629ec31f80391e6a001c5978f0b15b605a42f38c99026506ee1378b97182906de14c803b193a261a0dac139053200e41ab812f011e183c5ee41b381fe00ec14c89df130e0f8c4c741af9d4a1cdc62e41a980720fcc1e7860f13361322034c3f300d21be45b2826f16262e5c02280ea82af26c40244123968e223455f40818bca00e41978eb91d4a387456d808f03be34343528ac515b20ccc01580811bba0b6c38b833b0e6e237442e8c6b18ea3cd40ac80a38d4a377416d832f1d723a9470e8007165e3c2c7c4882b1932308448a8ba310a237c43cf40818dc618e44538b2d164e29a415980a30a2100ae1928333170e00ac56d808f11ba217400a8a68805700e41928b2f170e18e41f983331e6a229c0038c3b00562afc406837110fe06d426f88a311ba055a026c0ff00060ce41f9801509ce013425c8cdb1625005601c832f1d720ccc31f8b2f0e2617947528ef5170e257c6908f35114e38740038f0b1f122cb461d8da30e2a170c53e89e3119e0cec39b80151a1a18a4040895f145a37c43cf40818bce32646108b1f122900565c386390e4216e44f08ab71452117c33d867915b62b1445281bb1366005430c407380722b6c37583e317ca2c9c5968b2f168e03cc1ef8f351c3a001c7c481b7099201cc0db83e315b62f941ef817101022a842e184f28103179401c8b2f0c1e38740b88b0f15b618041f18be5036e06240d7868f1a1a2c9c5968b4701e6175c45380071f1230ec2a98d91024602043f48879168200044cb87ff06121be2040cef50c1e24f475c83df1d4a05c46d18ae106761cdc78589f517ae0cc42f38c9908ba133479a8ddd0366008c3cf8915040637c46378afd1e260d4c04d8c0680e7266c197879f1be201cc55084f314e2170a039cd91142229a46d18b930e1e29f45fd8c9911aa01cc4288c611bba0204198407393360cbc75c82991dea0f7c75283dd07c20f8c785840b0972137427185af174624546108f1f11fe06a401d80728247047c09187010de60bdc4d0862102ca171417a41b780720ccc0db860f07e60f3a0dbc333133613220d9c60f07e60f3a0d7c8dd07c60f7c24584c915b22b6c5a385d7114e2cb4593893312ae0ecc36f86ff0f3a26844e7879102e2310449c899b084616dc64a878282bf0dbc3078b130971044e58987ff151103ce5888a25034e17e2047c049158a2d1c5968b27011e2c4451284c9034e14042a688d7176a1204634408f80922d1c01c88a71c3a023c0af816914d1023e20584991ef22b142f28f35000e2cbc7858f89165a364409c84c914e228445638da31d722e4c53e871301e63a941f1833b1dea1cdc0898a1114e2368c5c9870f09323de4785855311fe09a457587610b7a0c7c25485a3177e2bf444a845d19322fec19e805d0f3e023c1f98be91399044e60a811314222e4c387882b0bce377419889771a19044e64c80d108ba133457587610b7a0c7c25485a3177e2bf444a8c2918ea04f40898c611be2201c3cf863d0606319a079ca711b4628445c98a7d0e1e3ae426484991ef23cd47858713037e3a943cf833b1be22fec39b8c99176206bc51480f3182a03444a688f6835f28445c984991ef23cd4686833118c203420d3c9e713d212da0b4c72108162b145a385e5114e2cb461d8da30b8613dc26481690c5234344f0884d145219ec32e82c303d600cc0bf8c8c82d3102c01c88a70e42368c2648ac71d72015453e8a7b09323de479a8e1d000e2cbc7858f890e263bd4752833b0e6e09a457587610b7a0c7c25485a3177e2bf444a845d19322fec403879f139e12ea0afc721114e38745388da300aa29ec2f38c99114e2cbc596872114e22d1c2e184f71b4600e479a80071e1629ec2f38a7d06861c4c77a813280ab2f5c02a8714826712647bc8f891d4a1e8c1348aeb0ec216f418f84a90b462efc57e889508ba2f22089c33119be34342d98d2081e728445c98a7d06761cdc79a88ff0e7e2bac3b085bd063e12a42d18bbf15fa225477a8c8e81a33a9475c8f0b1dea11742668aeb0ec216f418f84a90b462efc57e88951676080a024c5e5007238740038b2f1e162cb4593855300921e145148a27144a2c44015840b01a10366205829914961eb42678b670ffd034668686a51b220c5c3878a691b460cc42f38c99099204e414f871705323cd47c4812f019a0dbc1b5860f099e3bd460e84d7097206b42cd833d1d4a138c75c88d508ba37c40f984cd18c2225457e835317fa2b447898c6f122a2cd45bd40cd80fe03f4068402b965a01245128b27144e00e445380071876154c55f872110fe2dac24f84df155e2a74358802b161e193c52e402b955e0ad43c2840b053e121405480cd0fee1aec06c8aaf0d76) (q (ReplayFast.packedGroup 6 0xcdc45e8b2f0f3e05ec5c088a70aa6102c26484b9000e14b437a86ef11b209ec086815308da10fc04c83a117f20e8a003cb87000e1324006817b081612e45c0801b114e2cb459384e309ba00fc09c829f06720cdc45e817b0f3e0a341f9828514762cfc359836f05d20f0415788d9024e054c0128bdd053a01144d7844d081201b4070805e800f1324006817b081612e427184dd02720ce419b88bd1702006c1f98285000e15345da8ca908ca1f5c59f4007899200340bd840b0972138c14f833706720a1400383dd06821ea42614007801a00fc14f84c902f6102c25c84e3165e137419b8339050a32841f98139170216b43cf8df1117a29e4197833300363cd46ee8da3061a2a3414688a709e23bd45c380071e16154c618835706de0ba446c8a6b08da14c40158e071c120554471823304e215dc0de402b96360a44428871517ae348468680e9014e196c2b64025970218e43908c2280370034146817b114e13c45c38b2f1876154c481898514320fcc5ac84c913360ce419b83cd078a29e445e82bb081612e400d83c514320034481828d000e2cb45938c3b161e23742ba88df095630dc52c80df1265006e14f801b0a9a23445da804504aa0c6a00dc0b5037a255401f8139143226140bd828d016a205432d82ab17ba0d5406380670375005675c81ae801b00345c08a68801b00e40d483250bca3a941978eb906663cd44538e1d000e2cbc7858f89165a2c9c61d879f1be2005400d8d9114222e1c77a804d06760034021803b005601240478b4711ba0164079806f193229a46d18b93004a2c9c5968b2f007206a4192800d00762e1c61d88a7002a00ac024808f168e03cc00d8d9114223e240038e1d1e6a0ccc197879f1be23a94026833b11ba01640378c9914d2368c5c984c902720a7c2058ef50532179475c8f0b0e5e1cac02b85f3035a138c0f981af003e2e8c7048c6b0fea319a012c47b005e00940d78ba310a2007c3798ddc804b31d409e80250b9e256c0ea85f4805f102c2a98e09076e31ac60987f5099e173c17f89ef08f1007e4288041003e3772015cadb131a262c529400d970e006c00a88a7187600bc040802f0352006c61d88a7002a0a6409c84c902020694006818910b211ec56d802b066e1ffc03e84af0312102c14c8b2f0aa6036406a83e3077a2f9403285eb00e50206047810115b62162039c0a90149010618b8c6100820cc2037cdf117f62c6c18b8c9118d5016650882db0e1e377418b86f3003d013635387170bee377416d402f803604044c0801b1b222844453801500722cbc0d4879f1be20a6419b8325065e3cd470e80071f1206240b88bd30ffe11ec6d1807d172629ec5fd8a7d19322354017801b03520cdc3ff807d002a30ec453885915b6062423d8bd3053204e40d2804b00560352017cf79093204e406881a510a2012c6ee888501a900ae34889a8803f3154686401b9876229c00a81a9064a0ccc091850910fe1d5c3ac84df109e2e1a00ac03903521e7c6f883250bca3a941978eb91e6a229c70e8b2d1876005468686a500560a9c00d8b210d4e0cec39b802f0e42048c00f8b871dea13dc0408a4f1196028a017c02b053200bc6d181dc805f2cbc785803903520cbc75c83251d4a38743cf80151a1a1a946c883170e1e2fec64c8bb10bca37c40158b210d4e0cec39b8975066231845d189150c4e0e640038f350532013400d83391f12154c5c38ef504062c3c6378afd1e261c2c1a98c071872026c33186f30dee199c335877f02ae26c44338073025e23744538bf906de183c1748b1305122d0412b830900de00ba026c31712ea3e247bc8499003e1b3c068402b802a34343528039165e06a43cf8df1064a1794752832f1d723cd470e80071e163e240158f7909323bd4026801500563bd46868b8709323de43528039165e06a43cf8df1064a0cbc79a8e1d000e3e2453481591b46170c3878bfb14fa29d464c88d50266034452788f6809b364418b870f17f61c5c64c88d5176211741cc8aeb0ec23bd422e831709323c2c53480d10b7a368c18f8331095231842d18981177e30ac447402b970e00ac3358667007206a419280151a1a1a94597879f1be20a642f2832f1d720ccc79a8e1d000e3c2c7c488dd009a0f8c0398ef5011a071c4d88d910de61b7c09c83171bba29d4387885105ae20ac64c81af17462dec47183b3133d01361ab8553000e229c01c81a90672005401588dd161e19ac61d866700b2219c026406985320cdc01d87ad130e1e0c3ff804b18f5013614c812f019a06cc1b7860f04de2c4c17f802f94d217cc2678a3f15d900ae01c81a9064a005468686a5165e1e7c2f28ea5065e3ae479a8e1d000e3c2c7c48b2d164e34844af8147170e3bd438788dd161e1c5c5fd833b1932013459781a9170e2c3c46e83f3002a0ce42a983e3078200ac70e8039165e06a43cf895f002a343469081470d4a1c3c5fd8c99064a3a9438b833b1dea2e1c2f2832f1d723cd445380071e163e2461d8adb131a262c4028877005e056c3ab89b11b221bcc36f832114ea07b40d7402f965e3c2c01c81a9065e3ae41928ea51c3a1e7c4af8d0d1a42051c352870f17f632645d8871711aa179477a845d07320cec5c388dd1be20ccc79a80071f122cb40c383511266364454f8a9912b6137c2f78cad064221f45d18ddd122a) (ReplayFast.packedGroup 6 0x2d4400387d3133a2e1c41c8665016a13242058bef0c9a14c4605855f01c6328c46440b594aa3192029c9bb00a602d45c1805d02a102d65c38b51130a02d40378425018e1b0c39c8a64818f26145a880b50fa6001c32685310ca2132409c81710532078443185d8816b05c45cc816b09fd02a65c5877b120628d4559814109fa19c43ed891681170a7c054808b130a2e1a045c08b14322e1a045c02116b2240c2738b8116a20a7c28b808b00ba025c1ed8221140a00d44c38b3302f102a607f80fd117e14b42ec408b91a623ec5b180b48043240c27184dd08162d4400e84c902720a7c1ef8a23078a0f0c1ee8517170e1f341028263004215342b18bb508d603b4605846316ca0ab4083871d05c221840a7402192062d4428b84db00b6102c2738b810992200410284e509d20cf409c829917d2098440188d3183222ec4a4895506aa00844aa8b8110022e1c31c84b3032203540418847058500865d6826f052a05cc045401d89920a6414f801d00420bf4205833d0a32120460a85d9170a2e1c2a680db05ca14c42968903143210144c78475117e01d405483c3040a291c13088d315d102a628c84c9170e00740108c150a9a0bf45c28903081610142ec852d053e120406d8475117e01d419e82e5143214c44c78299016a035c469803513fd01d650c8b5108020efc03a8ab2810f132409c88b3119101ee03e87d080cf2e142f28eb91d4a3c2c5d88c5f07310036177800d0316006a006c98506720cdc45e828d050608840338aef15be00344c28339066e22f4146828304420dc449e8b85131a262c4028117170601dc4d885d5003624940a685f2801b2e04154800c80cf261419c8337117a0a34141822106e224f45c289bd189a26344c5807b100a045c5c180070fa6019c436807713622a8c04385a480ef0a243808076811b02342e880878086040203dc98506720cdc45e828d050608845c082a905622e0c3e9800c80ef17843c1406d9b6e02a45c080770cae05ec03d80c700da1e0c043841680db02045c5806d05de2e1a063c195025a1e0c4cd406d827202a45c0863f00ee195c063807b02f601fc0fc8db91b6e07fc146803f00da14c43db823b04ee0e4c26486250196138c25e406d81022e2c01f80a9170201dc32b82671706001c03d806d10ca197c2128bb9010f02a45c0828d00da00fc03b865704ce2e0c45380811716001c432807f041605d4122815304f21b2a03bc0a9170218fc0bd810100861324036886500ee2e1c2988081171636e46db87a50f56217c4368b47169a18645ac8b83000e067c0d089b30ed61c044c5898d190e209a03bc29500ee02a45c0863f051a00fc0bd839311ea105431288bd0de901de5c388dd01be052c040806d10ca003c070806d01522e04432817b170e02045c588f9051a00fc6db878306720cdc106807d14f208f411f885f168e2d340c9808701b222c456d837100ee026412486c681c32d645c380c701022e2c0548b811706001c453819f037e28ac2c881a310b5037e0408b8b161e2e1a063c06d16a202045c540bf834e03644f68b10815305ec15b828d050608340c040a788ae11542988c00814717f411d853104121932036c08102f62e2c036864b0fa62e0a036c0a7170218fc06380bf014605ec01f806d0c962e0a036c139171605ec145806f01521094298806c818f02fc5c5817b0ca2001c3258b82817f2e2c0bd80bf000e192c5c140bf814e2e0431f817b0516028c5c58b87130a0a0c4be837107d22f245c281f9116e25d44c08587084a031c5c380bf05de2e2a063c1390556132414f8c43018e0ecc14a88f50a5a163c1f8810f022203aa063c4c9084a0fa41f983d5145612e45d581110a9a03b205fc00f0035028e0538b810c7e2e1c107820b041a2e2c051878305dd028e1078b8b04022e0c00380c7084a083410582090c9a04e42648c1d16c202fc05140d9834e1f3a065c1bf0db230f2063cb8b041208042c380071705029e0638185014d031e106818081531f4c003864c814f0a3415b8282814b2a8441b40a3882a2502050c17f170e236c2ce8c0e811f213c40b892a811b21142e8408784d6074c5c14085945208d2040c36d041e104c2a188ea80e7070c27d406f9716001c277406d80da23d2033cb8b000e195202fcb8b161e26c457f400f8416062c009800f16262e1c5c5828900be2e045868b8500ce26c439685d5182205342f9406797162e1c02f8b810316004c0078b130c962e0c0038065161a2e143e9820b051a0a0c15d8221002e0a14328886b0e26019c0a980850d9613440d082ed0132073c03788dd15421e5c3a58653091628ac63e406f853e0a745ee85ad0bd6319c0ff827500fe03f41d740678416062c492406597161f4c003898516a2194202fc00f002e0a5a02cc8bd14da0982013c32f0946102c013896c800f01642a98b2f000e2e14183804907de139419782df0b062c4c2bc84791632009c25840598aa62cbc0038b85060e012427288b5065e160c589404986de1be2013c087004e0ba2020c8e3096d00e60aa88e318d60ecc2da8797197500be5578a9b02c100ae19b8722801b0ae42738185007e2654146829f0816060428d807d06de17f434383e9013211f448c843104f612b2003ca71001a05ec003899b0991006e19c8337117a1e0c174807d1529001e19c800d007e)))) (q (q (ReplayFast.packedGroup 6 0xf740088b5b0062240c205801d170e0004030804700b6136c5a88b87003a02a4045809c80c3026452386d506120bfc10c826f14360a9c09a85f912d6142a027cb85120600445ad840b099200a400e8b870002026407a80ef0a8e016c027853b008e145426a813517ca029a027c8bf0139011e5c28b5101521cd451a8ab50ce210dc24489d501b500d608d811516ad00c650684ce8057006c58440298816006c264860f0965008603086f4803b0db400080990d8200ac0408b510002006c0298b81003a13242098bed100215340108031003a104c00d8053170213244008b5101022e1c0148bed0a9a00842ed80e50a4e0a641038069026e018c53b838100762e1446980ce80632e0c453862d10de281c50785070df613a4478402b87e6000404c801b17d224fc0bb89c4804300a414c801104122b5c53f88ee803b2e1c5a880110002006c00e87d30fb62e0c0348af3170a186c0a0401d961e20b44e089c916a202d45818a570a0e2a0441c8b84802326ec4c28b868003030c5c58b51004200045c187d3000e19344c28b86800300840618b871716261402e80010ffe0fcc5a8801b067a16040238571084a004446e808b099212f2008cb8b16a22614023805300360a645ac805d00021ffc19e858104c200d44a880310aa2025c1f98b81002200ac00e404780360a6402e80010ffe0cf42c0826100620a042a88b8b130a025c1f98b5104121f2424488d114fe2f1c00e802b905a02a42ab40118aa22e2c4c280970c9a001c008869d129609bc06e8148802326142bd8a1d0ae5000614c8b8b16a2006c0238b87130a004400080830ee60dac2a6802a80230dac00b801100ba025c1f98b8b0ae219342128553000e2aec18287b3104609644e5854d01c61aa40f285008003000414c8b5100a62e043e487db0fba1224540880500de277c566804e80df0a641f98bc7130a0dac00e82f91432153c2e485f91566286c4e18bbc809f242c53b8b84808f025c1f9801b170e08241b58017002201745c58b51130a1e9c326842515761ecc4e5854d166d00861f980c31716006c0298b810a62008404b807309922e1c4c28b1505322d6400e805d02720a7c055804f01862e2c0108073170e2c5409c801d053214c4023856f047601fc2ec404f80ee189460580b300020dac05c8a19009e08245ed823b010601fc0588b4309b60b0407f806e809f04e414c809700c6159c0c180ff010603ec161824b009e31b2059c139053215f4031856711b203fc12380fa80df01bc1c040b196a22f3c42b40ab8272017400e82990992025c1f98b8b16a2006c0298b81044222b4526896507b609bc031856f047602cc0588a390ffe2bc40d88c570156154c4d388c88197011c09c8299003a15bc11d807f0bb1013e4f283aa808f0a7c09c805d16b20a642648b5100a62e0401d80ff009e011c5d68b850c4a2ccc39c88c9019e25941ee82ad058211f2039cb0f170d00860618b83004201945c3402181862e2c5c180070fa62d4403980c317162b3c2988b8300a62e04063840b0992157c0108b8b000e1f4c00d88f317362c2429884250992157c4c9805317021bfc380800716a2006c5c28a3511a6021c464838111f6288c0948b87103e076c54886b48043006c04388c90702008420584c90002266c37d87ff08c2118c02440218042266a039c587170d01be264813500de14c424b845680df13242b1854d0ee500860618b8b16a201bc21280070fa6014c5c088a7003605ec38f894f150223ec03983bf16121bec0108b848187014c5c080c3114e020400d80cb0e0226ec20f8b510fa61dbc2648bef10022aa2065c0c300a62e044dd8bc1018f1f4c00384d081872e0c10385490d7901de0be895080d32d444bc8029040e0a64040801b00a62e0451183bf083e132441485270486060c061880104960934059898f0aaa03d200dc9bb00a62e041978b8500d20c941e283330f3e2e0c45387d3000e1b1c2ef81530e0201dc00d842302e901de03b841117321e0a03bc0070fa62d44528841900de193432884250a6208ac4648087099204e4241838108a223ec2a686650ea22ae434b88910d2a15644ac893280d3026419b83cd07960ce40298b8100d20a1c08e812b0cde06640cd87ff0f062c4c03b80690c661e7c5c140778f3e26ec5c18b51000e04b403b85431016106a03bc8a7054a1934328853101ae23242648329101a07ec02b4069865e2e141e283cd0666014c5c0879f1706229c4dd8b51000e1f4c03b893111a618b44ec849107661bfc2e186cb00d20a6406681cf05da20143bd80da80ef1e7c5c189bb0fa6001c5a880531702229c1e680c7100a032c040886f1502202c03b40cb8f3e2e0c0658065170d032e4dd80cb130a2e1a065c40b0992014c5c080c7100a1e7c5c189bb0fa6001c5a888a701320cbc1e283cd07960ccc037864d0a62035c43787fd0e0a032c1638309073e152c06c40db859e176206cc31b1191035e2058337067222f400d80d708160cdc19c88bd0036232423383b081af23241d88469073d032e5c08b83114e2e145038a810922070436581a1086a0bb2063c099079a0f2c36a879f170626ec3e9800716a2014c5c088a7133a031c503885917de1944037864d084a14c426484b90196118446440cb800e19443268531073e118c46440c78f3e2e0c1978b85078a) (q (ReplayFast.packedGroup 6 0x3de40ab8013170a2e1c01f83f30036102c26485e51d7238747528a691b462e0447c80c314fa0cec39b895b0b9e000c7858ef5020a29a46d18a7b1426025c3cf8be91025041664c845d00ce2bac0a78afd112a3c7c7908b8918560ee42b1854d020a05dc06285f30e42038c1d68b69153a325a082c00101a62e7403e81670fa1034e307836f1911031609a840b099200040bb81430be612e40d5835b09ba138c0f88309167e0dfc23940b594d2368c198803f1c3a27f422d82bc81370cc447c89fd057a001c690805f0cd61cb4420401b8666134c307899b0991004e5c38cb7170a29a45c083c9000205ac1d9809b02d62e1c65b83c9170a0ecc2f88f89181a29a45c081210502241442685d5021a22ec27480b5170a179475c803f1c3a3a945348da314fa0cec39b84e914f62e044268d0d0baa1cb4482828100022e1c0ab895f1dea23e442085a70cd6213c69086290996179c64c845d154e004c2658a6917021e5c2fa881f0be6041419b8177031e064406a807d04c1004e6c882bd122a31bc38583f3187e057c165811302aa004c00d8df0816b09fc1c4838d07fe001446b88e513660f8c1fc86af0106034c1c0849513a22e7c21281788137026c143897f0b9e02d4062833917d103162748b130df60cdc3ff84b9099102d645d83330992266c06287fe813705ac5c38b85196e0f245348da3170204cc480897b100a026c19984e90df6102a04dc09b0256364444186e10992102c621818f032202d45b485b50f2e22b43b38629122205ca04dca691b462e140998901021a29ec0b58b87007e32dc1e48e1d1702026c64c85e712ea23e40ce814c81372e14099816b170e0004606815701362e7c21284c907e605820bccc0905d105ce07c8d0c816b2e1c13f838911ae22c204dcef5170a179475c803f1c3a3a945348da31202043453e833b0e6e2e1c2f8845d154e0ccc65b83c91f12001c04d80b502e627f448a801518de2ce464181bf15fa032c0bac75b029d05ce5c38a69170206e4513814c826705ac09989d102e504ce5c28a69170204cc274816b170e32dc1e483b3181a2e7c21286fb02ea13a45348401181a2e1c5cf84c9084a1bec19c8cb70c9a2e040af89c313a6280428088d104da07043cf80c682eb1244473826d03821e7c4ec80c682e72e145348b87196e0f241d98b8113ae1242099c16b170e32dc1e48b85076630345348b81117622842e7840104fe0e241c68133188a00144d983e302920fe404180d3070212544e88b9f084a1e7c1ca89d3072228fc063416b82e605aa095cc0d170e29a46d18b8119be0cc46908d0d0c6203e4468812a82e729a45c0879f103105ae00084c913360fcc30783ce82c3134c3078c42818729a46d18b81007e24343a78b931a1a348450880c31b2105660f1852304fd055e0008f3482ab0e0c24e8b8282a3131c19284ba829f3de47c48499029d01b65d18cb51c3a01b463c412d853204b4539414f8ec22c5c088410995ee2904084414d8d7e2e1a09fc13f03cd043601f8a690219044608880470b79052650c8a20828f0e242b583a0820f001c0834059807e01620a0c03f0f6d04de470811482671adc5c5412b807e203a092c03f0249045e01f8116818f2e0c0638b8a81df001c3cc4081810203ba094c03f19c1049e01f8cea824700fc3f68b8a81f303e45c5411d83fa075a026c04d0a55046e45480f30fde037208bc8830df904566d18b81141207b2088c31f0952011a050cb8b0f2e0f8c58780a10bf5013e0278b8a801b00345c5401d803a2e2a008c0111715001e0038b8a821f048c5c5405580aa2e2a086c18d171500960128b8a8213226c5c5410791fa2e2a07fc447171503f61628b8a81f71bcc5c540f597a22e2a019c033171503ce11b8b8a81df2dc45c540ed8dbe2e2a075c1cb171503a63df8b8a81cb0d5c5c540e38c722e2a070c4591715037e2b48b8a81bb1c1c5c540db98162e2a06cc9b71715035e3718b8a819f26c45c540cd8a822e2a065c6eb1715030e29f8b8a817311ec5c540b5964a2e2a059ca55171502c656c8b8a81572c145c540a9931a2e2a04ec2ef1715026e5958b8a8117262c5c54077930a2e2a03aca57171501ce5a38b8a80df2d345c5406996962e2a032cb451715018e17483d680c300fc10686f480a72e0c454862f0d8d00b6550802c809f0b145a040478a4e00041b6839b10160fcc1e7403783121c8426b403597022e0c37f8abc806314cc5c0402d8b6a122a015cad10be2026a014c29911e900763e988a710dd006e1028b9c80232c3c638400193761324014801d170e2d44008801b00562e0c3e9800709de019432684250a62302c46480870a9a2e441c0899b0992006c40884250fa6014c5c088a716a20044000809902f621642ed8a07141e01d407b86fb1612016c274846308c21fcc316839e80570fcc00d84c900a62e040158b85103e102c40083f700522e1c5a88011000202641ec8a2307c22d6c481803500620d0407f8037005a307c48380f70442124c02d8b550aca14ec0a9847308ee0c241a48963140e22ac5f288730212032a018c02b170a006c01483d9120600445118b5b07ba0f8426480531702207c205880107ee000404c8031009e0884023829501fa03dc02d8963038a0c2435a8a46808f00ac00d84c900a62e045c2881f00520f6451183e107ee) (ReplayFast.packedGroup 6 0x11c07940e3808e2fcc5c540e1808e03b206fc04709b1037602380e881b7011c07140d9808e038206bc04701bd034e02380dc819f011c06d40cd808e0362065c04701ad03160238b7e8187011c06740b9808e033205ac04711d902ce02380ca8163011c2c340ab808e02e2054c0470165027e02380aa813b011c65b409b808e02a204bc0470139025602384068127011c57b4075808e01d2046c047160d022e023865e80e7011c039406f808e01ba034c04700d1019602380648113011c326407781122e1a036ca150eca2f84088400b80da052c005406d9a1a34846d183190216195a035cddd10a201b40118e071c12260447c827480cf1794078405b8b86233c27b8ab10859015624d8b868083237461684c10cfa21e200ccddd0f7204dc48a8019023900ce6198712803f2e043908da30e9e2a3c02a401b97fe19da00acb83115203fa009c4cd171e2a9a005cda317020c640208662800b011c0ab895f1dea2e1c01f8e1d170a17945348da317023ae4606800515ee0dc404580a900ee03a4785812f100a3a941f9878509a6004c5588c1b1f12006c0058b87000a0dc403b83f30f3e0f3a005cb831be2001c2fb88a70016048c19d873700b600cc134884902520c2c6868bd713ea2fec64c845d002a22545d18afd0eb6053c14c88dd01d603ec5d58d910942007c5c54033970a179475c803f1c3a3a945c185f714d2368c6f8800b06761cdc7c48f0b170e32dc77a8b811a421c544f18bfb193211740338015112a2e8c57e8a2d0eb634340a7884d0c2e03ec019405b94d22e044538f21119e04f464589a312b61b140b1893280372e1c002837100ee0fcc1e7879f0035004e5c3800515ee0dc40548a691702022c4028b8500260a9c00d8b750aa2025c28a85251925004e5c3800515ee0dc404580a901d201dc09783f3079e2e1426987851d4a29a45c0803f100a30340ab8ef51c3a17946d18eb900262e1c002837100ee0fcc3cf83ce80272e0c6f880070bee229c005833b0e6e004c5348b81114e2e1c65b8c0d109a185c09480bd00660a2438087830a3a1592009cd0d17ae27d40098a6917022e0c4538df112be2e1451685d710922be410a86ad024e1f8c364401397f613d45d1845d00ce080c57e875b0026173c4ad86d1029e059446e893280272e1c57b8f0b1dea2e142f288cf1f120052002c00500021c4a002c013000a006c04b83f30f3e204c5f4404995fa05d200dcc0d14d22e045c1800709d500160008b85170e004c1f98cb7181a006c04d8049000e193404688d7012a004c3078b87196e012400384d9084a3034326809b170a0fcc00d800512aa235c07c806b0aa213242f9809313360c3c1e0805b061207a42bf8cbd136502561ea8a010eda078c26586d50126025c0bb806a811b0124009809b170e0fcc65b827f000e21545348b81181a1de4364864d09920cf4049405b86b6202402d824e80d73bd40098f0b170e026c4678b850bca3ae401f8e1d1d4a29a46d180f91a1a2b8419d873704d227d45eb83f312be055c7c48049011a2e1c65b8c0d000e19340008289099201aa046ccb7000e13642fb801b170237c45fd8c9908ba005444a8ba315fa28b43ad87c7029e02cc0464093800201ae0698b9d1402024c0ac86d48093004c5c3809b196e2e0c2a8809f05120124184806b04fe148c65984c901a501262a88001187e0fcc02480950f062fa204fc95f00263c2c5c3809b119e32dc60680b5013e3bd45c285e51d7200fc70e8ea514d2368c521833b0e6e09a40ab8b870162030c05988d11ef203e45758d0d029e1a945eb8afd15f6316a061cef5170a179475c803f1c3a3a945348da314860cec39b82691be62e0c0008f89181a055c5c081251a1a1a945eb8afb1932117400a889515fa1d6c0a78b73145a18243cf8b31037d027e32680c300d6076c04f40b59dea004c7858b870136233c5c285e51d7200fc70e8ea514d2368c521833b0e6e09a45c180970aa2055c1f9801b000232dc6068b810ae201bc03980b5170e1ae412b827f0612148c1d040b5813e01ac05a40c3807e01cc0378ef5170e233c5c285e51d7238747528a691b46290c19d873704d22e0c0008cb702ae2e0405ac27f0c2a26cc05f80c30faa326422e889515fa1d6c0a7879f106606fa035cef500263c2c5c3809b119e2e142f28eb9007e38747528a691b46290c19d873704d22e0c2a8815707e6006c65b8b8112aa235c24880f91a1a1a945eb8afb1932117444a8afd0eb6053c26480b5081613242a881e30c260fe424280d306fa01aa05accb3067a034a04fc0131706025c2a88b8701360fcc65b8309028e26cc306826d0502204a04dc105007e38747528a691b462e0447c80c314fa0cec53d8b850b9e004c5c383f300363c2c7c48c0d02ae257c77a85e5176604fc6868d910662179c64c809b007e38745348b8111f2030c6d18a7b1766343409f8d910662179c64c8b8502ae3e240098001170e0fcc00d840b09923a9453e833b12b6173c0018c3f1e16257c77a85e5050e18343ff8833133617cc561878306b60c2405a80151e3e2e24615837f1751026e04d8a69170204fc5c388dd170a00041f9801b081613244ad85cf000632dc6068f1f1e422e2461583b9018a034c1ea8b9d0eda024c53184d901de1a8c3f88b83013e13a410c409b802a27f407d809a820b))) (q (q (ReplayFast.packedGroup 6 0x7c00e83250cd20a4a010c02117fe3bd400e402180423072013ce1d003236445088d0d062e1c3c5fd8c991be201341a183310036005412880011e6a214c1e88b851d720c943738ea50bca245402386271dea31bc02a8048804704b43348c1c803f000419783ef07a500760008f351c3a00646c88a111a1a0c5c3878bfb193237c402683430662006c00a82511d4a2f540098b851d72179448a8c6f00aa0122001cb8700062e0c00e40039dea000a00ec007012a02c403a80f3018623745318a6917021cb400e815d02b6039406e893a802b377400c8d91062e38745bd89130045000e00c801b09920a646f88d911422013470e8d0d062e1c3c5fd8c990686000479a8a6908162e045bd82510006015c01b84e51d4a2e1475c8a851506179448a804718de01540244003970e2e0c00c8a69012a000470e8d911422343418b870f17f632646f8804d0686006c5bd825109323de41988f35000e3e240168b83003229a45c0801d003e02547c480011c3a36445088d0d062e1c3c5fd8c991be201341a1801b16f609442058499027213247bc829906623cd429880cf004e3a9407e8f0b009e005434185d900062eb407d82de805b03bc0448f0b06e203f4752822900cd009e1ef8078803f387400c8d911422343418b870f17f6326400d8a6916f637c40058749009a0d0c1288091003e3a942e380770cfe01540008f350091007e14c83df007a01e40a2400b9bba34344af8d21094e002c5c0401b970e00141978b8301ae0274002832f012a001c045842509ca1bea00cc00100322e1434c836b06de006a00cca69003e00646f888511bba00141978b0880332e0c5c088a700322e1c028895f1a42025470e8007174617dc08a8d0d13c2198432e8027170e01446908e1d0032257c5c18ba30bee04546868b81012a229c4f0801f1b461a0426486790cf6238c6f88a3d009a29ec5fd8c990686170c0008f351ef200bc5af8ea500721e8c7c4800308162b1c0688093107d009e065805e803300645c2832f1611006600c8005065e2c2200ccb871c3a01446908a3d1bba0b6c534801f05ae2fec64c82511dea00b40178ea517aa004c2f28b810e422e0c04a810b114e000479a80191a1a012402a83f300b631bc44a89151e163ae41978699176e0e5c1ca80bd004e03da00cc02d170e38740288d21147a377416d8a69003e0b5c5fd8c9904a23bd40178ea517aa004c6d180510c523bd44af8d2100023cd470e8df10092102c02a80191d721324563402f80021c4a016ca6917022e0c5c38095000e0234065805301e6022c5318a6700662e0c04a8051170e2e040658053011a031470e8d21147a377416d801f05ae2fec64c82510216229c2e18da31dea257c6f88ea503be2f546868013094e02bc623897b18fa28ac30080a1005a23144fc819704fe00bc284859d16d502be0288b8703be30d46868ea5170600040298f89011a3bd44af8d211e6a38746f8885d0eda06fc1978eb90032041416581b318ed014e07280c3120a22e2028cb83012a001c5c3805114d22e0406580af0176014c5c18007012a2e1c0288a691702032c05780010e262e0c05c806f14d22e0404a810b023201445c388dd15422e0c5348b81012a1ebc1f9808f0ead014e0298aa300bd02ee5c38b83000e02540288b85065e035c272808d0116109437d40af8cd6199c02f405181a602bc02880bb170229a2069cb85065e2c2205dcb831152025400387010d42177a028c0af0e4a3bd45c380d31a1a2e0c45480011e6a02e408b80731bba043405d832f00a22e046d1805b01e23e241788f0b021102ee5c180d31a1a02bc392810d0d4a045c6ee82db1c3a1f0c0578e1d01a634343528b830e4a045c6ee82db17f632646f8885114d212642058f891ef2000479a8e1d17062e045e580f109d2054406840af815e1c9c5c2810e815f04440008713015e0cbc58440af81a6343408684991be21a940268e1d1d4a0cec2f28b8701863de45c188a9012a001c75c80050e6e377416d882b10a2326405d866700a6180c303862f059a1e1c24688c701fe2e0c5c381531c3a00146ee80d31a1a1a9416d8001021a20ac64c8df110a217940268ea506763ae439b84991ef23cd40578f8901a103fe7c480fe82232e141978b08821f0cbc58440af8b6a173400180db00de046420588a9000e290429e890f07e605b45ae810f061211bc449838b073a02ba087c69b13b60ccc4d58265011d02ee5c380c300023cd45c180951c3a001c136897b1f1203445208b0b11ce02ec07d8577062504365eb8a6881f72e0c04a800714822c2c31a88e701f503fe5c28f79170e000479a8e1d093203fc06840d3970622a400080950cb227840698b8103122e1c028810d170a1c4c2dc8a2917c6100a014c17b0051019e75c8b851e163bd44c184cd00ce0122023c62700ed00ce0238032803f011c00f4015808e0052050c0470141039602380e4809f011c027410d808e046a006c0470019003e023800e803b011c00e40c7808e031a02fc04700bd004602380108147011c0514007808e001a085c047021d0096023802481a3011c0684109808e05a2083c04718410416023870a81ff011c08440fd808e0afa07dc047020d03e60238429171503d602389f3171503ce023865081e3011c07e40ef808e318a076c04701e903ae02387d881d3) (ReplayFast.packedGroup 6 0x2e0c00380130316105c34688a70e42036c03781530d960bb40d08119119a235c3a5874d011d006e00c8015170a2e1c004800d1702000c551801b17020034551800500062e0c003886d01e5006e4368010803302545c1401587ea2e1c19781490012102c00a8005011a23744c78003051a00fc563844b0892111411e88bd06d605ba00ac00300120cbc008801507ea0ba407c4015865e062c25140119706025400180090022062c000801387e630fc1748769173a22f419f4011800230fc5c0800317060a344538007170e02c421280050112027c298803f0012003445e828505060aec0088013000622f403d401384c21a3409881530ace031c365809904f6246415783dd07d6039c5c28103004a2ac421e4011800622f45c180070162109400280890a6200440988a6b0971004603d8260801b000c002803f051a2e0c003800102f602040068b8100062e0c0bd88a70102000400383f3187e22f403d886b04c2108c1d8815309920a742b081a109722e1427482ed15da15945b685ea801b03cc04480b10a62109414f800d099204e414e802900c2021c03f82730146050402c80ad097a0dac11186b2801b00ec155400b800a2e0c003808d00be01d4045400986722fa2002c003001a2e1a001cb8300060014003800b170d000e0088b85120a00245c180050006000404a8007170e023446e8a2901da02d4045837107e60f3a008c009000a2e0c0088b8105f6001c5c3808d012e037a008c009170600140088095000e00041ef803307ae0dc40794011800a000c0088b85000621340028b83012a001c009813b00be2e1a008c433170e023446e80ec80132e145c18005000602540038333064a00245c0884d002a0014001801101362e1a008c011170e182c0714015802604ec02f8b8680272e0c4538005000602540038acd100a1c0407081a10026248c34a867d0155004e340869710f100465148b8680132e0c002801900060c9407a8333170a0254003800907c602f45c3808d11ba03b40088b87011a0f8c46e80ed019202f40b8832506662e1408f8121048216ac265878b0eba1ca42e9401180be004409d828900de1ca43ae80d911521964020887915321a543488881124618642c84009970e05c42738b83000a0234003800900020dc4561400981be109425c84c8800b00145348b80800b00141978b08800b2e1400985d714d2006409c829900062e0c26488a7012a001c205801509323e245c280130bae000c32c80191b2228440028ddd05b62e0c4538f7900023cd404a8e1d1be206241a680090d162fec3e188510a7a326438980d0802b135c08080b7137e12e402180c109d221340188035170e03a40428045018625ec2a6865b0de20a5426780a6802700646c88a11000a377416d829900262e0c0008e1d1be234841648cdf17f61f0c428827d00d600541ef84d7025a0c940be8062802b3ae43738b851e6a3a942f289150c4e01dc02480551dea0e92001c0030027368c53440038002006c00c800300763bd45c38e1d1b22284468683170e1e2fec64c8df1009a0d0c198801504a20a6479a84c90272102c0db81a5158e0f8c1ef804b150a0e9400e80d50026015404688dd01062bf42b983530041002e046832f019a037c21284e50df5000e001832f1611000e0058b871dea0f7c00e8e1d003236445088d0d062e1c3c5fd8c9900160f7c75283310036005477a8bd5170a179475c891518de2e1c6f8804d0686094400984c900063774013800100322e1c46e808d1c3a36445088d0d062e1c3c5fd8c9907be3a94198801b002a3bd45ea8b850bca3ae448a8c6f00aa37c4026834304a2004c79a8afd06a60f8c264800300de01cc6ee8b83012a001c1998337003e040448d87ff17020a1c01080b30116008c05f8f89016a169c63c810518d620ba013c02702e21ed421784b4804f00045c3808d07be0f7414f84c900de01cc79a8b83012a38740038df11702009c04b8b86804f02cc38880bf1f1212ec63c810509ba138c61282ca8043000479a8e1d1be2024c7858f1300563e24036401f811a2e140008f35008617b418e895b01d63c2c63a8f89020d002e5c38001000600841e8885300e2007c0468d0d00323644198801b002a387450883170e1e2fec64c8eb90dce2e1400083250bca3a9448a86271be201341a18251008e0cdc001806f00e63cd45c18095000e3bd4637800b1a1a00646c883310036005470e8a11062e1c3c5fd8c991d721b9c5c28001064a179475289150c4e3bd463780551be201341a18251008e3cd457e835305320a1c03e89710046024c7858f1300563e24036400b8ffe040402180e501163e245318a69020a213c5c082cb0232229c410800a80472e142f28eb91a1a00646c883310036005475289151dea31bc0468e1d14220c5c3878bfb19321b9c3138df1009a0d0c128804700023cd45c18095000e022c7c480a900ea29a408287290596174c005402186de387400c8d911422343418b870f17f63264198801b002a00045c1836b00463a945418371003e1324001806f00e637c4026834304a23cd404a80070ffe3074080841717fe010c2598b851d720ccc2f28915008e189c5c3808d01163e245318a691dea213c5c08c6f0232229c082882100160b2a00fc027170e006400d836b00460dc40108b83012a001c29887111dea)) (q (ReplayFast.packedGroup 2 0xe0048003000a0a5c00b80010025001600d8019002a2e145c38009001a2e0400180051706001c00880f3001621b4301800f000a00645c18007002203cc42f8002801f003c0028b83000e03cc55088dd120602940348065174e1e02007c00f0025004600c8015170e0024008800107e62e1400680031702) (ReplayFast.packedGroup 0 0x4001833d00ba30fc3cf8be904c1000e00180010e25))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000800000000000000040008a00890000000202000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000800000000000000040008a00890000000202000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000800000000000000040008a00890000000202000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 45, 53, 84, 87, 91, 101, 103, 107, 122, 187, 205, 230, 234] 0x440000020000800000000000000040008a00890000000202000a4000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
