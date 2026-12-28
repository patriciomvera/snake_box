import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16bed029c)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xa21342280d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1558fa)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11318f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c53867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5602c)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x176ee65ca)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xde1442784b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b9)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc214426811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043f841) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x19a1742680d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21642a849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba15429815) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15787e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0xba1542681d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1538f6)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xde17c2784b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b616c2981b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45a839)) (.fork (leaf 0x1aa1d42a815) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c470881)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xae15429813) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac658ab)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xe21b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xda1442680d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1141bf)) (.fork (leaf 0x1b21642b849) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1141df)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62744d88b) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x16e2d459893)) (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61ec39863) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce33c638c3)) (.fork (leaf 0xc21742a84d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1762cc5589b)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10817b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1528f4)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x19e1bc2884f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1a214426811) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x17a2b45582d)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a631461883)) (.fork (leaf 0xf21642a819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x13a2344580d) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be33c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a214427811) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xae14c23817) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1548f8)) (leaf 0x1622b454831)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xb615429813) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021842f851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xb215c2a849) (leaf 0x120810))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10716d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16ced229c)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xda1742884d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1b21842c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xe615c29843) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a23344684d)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x112a23)) (.fork (leaf 0x1b62744d893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1857032aa)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xa213c26849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x1d61b43582b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1776e75cc)) (leaf 0x1da2b44682d)) (.fork (leaf 0xde17c2884f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436851) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b617c2d853) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce19c31827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc7e881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe214426811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1622b4558a5)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21642a849) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19e32c6388f)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18bf102ae)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc214427811) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e6f52a6)) (leaf 0x1822c4568a9)) (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca33462845)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722d44c839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109147) (leaf 0x20238460881)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb615429843) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x104139) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15224444809) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35469895)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1d62b45588b)) (.fork (leaf 0x19a17426845) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0x1de1bc3584f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b21e42c857) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe616c29813) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d81b) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1887092ac)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x16629c51883) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17aeee2a4)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xde13c25847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca31461845)) (.fork (leaf 0x1b616c2984b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16a2944a835)) (.fork (leaf 0xae15429843) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d63346588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1518f2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x108a0f) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a631c61883)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b5)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe214426849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d234464889)) (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043f879) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x181efc2a8)) (leaf 0x1622b448831)) (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e324638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x11018f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x16e2cc53837)) (.fork (leaf 0xe615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842c851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c2a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba35462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 59 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16c6d129c)) (leaf 0x1762b4558a3)) (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2dc53837)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762744d893) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x184f022aa)) (leaf 0x10e1b1)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc39853) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce33c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e634c59873)) (.fork (leaf 0x11718f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5702e)) (.fork (leaf 0x1141a1) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e72a2)) (leaf 0x1da2b45288d)) (.fork (leaf 0xde14427847) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436869) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b61742d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xea1642a815) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394628a5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bb)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1a21842884d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c871) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1578fe)) (leaf 0x1762d459833)) (.fork (leaf 0x1a214427849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a625449883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe15c29817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17def42a6)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x19e1bc2784b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc31833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca354668c5)) (.fork (leaf 0xf616c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4768d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722d454839)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x2023c460881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc598a7)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xf21d42a835) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde13c1780f)) (.fork (leaf 0x10d1a7) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x1762b45582b)) (.fork (leaf 0x19a1442680d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x118a2f)) (.fork (leaf 0xf21642b819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1181df)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1568fc)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xa213c26811) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61cc29833) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e31c61847)) (.fork (leaf 0xc21742a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d875) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a6ed2a4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x19e1442780f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xee1d439863) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b899)) (.fork (leaf 0xea15422815) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44a835)) (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x151872)) (leaf 0x1da2b45588d)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19631c61883)) (.fork (leaf 0x1b21e42c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c31847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2b3)) (leaf 0x1762dc59893)) (.fork (leaf 0xc214426849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2644a893) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ae15c29847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043f87d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(start h 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1816fb2a8)) (leaf 0x1822c456831)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba15426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b855) (leaf 0x120890))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14f86e)) (leaf 0x1762b45588b)) (.fork (leaf 0xba1442680d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21642b849) (leaf 0x121812))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe615c29813) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21442784d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61cc31833) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae33c638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1642b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x152874)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xde1442780f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1bc33847) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc78881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1a21c42884d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439855) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6334658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758cb)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x19222424809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19631461883)) (.fork (leaf 0x1b21642a849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa15429815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1a433827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f4768bd)) (.fork (leaf 0x1422744d895) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18c7112ae)) (leaf 0x1e62d459893)) (.fork (leaf 0xe214427811) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d232463889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16626c49883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x154878)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca35462845)) (.fork (leaf 0x1b616c2581b) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1822844e891) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2e45b897)) (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x19224444809) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea35469855)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3582f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642b819) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xea1742a853) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10ea1b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x188f0a2ac)) (leaf 0x1762d459893)) (.fork (leaf 0xc214427849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61ec39833) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1742a84d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x153876)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x19e13c25847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439863) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x114a27)) (.fork (leaf 0x10f18d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1aa15422815) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e470881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea2d44a835)) (.fork (leaf 0xe615c2a853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc2a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee62a2)) (leaf 0x1da2b45582d)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61742d84b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b7)) (leaf 0x1762dc59833)) (.fork (leaf 0x1a214426849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19e334658c3)) (.fork (leaf 0xc217c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043f861) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x1e22c456831)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc31833) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c66851)) (.fork (leaf 0xf61b43584b) (leaf 0x12c828))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc53897)) (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c821) (leaf 0x128820))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed64f681d6876721745e543b183de1a8a1d7c35b063d0e7e5e088ed10120e7a1d5c65d17950e9e5df8a6f0f161e921cfcbc10e422c44414439b87a20f2c0ea439797860634302827c86db0f741b6438f978a2dec445438996b62d1a1c3cbc503020b121c2c7ed03ad0e0e0f287d7100a1f421c0c243063d0dfe18f8c3106310df627e84f903b10dee10a8bc286f300245958b7317450dde5a58bca86eb26f44db81da86e725e459289aa86e31ea45df436f8d1219621a7c7ad177d0d361a6834f06db0f540ea436b826a04dc0ec4369986621c21aec68b0cb10d664e789d303ad0d4e32c8351890e12140ea434f977e0d342a881d5072210521a6cbbf0aa2021c0824093977e15440498104869311f423d81d48533273414c4347888a112c0ec4345a0b241a213fc27f1d710cfe13f8eb6866b09fc75a433384fe3aca192c27f1d6108261048dca862308246e442ff8412371a17ec2091b890bee1048dc2847708ec6de42f9847636ea17ac23b1b710bce11d8db685e308ec6da423d847a367a173c23d1b390b9611e8d9a85c308f46cc42df847a365a16ec00b1b1d0b6e1368d3e85b309b469e42d784da34ea16ac26d1a710b4e11c8d1c847f08fc68642b9847e342a120c24119fd09be1208cfc846333bc137823119c10ade1378cdc856b2ef439c42b397721c9a158ca53191a295a157cb77055b253c56242ab81520aa62b681268537278c14cca8114a10a4624181d48517001c47b88b112290a067658ecd12a109fe75680011d5d09f61088bc284f3049c015812c808f1054023841c84e711b427c839909e1092e68a80951a2d08f66c981e51b2908ee6d88db3031f2f0c0c787ef178908de6d08c131b45083e6e68dcf0417071c5e142099b7e07a46e042079b0235fc6ac8c0f1ab5002e0058d6f1af9002e139820b04da35041358d330496348c11f8d13047a082410782370476081c005906720ca328a005c00b1961081e1038cbe847708ec6644237846e335a107c20f19cd08261048cf6847b08f4682420b84da09ac11c823f048235546ab8d431a8a34fc6978d311a4a347c6868cff04f208c41058cdf19c2336c667815b199909e6677811f19d109ce136826b047235ac6b68d591ab609c46a88d3f1a62347468a8bf91a2d09c66ad8d591a86301c6a2426f84de332c0ee8ccc84df082c667426d9a6a079c69b426b8472092c690423984d609b411c8231041633c46798ceb19be338466d8ccf02b23332136c2411a0109ae11f8d0e8497092c120823d1a05092e11f8d10848333e40018cfa847f341c0ef8d08847b082411c8cf48413083c1048ce4841f08dc1078cd4846f08ec11b8cc6847708ec11e906520c6328211ec00b195d08ee1038cbc847308241188ce28413083c1048cd2841f08dc1078cc4846f08dc11c906320c2327a11cc00b195908de1038cba846308241058cd08413083c1048cc2841f083c118906120be3272118c00b1955083e1038cb884170824660820b041e417482d8c98841f002c653420b840e32d2104c2090416417c82e8c9a8417002c6544209996e081e5dd8cb280172edc65240098012317c00541fd8012317400541ef8012316c00541ed8012316400541eb8012314c0054007801230e40054005800a2f9c00341e9800a2f9400341e7800a2f8c0034003800a2f84003400180022f7c00141e580022f7400141df80022f6c00141dd80022f6400141db977a2ee45e941d997762edc5e841d797722ef45e741d5976e2eec5e641d380162eac00441d180162ea400441cf80162e9c00441cd80162e9400441a79742002a0d2c95b000d068e4ac800683432474001419f9222002a0cec90d0015066e3fc800683331f3c00141978f96000a0cac7c70005064e3c0800683231df4003418b8ef6001a0c2c757000505f63aa800282f31d3400341778e96001a0bac749000d05be3a3800682cb1d1400341638e16000a0b0c7090005057e383800282bb1c14001415b8e02000a0acc6ff0005055e00386fd0009055600386fb0009054e00386f90009054600386f70009053e00386f50009050600386f3000904e600186f1000104ce00186ef0001049600186ed0001048600186eb0001047600186e90001046600186e70001045600486e10015040600486df001503ee00486dd001503de00486db001503d62bc800881e30f1400240ed87820012075c3bf0009039e1de800481cb0eec00240d787720012067c3b70009032e1c48000817f0e1c00040bd870a000205dc381000102e61bf8000816f0dd400440b5834e0012059c1a3000902c60d08004815f067c00240ad833a001204dc199000902660cb800480ff0654002407b82ca000203cc161000101de0ad800080eb05640004073817e0012038c0bd000901be05d800480db02e4002406b816e0012034c0b50009019e059800480cb02c40024063815e0012030c0ad0009017e03d800080bb01bc002404f80da0012025c06b0009011e03480048067019c002403180ca0012016c061000900ae02f8004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x137a30dc4f317fe13b20fbc317183e0c6a0facbc103ea30440fb46199796198c618865c8183079c06046178cc22f2a308c6591795183e3318bca8c1b224c5e24607911e2f12301c891178918064468bc48bff000449041fd83fa1b3a084c109177d17f63d28bbe8bf31e9c5df4379950a0de22fbc18f177a1fc21c5c001071517a60558bbd0eed16060f2816683d707ac2c045e783d220022efc1df00f904160828bbe820f041c5df410b82162efa2edc1dd005d085e10b8bc2879300141e441a983d206a20f6c1ed0c4d084e1098bc283f707ec5e045d983ea2f020f8c1f1178107e60fc8bc08bab07943e842bf857e2f12160c2c117890af615e8bc485870b0c5e245cd904e2f022e5c8291781171e0fe8b988b8b2d245e545c196962f2a2dfcb45179516f65a68bca8b732d1c5e542e58cb62f2a16bc1df0eb1002600486d884830b9416b8d89040e362c6b78d731abe09046a180e31a890b5e6b782d68b6b090c2d9c357064107ce0f98bc08b5b29a43c582b08b4f2f2c5bc885d08fd166e06f80db03a916565e181c1030e09f22bfca511912295a2becbc30302087c10d457b86c2014c093457980121ae436c457795fe322c57c45198a3233b216bc2d71aed142e285902c8aeb142c815424b84963462272c4e51a5115ce01f805d082d158e5e280a906c20aea2afc6110bfa2f522add007164e40222abcf1f089a3c822aac1df08f2137a2a5ce55113e395a2a2ce55114a395a29ec26d0ae204a2075c41501d6105a299c00503b114c6749826d1d2114ae7318e651caa395c7248c351c81147e78f89bf1e41040e5df81051806040a28ec41d17d6106228dcb0f09a50ff62a18557004e0ac21b7c0e10d820c8210cc21917850d9e1b78bca821b2efc0868beb02110b760dd832706390b6630581b10bc50b4e402880d03ad09c65c7872c84db0d9c5e1426b84ce09940ea423d87fa2f2a11dc1bb062d08e6407881103ad08de0ee870e82e705cc3f28bc0841327644ea81d6826304ac5ff8130822313ec27b8bd481d329546488a50801708dc28d8209047608fc6d7823d05b20b4c005823904d609b46c78d9104e204446a28d431b0235fc68a8d1701d21e5c5df41119a3a34c416e8d431afe044469242dd9a7e34b469e8d531ace35bc6bc42d385a6353416e82071ac50b6616e820705b2359c6bd800b1b21146e1078dd8846f37b46f5851b1bb608dc6ee451b847e36ac17c831105cf083c6eb423f85ce146c16b8d7b047e0b646b4451b9b1a0b5c6b78d7685af08fc6b28d6304e209061188d48847f08c41698d4e84630b5c28d851d047e090428c82308a3b092c68d451b89ca34aa28ccce900b633aa003ce9f000e3a8228bced9000a3b6a289cee712fe3ba2287cf9f0ae23e72286c50d1ffa2c6c7ff450d97823ff42fa8ffe8a1740a425490268a1341240fe904a85b74144004905285b30b4c6a982db09ca09ac69742d385b2142412582d28a13139469642bb85762f12282c02703ae25bc52845038306087c10c44f59786088c026837a89cf2f2c1e280271689139669280ab1a4d138e6bf8d810f761ed40ed44e19e323cb47978f1f1e423c4c6248f0889bf022403e44db88da0e4425e421597962d2c5a689ed078908465e182110132085226cc1db03ce076226bcbcb16ae212c5a544d59796275c25244d395fe323c57d44cd8ed221c2265caab19062ab2264c46908be0762263c03f08d2105a262cbc50906130e05081d888ff2f2c5a28c9316950a4623f8290858b0b145e244c18cbe2f2a258cbcb16ee2d12257c4e901ca13ba256cbc1037617b40fa44ab90562f02254cb590ce22f2a253c245048e0752252cb55169912862f285e917a9127e3d58bbe893b2fec152449b978206c45e08171043e07e224cc2cb02e20a9a24bc36b03b200f40874495848e01f2249c97112ee075a02dc05b1785034606680d103a912362c7858d03a9122e16582c289070aec160809b08eb0b340ec44658122041222ec7b70f722f5a22dcad715a62b4456a81db0f621ecc5eb44599fbe2b647f0445785422fd4152437f86b606b41bf445594fe2a145eb43e18d160f82229c9ef0f22294221bcbc50cae190c15d440d8f7a1efc5eb43b5907620fc5eb402793de0ed2012c031004a009c5e1840d086d113e4f6844e88a340bc34a9030889f259452944498f0a27bc5294447982a085a220ce091c3d0b4672a82d11cad10ee3f6843a887f1d6c1dc440594de101221ecbc30436305c1bd443b96f210e65638c85159510de1ad81308863200c216c7d90fa110ae80881ed202510a6616831687830d541e0442792c22962212cf6d09fe3dba211c46f0cb91086237865e88233d0c7aa440f9f5207ac7d54403a066100a206cbc317fe00c4012802706b604aa205cc4d0cc1102644a8bc4880f252456444058f16258452a41ef83de40f2201c1ef207510065698ad117ad0ffe5b98b6917ad0ff63318c2b0cb10fee18c8c2906290fe644c889483372f04415819b10510fbe4048afe87d319bc124865e87cf19bc32f43e59786182c1bd43e1849219921edca2f17ad07be81b81ef20710f1e433886503ad0efe4f583be878b218c43081d68787202457f43c184be0c521dfc9e903ad086e10d8bc2877b26e44dd8bd6877724cc5aa8aa6877327bc43187850eb10ede4f18a8114b5)) (q (ReplayFast.packedGroup 6 0x1d4e72a88ad1cad097649385fe84b7096c12e81d48ea3093412781d48e9f0274060474d865a06b418c474b86d6041a383cbc511321c1a3a4c35b024d1d1e7b28f788e8b3aec1ca8ebc8e870d6c3a0c1c506291cf61698afa8e73253c59289b28e6f0cb41bf47359136076a399ce331c911cb644d87730c051cae3b082d68e530c5460d831a8e4f2f2c128866f05c91c965df876d11f617f2391c5630e3a063c562471d978a1a440c685628e3703841ab81268e3327144e18bd68de71ba4379471791ca1bec46e471394c629c4200470f965a182c4d5470d963e2c14580470b925a188a384c5ed0082105215fc2bf182a0b02383c7eb0c191b1e12f86c6877b0dd445383bc8e0b2f2c34583e88e072f1416581810dc11c06492893d0bfd1bfe2b280c90a751bf61aa83208df7201c40181d68df300d423246f782da06242c046f5978a0b3405082be8d93166c364442d900610b21fccbc50fd60fe2379caaf155a24bc3f081da834b2ab40d28aa68de324a42ff46ef91ca202446e4409881231cc30146c781aa1b1a376c68b0d2a16fa375c229045e0df2374cad515ae076a373cb570b711b7631a86dc8dcb2f04111803f03e91b8e5fd84ba8dc32f141618c010589111e5e1844706f51b7e33786dd895216e236dc809161e2c0a36cc92b0c4511965df833908c91b5e1c8838a80eb01dc03a86108dab2f2c33783e90982217c5e246d38cde022425a43e987d22f2a368c21f04460df2367c58b0b1207520f8c1f1183207ca366c21f04460762365c0e10d93159429d46c786aa0cb40d683208a37202428d46c597820ce40b681f28d772f2c5aa85b887db00dc0e485da87d70fac1f681d4877b0ef445083748d73251c2ff46b792fa294212bc25702da0a7a357c08d02111a9e7e08fd486673edc7ca83328c8b3dc47c1463b9e923d8a31ccf491eb918ce7928f3a800f001c787462b9df23c3a289cef91e290c9619285128c53396c73846279cb639da312c2f11c8914c67178e448a2f38bc72542df85be387a017c02f1bf514366f08dfa89b300bc6fa42f39bc237d215cc2810a623c9a140c0070a2e3c42003c28105720bcc0038ec285030a0477d42b989b20ae431c8e8889b311a43198e7288d30bec3158e5c85f70bc43148e4685e30bc43138e3085e30b7c3128e2085bf083c17d8e0a841f00bc1788df6805f0b7c1078de2801b003c00681dd00aa0e6c017445f88d227044e3845f09b110fe0ef876f087d10c60f28865086114265c2877885f32e4439e423184620be2137c2311ae609bc2868d8685bf08c416f85091ae9142e31d850a885710ac32246a58c761912351cfdb1fd91a867ee8fea8d3f3f6c7f5469d9f7a3f3234dcfbd1f951a667c6833e8d2f3dac7bf46859ed23dfa33bcf6b1ef919c67b48f7c8cc73d0c7ab46619e363cc232fcf1d1e61197678e8f328cb70bfc782427f9cfa09fa32cce7f04fd195e7298e668ca33944733464f9ca639a2325ce271c75002e0058e168623002c70a42f99ae60b7a118c2f90462352a17ccd471ac10b6e82082da85cf4104822423f847e37fa15bc23f1bf9002e11f800b1c01090615b8de4847f192c173831105f2090411f8dac8c970adc6f44647856e379a16dd04305b507be81a81ee8a1740942854645a046142a2bad0210ae918fe80f857488573fec215463b9ff210aa28ccff70a31143e7fa851889cb3fc4272433f9f360cfa19acf990669103e7cb840f0a1e3e8a207c40f1f5d14c6786851785023bda17fcec905fd0bf676382fc85eb3b1417a45139d820bca140c0070a26145c75f82811d9d145e28b8edc8a27144c775427f9d1e09fa170ce8d05c10b5674582d4864b3a1c15c40078c720c940038e850a623a52003c0071d4518e673786339cb218ae72186299c5a189e70e86259c0e0bee6f982f1841e377a16fcd8504dd083e286820f05f60bc46d28d8305bd083e1078dd08a1b35c4284cd471ab9092e66d824a868b336412542db868a0b6c284904e85b70b6c82b4345868a1434284904c8a1b0b6c82a442b8856403c2869004885710ac80c45198a32403428690028a3310ac80b44e589ca402c286900089cb10ac80a433f867e143c7d3433f881e3eca19ac3350a1e3e9219ac40f1f610cce199850f1f410cce2078fac85ff0bfc19982811dad0cce28b8ee485ff144c77942fd85fa0bfc1408ed485ff145c77142fd8a263bc217ac2f505fa0a0476942fd8a2e3b8217ac5131ddd0bce17982f505023b4217ac5171dbd0bce2898eec84ff09fc17985311d390bce0038eaa85c30cfc17085311d350b860038ea885ab0cd416a85311d310b560038ea685730ccc15c85311d2d0ae60038ea4856f0adc17f82411b520bd215bc20f1ba909be13782fd05e60b846d3426f841e374a125c2d509ca092c15c826f056e146224ac72300862efa018c031026e013c0a48bbf082e29ac3d4448389062f121a9cbcb0d0e0d4a051c1df014612520b3c1e50382061c0b34623800225bc4a48920810b077c3b3875880fb077c042807c894b077c06180a300f912761658171093a1262216c1e50859122e2528bca88bb2f140c0848a88b72b44569845d08b518860f281bf0312059a1dcc1df077112263618afe87bf0f5c1ef829a86bb2f2c244835c8c3f0ca41c0461d89de310427844df81b2077c0528471049e) (q (ReplayFast.packedGroup 6 0x13244e383448f9f1f3c5e147d7909a1f5c40185d48db3275436c493d84a6082c46583148a1b11a428643b98eea0ee2357c6af177d24ee0f281d491f3100422d88f906e124e64be897b03ad24de5bb85bc91df0d6c47749358b0a161c0ea493190a216e2496cb551795249e7c4833480af015c2ed49258be607f2491c6e90fc22aa240acbc10e2a2052490c7db0ba9247e59282ae923b1b0446d491b8706075a48cc711046d245e2b3853a8707049408e88470705245606c80dd03a904be0968bef025d119e323869a88c7118c2338bd4922705b41a4491194d2295a487c06100ca0a8a086cbbf01160432486c96f12ea2412485cb250db51ffe7ba840f8ffe3e1420742bf804200645e28475013a0afa1dace03076a3812484c2bf178901be0368073054501a6034806f0545241e5df837118c2127a482c85b10b2075a3a7c021003e006423a874e91fb36040a18d7e91ef25cc46d44679e3e119c79048f5925617fa231cf2108c63c7a322cf1f18923c82199c645066523c64bd823891df0164094461780b22f0a172cbcb05ca313c30b48a59786071445248eb901e2be21b9c94f06e507ee5e081fb17da07e2474c13d0f6a2efa156cb25055921263c28761109222ba0dac1b503720752084c109177d238e07881d891c30a7c03582a491bf2f1471f854b1c92397a281c5031785236e52d8c6d14a11d3e1b5874e88eb0b2c23a48d988ee1be6337866481a72efc2a18bbf01a61be246bc9e113ca075a457c9e50eea0b5a2a2ce551cae15144578bd688f711ec1d2c39107960e9246ac037082914ae732852b1c7e3922469c31d180a0c52468c6e9159523165e28357059e19fc05482c08f57275c3d548c38e2a08da460c57104f11dc63b8875303b522e64eb88b794d2294a458c0d9116122d65e0832d0bb11e563ca8a509167106461d8416916302942ef48ad818603140ea457381d615cc0ec48ab8ffa3f1a454c3ad0c35229e5e081b711012296305827c91430e4c0ec488d96aa223244fcc3b09712276449879e912f1e4c3c881d6912b049c60181289127254430d4891897a2fdc25b488f830e0aea446c551012212e2445c55314a5222605484ee910f23b40b68bc0910b239c3b685fc91032f042f6887a90ff21745bc8b4e90f701040f9445782d60b2c22b4879929a17fa437cb57169d20f614d8a810f2b25d4282410b8f161e5441e810a842f2f0c10b8bef043121b60b68339053d21a63c58a6f14a5218e2a8870890bf2594378410b977e00f42a8810a90a725f44bd83c690872c44581472d8e5a075a420c36104f920fe5bb8b4e907b1e2c09b8bbe907702a4094417f82fe06dc2c04833897212f4044839103a904ae0958063024d20c63c98026905f3c247948f2b0a3e3bd4315482d96f216fa371c56d015213a226dc46d07221b8c26d482b83e602b42ec482997962de410a482792c220865378a54903f0a7c05782a290370e4c20e481988da0ea436b481797821f8c58d85ca902b2f043f18b0f0b95204e5e58b791689104e2098c4508351e9e2598c4b09691a6633784b48ab72f0c0c1821f042d0d160f481da84830d146f88bc3178237743ad82411bf23832285c55b0a15191e3d3869886673ed43d3833289cb156c272440f8f4e103a234c3450c8d0c963a2832485eb1d1417a424b868a092c2348e7685fb1d1417e465b8e8a196a15bc345056d202e1a28240805f092c1a2802e847f0d1411f4281868a1d141258280800f092c1a28745000d18961a2824b0c490bee1a2824b05f50ae612583450e8a0ae479d44d984960d1426c480184960d142348e7085bf0d1412582de841f0d14125820e840f0d14125820685e30d1412582f11c95192e005864a8d4b156c352442b8ab610aa28cc55b0a31143e2ad850e8d3b3ed434e469b9f6a1a6a19ac7a706690cfe3d38f8f067d1ffe7da8fb88ffb3ed47dd47fb8f061e1c0eb47f986ae187a019c1f3006607e23fbc1bf038607523fac18d05851fc618e8c0d063d1fbe1688e628fcf2c145858bd68fcb076c3748943159104260858be9021109764a4825c8fbf27744ef81d68fbb18140c4827c8fab2de43e8cb550b891f3e1098c2104351f3678f845f1e411f2e1e983d903a91f265e5885d16f616fa0fbc32903ed09be7a2842504dd1f1e5e28691031a0af23e2c6e908711f0e3748aac8f8307141aa831c8f730d5c063831a8f6f092c1a28df105bd1ece534878914a51ec619681bb063d1eb65408a5c8f5729945294465977e01042a884648f4b07bc31f84030f491e8e11c8af886232c34580400b868a0c443d58def0f521e8c00547ab856e002a3d4c75b1bb50d166d081731b45092e3d4824b092a0d123d4cbc1068a011412547a79f26154c7c847a5a08e0b6a3d1c241047d1d36063835b0e991e7e59f8ac48f3b07140e38afa8e6f031c39b479b96f22d3a3ccc3a10f2f13e430d478f8a8614ea396c929154d0e0e0eb87ed070501263968bc4804b009402485da8f1b18142f14781929e2b3a3bfc1c50efb0d6c1fd43a5874a0e2a3bdc0390bb51de634486648eef021c252474186aa1d0211ace03046a38123b8ce551152395a3b5cdf105e509be7a682319ec23dd2103c231040e09ba3b3c08d0d991d7e77e8f128ebb380c41c8e048eb7380c1138e048eb33f0c7e947578152049a3aace2b1c65) (ReplayFast.packedGroup 6 0x2b4e135896b0c211ae649586b895a324ac35c45198a321e923e0c2430f812b0e5868963160527ee4e889fa94f7273453d4ac182a2055451d4abf83ce1b324adcfe71fa6256c3d24abd82da07523e1c14f02a61f843e145ff925625242ff4abb8d2a1a2c2454ab9978a158c515869509151f7e432886709260f1c4a487de85d739541758e5695232a4448249198e6208e448c81d694771ba4566843912861fac0ed4a2982da1602156cb81055927063f58438800f001c31949ad9382076a400c9cd1502296231fc63f08051ede51d8a290f6d18ce4d68632849728a451d824a8cc726b43314411935a1042017ca29005d001e5148a3b000d18965148a3b0c490bee5148a3b05f5136651484d88c9728a451d880085bf28a451d82de841f28a410742079452081a220ca3b08810bc651d8a2905e1114651d864a801728ec0058e271c7907be22881ee880711442014aa5935a3cfa54eca3b1c492a5e51d8e22952726b47a04a91929223d2547cb25161a2c0c11c825c951b011441281f2951708e45814a7b92e629ea544c7ed15891cd644c8734950f29a43c58a52801b00e40064a83813a04a253ec03901bd29ee534878b0f5929e63c588dc8573151c3844281947626b451482810c661bac15c47a588a210ac3d24a7785a238fa53acbc102e207ec05982a494e712a404887a694cf05cc5544a5f9cc238ac2984a4f81220a7a526cb0f10122bea43dc9c3161e21ec5e046bb9796275c35d4a4992e62952523c67d0d1a262a313c62705a924c65e58b571261290642286ee805700ac025843c809f01c402788e28ad715ac00446eb9e121912228c451205e2e0c818445188a22f12295ce4f0a5508ae375822b02210bbe1b88c63069d0bae17782eb03b128fe0d98bc2947738641298e1a8fdf2f147208e4d0fdd28e60a48128889700fc22588b2946f22ac7eb48d592de25d40eb46398aa2235224ac6290649011624a804517810cce31c8332946b11d40ec808f054d28ce2788c0109e512fe1be846f097d1d06361874094630d5c0708728945f0d5c0dd832d018e1afc1904a2d83ae235c2ff4a2b8d16158a3a0c0e10e810b1623a82c4920f241c514cd4301c635124fece351c9227f2210c68b084127d605489f492db0d0478b496792ce25b40eb43e98d1611bc33783ab18ae0fa2483cd6f040d1886360895c8bab1b3c3104461901e175211dcac9190e2b2a0f5c32704a208ea0a3c14708c207aa24fc49f06e2241c022833d03e5289e27e809f0c39289678f84c91e41288616a8e5f1ce90d1678f83451e41287e5e0803f0bb2012c01681288a47038c2a985230561287623681d4943702cc0ec4a1988de284a50bc079057528562748c4b09d50e061938380941b28342df4a1386fa1e64277809f03b126be53489ae941f090c3f84a05896a01b425e49af8eda281216ac9af05a90c964d7832485c326bc1704659935e196213fc9af04fd0a064d78280800f26bc00342b9935e0ae23a5cbbf10561d2a506cc7b0b791a460ec837d072612ea1ccc691014213b21c5c3990715176e5928b008133026403f81f881bf037c02985da8ecf12f425c83930ecd282e333866b1315281e33581fc80cf13cc03384e88d271a1c34985c0940714fc235853a8dfb0c9c37e43899796275c1c44a019796278c2df49ff84b2121c052807c8eab398c295854b0ea90a7e2548b57053d271e78f89c71e4127f61688e5e93f72d5441f49f98aa6299438449f78116043a07ecbc506ae0b0404d82ba81f303e407e84148e9f022c3a749f586ae0aea4f9c32711c1109e540842693e30b3c1648bd493bf071c1e049dd864e2f024edc85510ae075a086cbbf026a04324e5c7ed0ba91eae4b487aa93931e4411c479b90961e6a1dbc973076d0a664b98298938b11cc2df49c38bea2c3c5e049bd8dc20b2c26249b98152159427449b78e7a2f2a4d7ce83067a3a0211fc23f1be237e24d6cf3708e63cd22dac32701c206ec2da419989522d5425c4185830a06640eb462d895218b42e0499f86fa13c24cec09106720a7c613829c931f2efc2a880410205262e112822117a91d8e3b182d6930f01a4037890f018126165808c7715f126062b28278885337742868bc11c1a383c3ad8def05e50c6606a832d08520c6245bc209116d25e65bc884b16ae2d3a4b5cb830d0e2b1237ec2430df90f6e51583da868f0a9447080b3068d257619480d5062d1f7e3ef88f492b73f9428c4959854a2fec153495786fa254a39ec9d70e7908ce070877e845708ac119837c92ab2f04193849a92a712ec5fd84bc929725ec4be83c4928b0c5c604831c8e7b2d5434d4657961e1cf2327c6570c9e395472b8e4d1c8230d471f494196ae2a9a3fec97d15f506462fc81910bf91d16194869d84a20c8234dcbcb0b7231fc2de46478c8e1a7219fc33f0d390bd619f869a85ab0b5417a42b7856e384211fc23f1c251a763fe869c85ff1ff47e442fd85fa1d1417f8f0691ff0bf4781434185fa3c0219acf8b06690cf619e8bc1068223fc5df4923829e248a49fcbcb04a620b2203c949080e31cc566488d8952223240bc5ed102d05fe0b4817e84bb257c12e47dd83821f723e8c7d117951f563ea8bca8d8f1b0436346f783561bda40ccbcb16aa2d1a1f6c3dd07d90e0e09c838288f7162423d458587aa161440c43459382)))) (q (q (ReplayFast.packedGroup 6 0x1ce223fc04f11f22f0423f8737178523e65e58b7709a91e163458aea88ff013c3c28bc3009e2efc5e081ad08fe0d545a188f88f0b2f2c5bb84d48a5f1e143c481d688ff2f0c5e08bc5168a11fc5df8737136d11fe19381ad08fe29a41938a65159511fe23f893f0a5d2d1e0af81d6968b2f045e58bc30e6e2f0c1ad8bcb178206b45a28b4291ef2a0447b4b45809e2efc5e588f896870c9c128831c967b110428b49af96ce26ba47cca8112e62472314c62505a218a219ac8f9177d08c611883348483090454b442988522a5a552cf2b15492cc65988e5e80cf019c27941499b0205246bf4b3b92d20c42445c56d11152c7e0928b1e801b0374006452186b60c820a5cd7f02961482598c54b1c812cae595832492872b544a18acc95db2bb45984b3781520d8444a441980721062599c15702a205543f24b3192e62be2597c97315f10cde1108336965b0bfc7eb42b580b60ad2595c5750c512c9e12f842093f3211c4fc49ad9e3e3c844e389ac82f305e42fe482f9bba2f045e18df10eb62c9a322caa50c8a20ba1c0c35707012ca652f82d11cbd07a60f481d8964739e41704a8f9fbe2b647f048e380822a3a033c06700bb01744714ab59c1a2a5a548c9c315fd2266222881a8cd319a4332488b890e2262211c66f084508167948aa48407010445a408586c20aaa027c0850406013c5928bc11796081451f8af912f625f41e386ba840b2f2c5e0881910ce219449c8b0115f22ad411c4203809e2f040428bc3035a26dc3fc8bc4810b08f4591804f12e62c9458089c31782010419c8af911d62f0c51f881103e607d43628205040608042ff8aed03be225c44587cb0b5a294c07485530ae2040c44a8275050e02ac3708a910109222e547888b08292c9e179844084b3095412c81d496472f04027873717852c7e3c288b68ff3031c3fc4b1d873a186a58dc4450791226605284e8847b258c11e45e7984e0af2122cbc5048a0a8e0c3856285131fac56b87e11132179a134c26905121302150c2a118220a8a58bc16d0ee12c562208e3496232424257847495db203c57682388aeb110429844e586fa130a201c4e50aea100a245c6c117962de42454b099dfe3c4a579cf29154a3d322a6c03303b1013e5df804f0a9a16b2574c03903e91dc65e08327035a07ea2a6c04f0a9a2f0c5e08bbf064e2ba2175c2eb000a1dc2565cacb14a52ba653482b11597038c1bf4a5f9c6a237e71f88df1c92297a261c4f309de0e742614a6596f2252c5aa8b4e92cf39d416a45d3888238d472440818102177a2d3c0a901f915365e18bcb009e2efc2a68a8712fa25ec1e388188a9b2f2c5df8bc1064e2ba40d6852f12e514e6493869f11563f5c7f3850f0f4914be45c80e3075d11fe5e58b79129611fa294cbcb13b60e22027cb25009e25a41884521829a2f52106c0a90af5013e4b385d30a5e148429485350a722f04027854d164a28fc57c8972809f2c942d38a65083a011c5e1804f04a62062027cbc501520d840978703024e013c10684f10dc2035c23a49678ba61b045748bc1064e14e45e181ad12ce0c7a532cbcb13862c044be897b078e1aea4b3c355136e2f123f3cc7316fe1f7a20dc41d17da106a3efcb0b0fce10045b88aca8efb036c05281268ba72f0459289730ba615344b98bc1164a28fc57c45d395f228fc5e1825d102216ee5e587df0d7515365e08bc306df0c9c128836e84bb03843be423d964a0c42096c71b177e17442e7896715e604b412e8a6512e62c94561880f112e2ae4529412d97862bcc30489670e362efc2e485bb0ba2174c2e7812d178a031411e897315e62c9436d423d97821c24020854d0ab208f219bc3370bb127e63f68920847b2f040fa86c51612262c1a8867904790fb604f812e825b1c6c5df85bb0ba214745e1897315e6259c592868b025a174459282b90db62f02096c0a906c21b6c5e0870913f20ce42918a5b093604b2062c053018a0fb23e9c80910851cbe3e987e908c10be617c872e8f372d6c3cd4b0996aa21fa583c4810a8e035429d4b0581522252096c571150204b41b5804f01ae13aa319c62b0c652bce4b3871b177e174c2e78af317860d6a579c25111a52bc624085470d952bbe0b281da951f151c20a496790321c6c5df8aef17822f2c57885d10ba62c94433886515e62f2c5778af110ca219c38d8bbf1782174415c8967151d2bce4fc893914a6232444b8b03156b0ce45e5887b16aa16f447a892b156a299a578caf104a61f541218bc495e32f0438d8bbf065a174c2e7894495df2bbc5e58af117962c94433886512721b6a578cb550b712bbe5778243127e2f12577c71b177e174c19485cf12891c6e38d878b0e36038c2e7877f17852bb624985fe8e3729a438d4aeb8e06131204ec09d03b12ba6121893f17892b8e49c88b893eb27d45e247199e3e1c647904ab98902151c37f471b95c62ae438d8ae916f2090c5e24ab993ae0ac238dc71b1785210e4b188428e372b8c4eb8ae316aa173c2b28ae710fe2f1455c80a9041a1c6a574c25308fe0942573c0e10e850d2e1a5832306392b9642d876295c72f2c571825088ab115452c4ae3979617242e7866f05c92b066398ac082f305e41b8431784a6217418b832695c308340934483895e120a56eca690bf91ae624986b88ec71dd43b14adb84722b0a1b7c35b06dd) (q (ReplayFast.packedGroup 6 0x2f14054890890df21444374ba585962e92601cbc303b21b3404d821697c3023c5f082a09143154c1be889f097a023c4504bff978606c4302879909ea2ff65e186cd03b2060c10b4bfb831a0d8416349418fc625025fcc09906f92fde0eb80270c452fd64eb85ac80d701ac5f04109811a04222eac6d10ba92fbe10f8bee97e3009c4bc4bef8302086241fcb5713c620fa5f6c90306f12fae5df83390076040a25fc393097d2ede5db8bca8b2b2f0c30580590b292fa634586e280db2f2c34386cf0c310186036806109dd018e038806309dd015e0ea839b0fee015a5d5cbc3035a2eaa44fc89f096d2f86039889f17c11dae2348bc31be237e43b547559c661fbc7278754904325a44104be7803e006404f837d09dd2f965df876d14d20dc25f1ca8112e6253c4d54be180e601ac25b4bdf88da0ea430d4bdd89fa027c09a80c097b7241c2348df9156a38d417881b904950cde19b8bc08f4b3f9c28787a497b32c3c57d4bd3978a060416582bd06a90fb609a83ec8c9739043254bd18496152c31348a391460ef2378c9490de12f3e5e580270b7108d604485de845b380c7028bc3046a08b25e6c0ab024d158e5e281810ac520b65e5885d10592f265bc8a2b178a02a42574bc790ba16fa5decbcb13c612c2364c46b0d912eee5e58b7714012ee61698b0283ef094c0fb4a7789de15c44d5498f97961afc39347b98652090c3dc4441977e024419c898e8497241c2348df9156a0bcc22085171c560bec1258a770c4d2ede34483aa976b0f1c3764bb384922f12176c26d05d92ec61e385b89693275c5a44baf882219c233dc24912110b3e5e282490cf60b3c160436586ca00225d6c18103b12eae4c582188b2b0d842ca4ba9831e2b125d3cbcb10a20e22553c9390db5261e23a898703b10eee58c87d907751a5e1b08bc4845b08b40ec4539961e2a9a270cefd09c23c6452f865d1eca198c34b8538816302c414e456186c20e5a0e4c1c90ac10bb60c7827c85d30bb417481d8974b060416346f784aa1bda3b5c76b17471ea455a4b9780b20d845cb4ba1934e268c5c746018c02181c63e8bc4930f022c4c34b9f92e6242a5cec0ed08e92e6e3418bd48ad71a0c2b54b99978a1a240c682ba8feb2f1434487f48f0b1e145e242d98bda0b623b5c50d0ed628ba117c6bf018e08ba5cbc56d160915860e081d48a77158429d422f838a0d6c3a24229845208bc0ec4b9592c62a2e5868a8a9727397c1704b9193862c025c7cacd18e62b2217cc2f905690b8e17181a8917b22f457c4b8d919e2be25c5c9d513b22e2611c8b2e881310245e24b878e3e17e25c2cbcb10ba2de42e04b8393f224e457c4b7f924e191a5becf2d0cc52dd654089aa96e712542a5878696df1e1c3128b6e8a3f147c77a4b6f8a9612525b6c21f03f524f6070835b1279080e1018bc096d72f0419c888084cf099c06c872895730f5c55c441987a210622e2c85d0b890b6e1938751128907be0f782da96d3239c53c4b6580b61c3a5b0c26b153921ae5e2884510d610225afc48116bd236612488d88297052c6c04b5f8aca2ca254ec0c715392d76237872689170d542454b5b805215ea18cc1bb06312d6647f8f16894b098c2524b4b836e28a242fc85f03ad2d265aa887e881b36042068d7e968b19bc23783e096531a2c44441eb837607ac6048b42963f12a45aa82e4825b09441f3404f825a013a151cbc50d16098415142b987ae0ae258bc0e302192bc6422873510e116ce19385b295832b04599448386c202a42b284828b6724542d9452184a20c9c48a852087cf11bc1f34aed8b5216743084ae5879a245a568c00d08f609aa54ec32d035a148254bc20705e52a4e7968a5e951b06b45a1436f835a0dba28bce2b1c66145c59449199ece3de2097c0a9025d166e2cd857a8f0f38ac17d849514ee192a35cc80f0d7208e23c1c78315c91d9e5bd8b4e8e5f1e1c08c89188bab15443b3401384ca004c2ea465b82322c7a32cc84d0e5d1886128862085fb196417e427f84fe0bf2173c6590cb507be0f782e68cc72a4c3314a7d95263d4a52fca931ea10ade15b8a9c847f08fc54e42e19cf60b82517ce0f152d28ae5c18695178926f64de8bc493ff1b04578442388462f2a3b1c9d30ec51f4e59287d2939f273c568492394562f1242cc25f145d211e2fa8a8c87d30fa45e5442188422f2a2dac6c30b691fa60a989228e7b1cf45e542ef85de2efa3eec0c313fd05fe2c3817e8c531f745e142d590b21fb421641b985aa297a0c2c163030900360dc800c864b18a4192425d8fb6211a11dcad70fd208ea027c04f164a25a4188404f809e0974592879115d9238e1ec8a7c8147022405142ad8fda0ab2027cbc3162e2f04027825d0532010459288e312fe2c044e18b310f96077c57648e3962e2f040278299164a238c4e1897316012cc65e081ab0d892b865e2836101522b845154b1784ba013c53d8bbe8103025c04046fd835a1bf20d7c1af03560752325c64b06492b2e5e2868b058129f60d78a7c9507023c060453988ce3de429c4a6582862a0a507c97315f10b0e15d8065058527f658b8bc09267397c31342d5966227f2125c24b05a922164428bbe908f2c344998aa688ff2f143f688470c0d097623f8bc1178606b412e835509170c9c507425d978a2f0c5e081ad08fe122c12e48f99502) (ReplayFast.packedGroup 6 0x1e320f6c5fb0c122f5206bc0d703d90ede5158b7917922f9c605438f96f217021bcc5ed008203aa135c4a90c6217020d2c7e3161e06920cfc9c31605056e39882368173278c54089750172056c52e41638a6a1f320adc0b902b625d40cf81e107be154c4a78a81164a2c0c2f7816306f107865928af8833f047405c8119107a154c0ad8975129e2a044f181dd02be0e3c1358a81129e047405c8119107a057c4ba8b7713c61b0c592880d13562f045e182d9033e0782135cc0f0bb62c945e089c3178626ac4da844d083a0e440f0825304d612c21c7c3cd06e50aee2f382ba86f326ac4da8237089a206a1bac121023207de59287a283c3038451f8121023208e416989dd075d067e129865482c702e408e8119107a0f7c361805b1786058c36541938b4a09f20b1c0e10a4a13743a440b982b625d43c4815d02c602e42a98192833b2ddc5188c7b0b7d066e1948751063d064e5df894f15022c945f18af9160626d41e7844d0bde307420b40b98f261e245df816302ba038c0ad8975129e2a044f181dd0c420edc1eb85470d862c945f18b03136a245c22685ef0a3a02e43a88ae71785056e59289e3150207dc2bb8c4b188e31245df80c712ea253c5bb81dd0232047435b883d14b605740ad855314da29844da89ab137e260c0c981c51785064e5e1835b0e1e016409883bd033a0de4108836b07b6064c063856d13a5064e51186070ada0e740c9844306ea0f8c3a8819a833b0d6c02c83bd177e0e3c5df894f018e0d6c02c8b7713c60bb41bd819f0c1a26ec5df837510721ec40ce84ab012207823d8cbd715be2b3a306cbc10f621cdc1298bbc83370c7c3d8833d03350f6e129832911990ef60c788a4871f2f140638b7706520ebc129860d071e1dcc1de419f93762f14540877307b6067c451819d0c0e12ac129832d11990f6e3b983db14451ade4f18a8103ee058c35b45778d6e2c942bb4c4b83ee2a044f18b251896278c0fb8c49177e311c3dc4c4b8d6e15de0b18576989329bc3c484268f1f103c2128f748e9b11ac3c741f7988e278c54081f70c4225d452e878902c62efc59286c310862f043a68bc28c4325d45928a5d02c62be20fbc975129e2a046248bc3188e1b0c5378bbf01aa2ddc4f181c503ee18842df4c498bb62c944c18af902be26d232ac6550b7d311e090811917292a0e0508a82919b038c466831e939f131404c89bc8f731ee461187f892e325c44e7410994a2236c52d80e30aa60422094c4a9169d018e34580a906c212bc094806303b12ece515868715891a76193869c8f0b2ecc3c24109977e0dac08481d8988b1d841774c43808a0d3a620c68b0dda30fe0138bca973719e45cd4c3d8d16130a612cbcb077e12c23c6c1b10f192f6e39088ed0f5d280e2b28a02856f0adc701823f101637746ed8c251c090ace02282b28907120c5e24b1196222f12028c051178514860d685208b67090c2d942df85be2f6a603c2df180d1d9e4f18766960f1b04583472f82421cba5f7c9e308e62f9a5e4cb771791228e0e988a28ac315845e14b9197de2f0a16cc3cf05b12c5e2f68b90825b04b45e543e787ce2f2a548c78b162d18462f68a9088172f2c205861097bb2f2c2e08c970b712d365a68bca894b11f42524bcd811a2f724e9c26d17991e0e4e987828027003c0094c39811e227a518c93717951b1600e8019045914d6011801f045914b65e284a70589083602086c4824f049c29a852d0e0904be1c984f912a5049e1eb820d0a6a04bc29b8527079a08341eb852d12fe049a097ca31181e2f02093c12714561a2c59285db11d6283c4088027176a16f454f8622824f2f0c1b080a9024e016c0978c39164a2f8c03184af174a0762106c5270a6e30f41068bc2987b0f4c2534c3986c22602561cb25158530de2548b57012221b25cacb2517292ed60138bb4819f13e44a980cf09e119fe347867f131526060548980986b2f2c5bc84e683e307c45e04bc796ae1bca50bc11112a501ee03d8a1697632f1c5e54a1b97622f2a447c219005a286a1c6cbc506aa223a1c5c38d071514667f2901b0a310c6636183189867024427484b492b73efc4ad4b47832e2d1a0d4c2cb043e06a2468c18f11a1256e7e1895a985f21445ab85c09037011420b40f18726206c0788952975b01bc24b495b9f9e11644ad46ab872212d20f1cbc306b613d20f0c1e303c204120fec6ab03f91abe09a86ae916717b44594051888e08640288bac985b2c944c2402d843200b413e4c2b964a283a614c2ed0e3f3064109437191ce17e41b8871f0ed21ba2610c4fd0971307e0c7827c8933094c42e885109322f1260ecb0f00822f023a1c0e30f161192162c2c517891a565e589e30f91171613589150e8512ee23989d712a5129604384a489672f2c25d84b308e612a42e28bc505761a545a645c597962de42e2403d8aa200f43484c1b8fc62d5c5564c17811e0a82609c9e511ed304623683910975303e5928973130913a6254866f0b811276121832709390d4600b801106a21a2c2744b5f8ae2159452a40e581c215942408bc506ae26e45af80a904f20394605c0fd03b13026128866f103d107e494887881df154c20e841f14de03bc5df44ed92a2253c27645179796212c5bc8376837306e428b4c0797b6259a43bc571150213ba438c0ab06d221c443b8908980b))) (q (ReplayFast.packedGroup 6 0x2c0a047cb9f011d12b62468b4488a711bc337889e811f0c04183830b061e2f0c09280e101c6031c5df81b9122202cc642894908a6135c52489730aa62944239830f06160c1c04784db0959135e01f8bc10da2311c1be8b7909ae1272256c187122900fe5e08223007e12b2229cb8912e6114a488cbc1178602cc4a8835d061e0c1c180868b08de186c09184f90da213f42be81d9007e12b448885d8989708e44ad4c499196219c432895a988f2f042f684ad013200fc1be497d87221c22092c125018e2efa092c12512fa2f2c06e80d9091a263a5e8c17b04352ac653489838eda1eba4bec46f179504965e5846f024a2c945e58bc3061e038c07081770b4a25cc52a896b8cde2aac53688a0824b2c9407180e112fa049409c8b889223270c2d246e189d222822a6c54d0133298404c86e08ed737c45e18bc11bba260a393c85d0b81167625480910969064e2ce819285e307641c983c88247047c0918a148373275c48840b38e4e0d747ac8fbf06260c2c07180b3179635bc06380e101ba03645df8d59091a1b3c0dc818f164a2ecc09641b990423bd41038469047e002c7e78fef1f0240745e5845915622f0c6f8876b164a38e40bb8b8f0c9e2f046ee882f15ae2b543ad8e3509c60bc429581b905ce0b841a0812d0d1625ac71f87ed0c4a25f45e884e092fb03a4534897d0412295a558cbc50d1627d2545c6e9171d1696592897316010f0e4b4831082ef2c3c1e140b3818e25cc5df85a516f202cc5588a2b0e4e05dc36d8bc1178a2f0c1ae830f06160c1c071883901c203644fa856d1042294403c847300522c5c447417781c205dc5e1488f889613922d2cbc30e4e0c3c1838b2512e6223c2ce85a504fa016c02c89aa911f2c945628973164a2f0c18380e301c2294422989ed047205dc30b8af887df2c3c1f7408f8db62f040978aab162e1b941be81d90fea023c0cc8b848b4325a4545406186fa0764030889e816703842d08bc30e4e0c3c185830702ee2c945648acf0b3a168c2d2859116f2086401687f50dc202cc4478c2186fa0e4c58d4bf3825e2baa2d0c5a1164a063c5e1830f06160c1c070817713ea063c5e18b8f00b229e22d0c727145616845668b2497332de44fa4b5d92fe0f3c57c47278e4e2f0a37cc6870df128f65e5868708151c9e39380e101c62d745cc8bf30e4e2d7418982d9184228f44f789ed04720782610c0e101c629444b94bf397822e7a5ccca5714aa11cc4f7897f0dae24e40f289148ffb16e443f87fc96bb0c4c533cb5d1795221e44381fa8daf0e8c36b4a3594561a2c2e048398302087c303472781c21c9a3fac6e1059a2f12393c31301c625cc528872702ef25cc22980e314a227b411c847301d22954187830b060e0c045cf8b25178226ac4d9861102ee12ec5928b9f178218442a9885116ae2aac09786e5114219bc2748b85107112ee2a98473155604bc37288a106fa0764254866f0976079c5c283950dd22f145338a348e4f11cc393435d86ba031c5df4183978a063401687f5173201940c14bd7807e088c2ec4a61815e02cc0fc452580b62c941cb8af886bb1494070830b0626298447b8bc513c60d720cec19d17950bbe47382ee93cf278c4f3872694f32f5c5e1442794de109a500c8ed14f1172e2e58bc08c2f185c1de45258a4a03840638bbf13c623da292cbf306160c4c5308525140211bc3934c1f82ee26ca53cc80914f1302e424823916d12fce5308313061621745e5866f05c92b1e3f58ad7158d2f9e5e18bdd80b22f0c0c48bd78c2a09f2390cbc10e4217325bdcbcb0d12102a5b5c67512492b7e470888f054929865308adf179603844f188f695bf2b7c4f089e50472036406e848d128d2b7e53080e111ed23be487806911dd2aae011801f178205c43668770818308e44a3406f80de023c03580c094db270c58786e494c3031c5df4a39812219bc35548f3961623cc5388b530b8d283e5e58867177927e65578c711555277652a8c9514a5274e46b88f6939f18941688626937f203c4fc49bb8afa0762255cc1f12410e1e2558bca85970b2c1c349838eb6092a4adc49303c1251e5928a0e8c5b28ac3164917911e1b8245dc97303c102fe14386e0805302fc01481d4916b0df444f48a597860df4016804d0c1208ac3e742ef8ed20bba434c04d14710d1e013886881df0c2c07183011176214412b8347012a03bc2fe40ad815a01fc3034823808a208c0f948a3890a27122e5c7210b9520e651589ce90371c5402281f2903325f411b47fd968a2f12349c69314251ec62f683cf08951e8e0468c208ef70764366803b11691cc62ea85d886630cc4190470f978a061c49146b7872a1ba45544655978217b410f81f48c433f5c4ad460f93ae2062270cf45084a1382306cbc30da2181a106c20d178107ae35f81ea837b06f41ee877a8c0f2f0c10c8bf3043517be4048afa8ad715ac2f3c97b160115ae1698afe8abf27b44f7802705a61ff2294c9e3033904564bd897d0a51040608a81010abe15aa105c20b10122f0c1aa831e8bbf075c4a38a2c86cf094c428836684072f040d682028af32c944a14183911e060c0ec4577978206c45b5452594562dec205451d8122302226ec68708de1e62258c46f0b7112ae5ab8bdc812f020c04b85de883b262c0fc43e389522ce430743df8ade15e21edc5ed06da) (q (ReplayFast.packedGroup 6 0x160c35f842887cb01641f244918362008c00f801b0c0a2ff20adc71102b5123e2c78a28888b2efc3c58884885309441c744198d862572205c3c50b7d0fbe06c80a2874b28ac5bb840a874736046bf88fd11d20d121c7c46f0df10c7638f827c861f160c5bd43079fae1e92152cfcf0d3e188214fc9730bb5095e2a88a388467009c409403b826e00ec08741f98ea201f2077c1ad075d03063618232817704d44fb40ad808217b42a383d701d5028623984fd09e102663aa8b2280f32efc3c584ba80ef048408c80c080e729bc22440658ae22252028c4a90cde2e12014cbc300520c4c02882d917822e7a028c0290626299c028830b01c603840328b1f13ae22e442987fc80cb2e7c07080290626299c0398bc3061e0c04047830701c601e44d3899b074a0dd462488eb00ca009c1be80dd01b2294c29187fd0dbe136c54a88a103aa2e842cc824480cb2f0c5368b251601017e1be8c3903b101460638bbe80532f0c5cf8ddd101608fc0058d6f040e10a471c864f00522f2c06e80d9091a3fbc1898bc100be0d740708f81018e35645df8ef50eb6014480e807308b23f3c7df8f59011e37c44178e350a560b9c03280291796037406c848d01c2031c5df808f0131019603282e1068213844d3899b14fe2e842d28a8515821c3456b8b0b09c6151403b86268133269c5c585ac80f32f040568b6c80ef2f2c23786250e0a38fa032ce35179611bc38288de80bf00a45e5823d0b1a163c48a405180522f2c237831300521c145e2402d978a028403282c0805300b40148b25061e0c1c028805f07de182c5e1405f978a2f0441c8bc280a3128c047830f0602014402f8029164a0fbc3058bc280bf2f043d88bc304e617d41d2405186ba01dc251802d00522c94039808f06160c0418380510b920fba028c571164a2f0421980510b6e17d41d2405186fa01445158599074501465e2837d01960e3c44784c500be11cc44c8445072616e4248841900a20a7a03bc4a3063a00b45e28b25011e15c41ae830f06160c04183885111960f1c5ae81dd09ca2f04308809900f201dc515844b054a223c26280cb00be22640ea8491091e095a03cc09917822f143208653111d01de1ae808f061e01cc2518b2511962d742728bc10c2200b418383010616026405d8bbf063a0f1c0ee8bc50ae2112c1be80cb0746017c23981d5169a01e403b84a90fea07e440d80ef072615321d1cbc5098628cc6008951073a2ea416240cb8746032c51940bb9782010410680d10176154420a44e5964a21944338aa6894700a459285c916750e3e3298c3c863b00a459285c907de2f040168bc5011e15c41ae830f06020c1c2f3897b13862be45e1883904e6232c0908133027231042728653179e2a7c5fb427397ae2f02016c029164a023c016807316f20c041878313060e0c741ae8b49016600a4592808f0ae2190431a8bc30c160fbc5e08273031e181c3068223043e13cc1ce864284e72b144d1402d905a27bc52189ed005a182c5e1402d84722be2014c0d9005202f448a8029073a0c3c1858301060e0c4c03c84a3005a163c139831d071d00b6251807906ba00a41ce830f0616023c18385711786181c0168273170a21fc5a486410c6a290c3218a4d043e2f02251c07700f200a41ce830f06160c0418384a916ae2b7a153ca2b173109ce3fa891680a301dc0ea402986020c3c189830700520c741538641145601cc04785bf13de27b44d189a71712185c5624029854e0d74047830f06160c1c2518bc5180215c403c89150052032c1398a3309fa2f145e1805100b21c0c02e84428947128c02c8bc289470c3c183827c854f01cc1ae830f0616023c18384a316f2048c13e818f054d128e5e289f50dc601e40658914854f268c4d38ac4854b2f1427c837d137a11d403f82a509460a9a1d2c99b0bb501ce32f80730c2a2f0a039c07308da0e921a9c01700222f2c2c483528cbf0c3c1838bc317ba24522f9c94d14590cbe19786a90be6281a23ec47d0da5162e2c586f68cbb197432f86eb1e2d24be3438a1886a315b405483a306a10bce48382f281ff03fc0984911890226e2420cbc3031a2102451c92f15aa27e2213c8d7084d07a647e814903d2138a370cdf915691b7608888908b4f169c5e2464388de018231cc1270dfd18761ee86388b3f2d5c51a45999456190c4e2401d8046007461044d78376038418b85b5178912ee56e8bbe863b094c42e831c874328244d742eb94d220020f1ce4d1cc506860a482ea823f277452b89e5127101b65e5846f00d901ce06e80d9126a1b3c5e5835d06020c1c185830f011e2f0c4b98a4d17821c7442e85710a06078c0398473019624c436e891500ee01e456f827d07420682039c37d1426187408f84ba80cb019403984ee897716642cf827c83432f0c091804d023e28ac2cc89c50a06267a092cb5514e502ce23789c4811f0684047880f128d023e0478bc503420b545e081e5018e2efc092885d16f22f0c05980e3060232144078611007e2554070891517ea228c3708a488343038409280c7177e02cc4a48c85011e2f140d08b57169221745bc8bc3061e0c2c071830109762ce44b98a508977139c2df811912ea29545cf82390e5e067c25d41a1811e2f140928b4910ba2de45e180b3061e038c5a785c1034211cc4f78c8511aa29545cf823912d6) (ReplayFast.packedGroup 6 0x16c62d585b10639208e50588b490432f0c0d686d108791316515845d0989206e4f183c082c714c424a8ef50c66058c140480b88ee14fc57247fd978a39041688b2a8feb04f455847ef8aae2a4a3e3ce490df30b445104699929216622fec0910d3112de25e8891096e2efc04a855311ce17f2378cb2517c512be2b88a81015212ba116c8fd04591aa64738c448a4f25fc2b8852714a118d609a8e2b0ea918ae77e86f089e3239c4c144eb89d6313c278455583ae08e44e543318d520cc2291c6c10629144e1798575092a3c2431983a3050103965e2825f01ca0d5c2b2802c8a0f02942aa43c194de18aa12cceff0a2504ce090813302722fdc1e08bc5004e2f0c12c80c110fe2a6c5928429080d0f0612c86bf0d1623642c7850684b32f0c35f8121026604e40138bf712de0e5437c87c7038a0f0407186350db220f452885230ae209623e3c1390242009c027896f14a215c437c8bc3026620f4158855317ee0e5431a86d904b311bc59484f709f61afc1b0868b001202a45a2824908fa2e94246825906fa014c02386c9028a128237cc121026604e45fb8027178a10a437c887f15362c9420346f98db210a412881390242009c5e289490d7e2f0c0e28b7902662fdc1ca80010efe0d6c4a28915065605ac592846f0a462b144a9818f11491b9e147845284b319242c78001024204e401386d90e160f741eb836d1786171412c82b10aa611f205ac471143902c605a80b08d1f185410843df8dce2f2a040c0d9049e020218dc31f18460c6a162c68f07bd02765e2809d0589072e0e58bc28dd72f040d885ed0dc9180e464886710ca256a300ca970ae90b361668c1685572a4c37c86eb1e2509e6054827880ab0154155432192661d7a11ac1bb064e0c82053c0a708e208d2176c60305da18022e5cbc11632172a3dbcbc501521c7461387c68f630c745e0450d8a1a28bc6f882f2862b03841ad8314863b0c745e147ad89522d5c26047a594561a24566440b96f2102a3cdc2d103a108465e1805906b608423c8c3bf14611dee55a87a9040d1cbe2ba87a90a611b261b0883a891706b42454507824e000429f86c88a031b34280850713150f261c984bb07911c7e34383ad11151c4636b87ee8aff0bcc2ba4451841216b2154c0590551074e35e808483a338fc2ba41cf8ae215942bf41cd83a2073c0e681d307fe21ba103c207145e37c454b409988a2026206fc6d30dae193c3f780de8e1f11bc4b543b796ee0eda017c627005d1be67978a5e8def3cbc53e46639e5e198a32ec8ff1e310d061a0865c8de30d0478c42e19cc20b8236ece6112cd0ade15b8e3880170adc005423f847e38da36bc23f1c711b4e11f800a8a631edc29846af8f6e38d2286c9070a1911a64838468840f081c286437186e22efa2efc8451815060e0c18bc2867b06b43bd42df85be273a080c8ed067903de07b8100838323542ef416b838205aa050c9e3014119e64eb879a87cb0f945e1448f836e123a26bc6c309ad19a65928afe8cbf24dc5e5408588d60212165c2cb178905ce0b988228ca730bc5e5459d96aa1672177c2ef177d192e3578bbe8c8b1e2c41043df86be0f7a321c2531199183e3078bca8a5314a45e546419456301231cc8611395047608e872e8147036c0514491941a2f2a1cec49117850cbe2a7832e803b0e7400e463592be1bc220fc96513c2107a315c9610f590d1e35e8ab884ff0f5c50141c392d20d1a04cc64f0131037e591827e8133026413f4037806e070c1ec80de8c4f081c23441e3978a390416881e2826b2f1471f854b03c5023609a808d021d188623686d68c2f0dac087461190ca2b8a306c93916050cf619e81ab110d14ce592831087c319e433442fb85f60f8223cca6f0f162772051c4790145121e5e1826d031e30a2216c0910cde10b2230ca990f0110de0488c370a760752216c25510d90f865b9864a86870244436404f84b2013c44b82d50e862f02131c8fd029214cc2714259964a04cc09c893904b226143a18bc084b309643c58bbe84b3098c5e180c50aa211bc3ee8091147209640e481d50216114c0b5837c8013182400442639692013e0278bc2810b150c31c404f809e02141318bc50e1e1e2c5df84a5018a0752131cbc5002a004424283e0810b09245e2404f97862c945e2868b009e1e444b981f712920924391404f809e1e2c5df407d80b20212027c74317822f0c3ee8b79009e28ac1228897000207540628c0e809f01f4216804f02e615dc5e1407d901e30aa027cb79178a02a4071804f04c6121c03e404f96f22f145e1842d178206c41b086bf03ca02a459f8b41166a1834230818f156e17b41b68041124610dc55485e3066e18dc1ca86090bf6013c1a186dc8c1b2f0c062848c885b2d0459a842d0fb22adc5878aac8c0f11ac097417b978618540c684e506c2016438f416b82d605ec2c7858084df3d64137430f861e2f2a2fac0c70efd16de5ab8bc703b632043f44599983e26aa2c4c645040913f616684fd150515664b089ed0de10f8635f848d0cde0f8210bcbc3131606c410b454d81c61e2c18a4541840a2a94375862a868715641a189248a77154435544e59786016430a884089c32f2c337806c80af075401c8056898724a40eb44bb8a2a14444c541fd8cea0cec2a081fc894700a429d42199786086c5b282188853))))) (q (q (q (ReplayFast.packedGroup 6 0x1984208867108ce0c1c4938f791eca2a4c4b68b930a7a3922031c0a9178206b41aa875700c60c0450f45378f1626a4524855308de25cc59283ab0a6e2f040d68b17105d15a659284aa860f3f3c183453d97821d6c6ee82f316290c1e7df845917e222ac34f901d060d14de278878b0dde213c49c8b0f0bdd13c6426880f16d10eae0048845075621445e2825307d1133672486f88757002445f884f109a124c1d544c3901e309225ec4cd03b50e9e10286f686e31e2c40d42ef961a228c47383a70bf20bbc354837102b2076c4fc8659098511e64b48478895723dc60989e11711121e3128932888b2d5c3b343658d0215a41b2440196b21fba155cefd05550ffe2d485af04f90f8e58a87c687b32c5459e417782de05da1e0c17502ca17321acc80f0f060d6435c43ab964a2be21cfcbc10fc60e7a1cbc0a90afa21a4031437b836606c40f042f9887a088c49742b382b20f8a155c65d055509ee10f8bd084e302d4519426d905a07943ab8bc484bb29c4531871307fe2c4c55641e58ae2159446d400980122f045cf413d827a2f020d3c8fd03b105161eb853f0d95050e46b83c0827b1f8c2e54031978a02a4345867a801300c44b4800880f31a1c5ff400980122e9c0188079047903ce59288ea80f30024534878b16be06b4018826d00b617b403c88e30efa1af41eb848d0bc61c6a03cc78b0eda239c09e8159116e2d9c12e40318062002423786ba806325cc47380090eda016c136803101e601e40ac878b14d2051415a873b04e20acc4854031801225cc35d81430f160024534814504da016c5af803104f60f641e9877d0a6e075409881e502c205640d382b504121cec52e8271134a0acc40e8afc84f7050c3c5800914d20514136805b0cb62a1c4ea823915f6069c222816110d900c601886cb0d8100c60048a690f16050c5af81ad11ce1db4136805b0cb62a1c4ee89d504722bec4e18031178a2c945c141a782b2209417c416194d21e2c47387f5088905160b7816509e1050e4b98009174e050c1eb86bd0d95050e0048ba714d21e2c5af85ed11ce1db407f805b117203a44ee81450446087c0318bc5028615cc1ea83dd134226942e885dd0bae121c5694145801206c459285ed11ce1db407f86db03e9050e136809f112a14f40a18be481ff01040228078806315f403180310d910026004846f08e624c2041c0a916b50026041853f12e60024041854f0a920dec3688221044a087c11185530f16016c4ee8a550ae2069c0b080ff17962e6c0318893178a2c944808a7f171e2c04585840081ff1e2c52a8397134900263c580830aa60dec2a4854f01fe25cc110822517962e6c10f822304da29542b880090d62315c50588b504f60eaa004c221044a2f2c5cd821f0446002450588b504f6130207fc97301fe2f140a243e382ca0be20b0c21f0446291c50941458106154c3c58a5314aa153c61d854906f61b44110821f044626944d081610c0a07b45bc814502b212dc333865282c31e2c2a98a55134226945af89dd00b6121c5ab869316f22b120a2cb791512009a07fc0ff0b9e1e2c041855306f61b442a4854f0cfe05140b080ff0d7e09b460c805b1262009c57b84aa828b277452a8571111103fe1bd80830a92153c33f805b044a087c2a9878b12e609b452a857100120512079c0f301fd0e9e0b78b8686f7020c2a9826d00b614fc2a881ad087a086c592818f07c6016c13683a7035a173c1bd43e38f16239c5248b33053e069c4d08a7f16162b2422d8ad7066a17e43b48aee87b726344c88a54874f0f6c136805b03621f3c1bd843d031e0e9a1edcb25165e231a1d3c0830a7e154c3c58a49164a1e2c04185530a7e153c0d886090bf60e9c1ed8bc5120624041588bcb11ce268453f8bb30b921f7c1f185c708022b221edcbcb04da016c2be868b12e605121d3c0830a9e14fc2a9878b16ae0d3c28b8bc50f1609b402d857d0b3e25cc0a2434f85620d3c4ca879e828b2954054853d10ee0df40a28110872f294c57c88eb02be009a1a7ca5514a626843cf417782ca0d3a041c083164a0e5c33781770da2087c11184bd0726017a1cbcbcb126227b44f78b888107020c5e5866f02ee0e5c1c98223043e017a1cbc1770da2254a041c1770da2205c0b2815916ae020c2dc80270fb6254c1c98abf0d6d020e40b815902ee1b445ab816500b6020c1cb8b2507b60e541c987e90d9a079c37481db0d6e1f945578ac10fb617dc4c483a70fe50f6e3688952874f09c41594397904a254c1ca894081071afc60c821f044609b43148605072e160c5e283db0ece13745fe892f010615742b7882282ef205c02283a7035a2c940bb829f138607d21d3c817008a0564136805b036217b43e7818f074e2f2c49880270fae07d21d3c3a71072263a1d3c26d00b606c43e7818f0bda205c022815902660e9c40e81f4874f17b40d88b57074d0be617c82b2874f1e2c4738921004e075c437887f0ec21cac5158bc503ea097c3f18870827b29bc3c5826d00b60e9c3d7813d10db031c098483b843e088c41d806290a71c4c2fc484184e62fe241ec24907d1205e40b88c6907715bc2ae8a0a9073163c2c68c570a41205e45d826d173e20e45cf81ad11ce205c417483997962d5c28b8653145616de5e286eb04862fca0abc14f02a6055c2db482f8dca04bc555866f00bd) (ReplayFast.packedGroup 6 0x13c05481a3039a05445e08b25162e1b920a8c37d01522d5c4288a3502a22f4a0e6c4ed14ed072e02c86150a060be20d1c473096106565e28151937e01dc0cb402b809a00ac098412b9dfe3c4c2c440078a3e001a094cbc100821cc2027c195009e2144095800911ce04a40a84195901222ea0a8c4f1004d04ae2208bc0809f013c40488ba809f016c027856502562efc59b8bc516f221ba095c56500b603840a88bc5105a0124360404f825600dc5df805b12f22f1459b857112e62944027893082572f0402d897302ca04ac024835b105a09b4185871c825721440d6805b12e60d6c18981e5025610f436684dd16ae16e20c9c023004228920a7c141029e26b200dc019003628920c5ca930a3e0aaa0becbcb10a20e1a0bbcbcb16f2194a0bacba30a1905be7a28425066505962208b9f178105863f5878082bb26344c98af8827b2c942d04135978a21143b9889b05d904a60af815d11b903d646b88f680eb2f046ed875d0c0101960138a5280930eac2788049006e1e2c02d8075075613c4024846f006e1a1c02d818d04be0194428884f06ce05d41878aed127216442d1866b0cce29345e081ad0ab60c742238363044608ac4c584f3073203d41784075978a21145208b691782057c0e38bf100ea0d6c0c940758d0e11bc51e8305104216c430d401380ea004a032c3ab04be0124237803700b628045b483551782071c0c9843d10761de2024c12900ca2f1442283ab170201240b7884509e22da442485df02be23c44a685f302c22c9454086991366068c0ed412980ca11dc01b86890252214436a412988ee097c1aa8037031a1a241d5805b09e228045b48bc102be071c18e88d703262bb41d281290cc90196032846f006e016c0c68241026a094c426884f061e2bb41b08939149a1ec209ac241006e06341d5805b04be28041b08aed063a2f02032cbc50756177c4f088f6806f1e2c01b8bcb10a2239c1d588dd02be203c5e58027126100de3c5803700ca0e7c1b74065806e25840328827134a1afc1884065831604f42c7858d00ca0eac01b81350a4104f60328bc5108a0eac01b846f11ce06540c5898e826b2f144738bc1027a2c643f182d502be1c841e082b5084e1cfc2848b1912c229bc5e28845114605dc38383f902ca04d441b883516e22d8c0be8454832b10144d2896114de01cc227834f168e23720c5c03704790196032805b032a0382032c03711ce072c0c5846f06c202a401b8a6f00b60e7c23c86450ae201941cb82ee839700dc11e41958aca05420c5c1cb036204f20bbcbc50e6a076c204876903162f6a022c0450bf105d612f842082df2f145c0870682cb053c0a986f282a30d843ab413582a617a41fc41279c820f8c5e240e58d5e1ea458a40638e6a12f201bc15100c603945e5878b11ce1b040b28761024e15940bb8037160e0f4c5b041278756018c0728127108a0594424816f164a04d20b7cbcb0d8211dc38241658756018c0728127179611dc29f84f1108a2da411c8b251272054458b81ad14021b6441741618d8214fc23b83cd094505460938845075628045e0413595821cd420480ab0ede2a2c51d89511456159450a412781ca018c5e28bcb0d8203840938a0281cb1e2c1d588e710a223740af80e510a213c45ab8bce81cb21441d588e70f1623740af80630d8203945bc886f14962914013808f04fe03ca072c06310a22f14240868b107e0392031c8e70756018c5e588510f1623740af8bcb09e2009c498406380c60eac09a899902c221145b4815f02a105860318135133215c41d5805b178a1b240b0815902a31e2c27888b6826b018c3c58a691491018e03186bf039a2a047ac84251e8a06544e38165178a152c71f8df10016194477a8d6f0c4e37e43bd86d7026a0b9c4d48f090cc2104433881751c0a053c0a884e3108a3e041d58a0102de2f046ee901d1f7e2a5c22c8467162a39245c9896d15263d947bc892711560a94207826f040a3c4c77e893304a2189454e8d58839b05945e28063075621140e28a01011e0d6c34e8bc0832b06541d588e700c605945e28845038a1e2c4b98a01039a154c2a88a55056626840c88a8a839b2f042f6846f105d065e0138b5710fd05be0b28bc5075605bc0af84f117e106560b78af500c505be1d58165178a21145b4416582ca018c35f416584be06541b0806300060c1c0e5815f00b6059423783ab00c60c1c34587ad032a02a40ba816f02be1f8c401883d0f16009c43781cd056221fc12e828b121105965e0857d06fa20f4054868b08de21dc0b2816f0f16239c02d808f10b206f40bb85f9012a1d842a98c11116224ec282419584be0fa41ed8063060e20f40af88e70f1614dc237868b0f5a009c1aa8b3f032a065c4a187c5069e1da42a98af10b6d14de401802710790fa61f48063060e20242f681cb08de1e2c1588553105d0fa6183880917810f6e1838af500c50c1e183806310a2094c1f4430787562da2120c851107d018e1d584f104822c940318b8b0b5909065e5885116d2057c013893080c714dc7848569084a3d647a283ab1be2002c3c584f11fde3e0477a82410ad22e7c5e081ad06aa016c2be85a5164a25cc3c58b9f17822c5c0d6846f00c61c3c5af4241978a38fc2a58845148219445b4824102be071c15b813505ce3efc2d283070f163c8438783da860f)) (q (ReplayFast.packedGroup 6 0x60a0d5cf090cc2147c1a0419785fe3f620c8c8ab0d41060e4558fd882ff3d9c7bd417d9eca1a120bbc6d30c9d002e005864e82e7406c352416ba03618fa0b4d01d0d49059e80e842a82cb407431f4163812a0b5a0b0cb0f0e1d05562548b55086d054e2f981d68283102c5e5413d8f222f2a09ac33d178101be487806900dd04a6008827e823b212c22241058d660d9207dc68f178503de07d80f681eb20f45e540d785762f12059c25502d5029e2f581fc81270954247407b87961882024c401032900fe3fd8168802701ec004817d007e1b04004835d0092004a017c02f156901ee03d803f01921192042c4110ced01ee5e0807b161e2024334407b807e01ec00486bd02f901ee03d8085007d01ee5e2803f068e05da01fc00900f600fc23c844080f72f045cf403f807e2044407800901ea110403d403f807e251a03dc03f178220245878668807b3c2477a803c807f00241208bcb007e01ec06283cf10c60e4435f8b6080f72f045cf403f801209045e58a81173e2f04020807b012625cc01f8b81073a2c942ee87391166117c56b8160807f03144b98551008206c44a78a81178a12940d5826102fe2f14344818d06c20b0c2b0803f00b6104c26489b0812700241208bcb0b0617b4540878d03960dca03dcb9f178206c4004894f150209045e58093170201ec4b980b31782031402081b1129e0d8425281ab030e098410c8017020a089c14485dd014e1ce2059cb250b9e1bc456385790b32016c09a81da814f117c4594093973e2f04004824117962f1406282a3035501ee004894f150209045e581cb12e62c944d5403f8c0a0e441c981c9030500f6289875d02c500ae026821a80271b044058b25129e25cc5ba4009973e02cc5e2803d10a2024c0098bc116ae194c2cf81a3007e15c404786fd00262f040298bc506aa02a4004807b0bda0714181830d0056186c05382a4816705dc049c00900261afc2c6858f0a422f0203cc0e701ad00f65cf8013178200245e5858d0b1e315c2904009801225cc4854009802600245e0803d00f221442cf8093002607140048bc1007a01e416c85ed164a02a4428859f12e6059412f846f039a1bf4054835b060200aa049c1770ca624c4239803f0ae2023c37e403f978217b4054835b038a13bc049803f060209e2049c0a906b60df41db818105ee298415e4079807a21445e08009002607145e2817716922de405985ed023a2f1401e8bc1002607142f6885116922de4059817700f2154c4174079807a2f1400981c517822c941ad89730e86024c1808b5f177e239c2f68b5710fe27b44f78851137e08e4306807902a605040aa819102e6018a08ec32d153a18dc09440938012004c0e2817706b61a7203ccb7902ee26fc0cb8079023a28ea01eca670013004c35f8bcb16ae21440de8a3506260c3418180a9027a23943f180090026084a004c9f50b4e24240c78369174e24c4218809508e627bc418800911aa2efc0498167007904f600986bf17962d5c42881bd146a04f4189830d06062f042f6805304da27d40c3827b037a02a400986bf17962d5c4288a35061a0c0c5e085ed06120714136871d005624c4239831300fa00dc139427b977e01041a64273964a25cc0e6426d8026084a0dec01304262f12029c053037904f600986bf179624c44f689ef0279097630482c4801327bc46a878b10a227bc4f680270e2e002440388c282cf0fb40b3864a814b029415442138d7e05da0b2c04902c9072e0248164835712942a8836d12fa07520bac6970f6d03962348df902ea136407284cc82f30e8c192416983ae1bec46141678aa62d7a096ca8508b501e62378a2700f104160ea848d02d2059a07fcba1009f2b6400e40138a36013c5e580ff002604144b48b25062104165e0846f0ada2ca4368868b17d20d8402c8b2512e610bc21a8b170426060444740ff978211045e2801317822114014856d00b20d6c07f804f17961d2405581ad11ce1e2c0e58b2512e62b044a3829f162e231c136870f10d610240bc873481ff004c014835b178206b40278bcb0d3a2f040278bcb0d8203fa057cd810f7635fa035c1ab04f5004e28d8013178206b4592825d009e2f2c12f83550d1602a44b98b1700d600dc23781cd00560c0c5e5868b025901ae5e0804f179609745df86c7020900ae5e086d104e621040fd837d015e0b1a009c28d04ba2f040d6804f17960d540098303062625cc3c5846f005601aa146c25d1782013c5e58bbf0d8e0412035cbcb0d16097c0548bfb17821b04146862f00d603a4257847480d701ac26e86cd03b202bc0fd428d851a1862009c2b3035a09740278bcb04be1a2c1a9846f002616ca159c51b17810a9605e81d485171ba451d87e10fce132a13fc0a90aca166a12ec25d1012251a12ec25d1782013c1b78bca81b7036c283426f87462dba12ec97312162f1412e878b12e62c945e08b17009e2f2c23781ad01fe16945558051064e1b94417837d116a30ec25b8297108d09b62378bc1035a1544417425d809e2f2c082cbc1177e06b44b98b25162e1544237882f01ff25cc59281ad0db22e2c2d288bd171a2e242d682b10eca2efc2a9832901fe031c082829710f508ae026843c832b3c245ac818a804b0fc4012415195b20072027c195009e00a403e404f981e2f040d68973164a2d5c4288195146a) (q (ReplayFast.packedGroup 6 0x3d843ff8b2d0481089e21287ff02de1004146822684833efc22c82f0805b2f1412f8973035a0d544eb8a691172296c18a81e501c62b84016418397822f142458bc2823f14fc2a9811e82e73efc22c81910306090208acbcb022a22e20b5cb2d0d4605cc0f7816b08b2100a072ce41178a35640e58bbf024e0cf4072430d81b20c345928ac485f32bcc072875e84df0bcc78481cb0ba628843af826e82272f0c1ad8df1035a1d6c7368c0702260b12033cbc3035a2efc534876d12e60a7c23783a5161629fc54283351742015c1e5806684df3564095826f15e5019e34383ad178618541ad80590ada019a016c57109ea2f14054864d0c7a2b2c257802d1805096622c83ff15260fb43a38927067e1a7c0b981ef02d6100c59687ff1ec22bcc12c8ef5161a0be216fcfbf08b228dc0c8824084b70e0c5df8a690a5e0d9448d41799ab204ac0bc8af282573c24095424182e6100c120420f84b60e32017c20f1c822f14017812705be39b40048dee85e31d647f282278d46089c1f74205874e147c1e94167840a147c1e74085874e2bcc04282f102cd0fbe1fc83ef03dd10260e38bd917810216212808482cf119c4938166880b2f0c6f8875b0f0d06f67b0817f124e2a3c0b3ca370322059c20181bc8677153c19d8b6a84db2f0c0df826c839711a40e58bc2844f3fa411341679fce059a201cfe7044d10067e28fd287ff3bfc32e43f99fde100a0b4cfef02d105ce7f7817287df3fbc285417d96fa05f21f6c41102f90fa65be867087c7198c33843db962a14aa1e9c5410ded0f3e2a08f4e840b08147a743c1920a15521b9c5df06e503de35a80f685af0b5c5e542b38d820aca094c00f02510416309810480d701ac5e141ab85fa06aa1d4cb23013206aa1d2c6c101d103de1af80f681fb03f45e14081864e020455e88e087430c9c53a881f011206d2091cbc306b6162c162891507522f7c091882081b7238c06d81d4873f235c54088d514a1019e108843d00ce110a1cec47b00ad0e663608939139a24743d981d712560e8447a439789be13821c3c549175501266ac850d05e62c547248a9300920e8c243435990220d62125c66f176e0fbc367406d89be01b20e0c811101e2efc3c5838703ae0704000839504950e1e0ef877513ca216c0ea81630d550d961b28bbe86e700245e14315862a0c24158436981c2038c4b982ea86cf1b04154402b80562f0a01fc8d5007d09ce6ac8ddb05e6390471582728543181c02f42478112091c15041db8726076a188cbc111f60c42186c30d17850d9638a872486371e2c4338610805f00bc5e1405381ba014a160cbc504860b04142831a869f0bb40ec434d869e0d321b1c6eb03b10d3e2c3834e80af2f0c0d6826d122a015a1a9c327035a0d6c47187f10a7e136c3a8434f831209345a5434d922a014c0ea4311901a205210dc7eb17022b5c592878080eb2f0c6f88310800b01d4002821a868f16ac2d4861a867b14d43ae826286670c2c7e7432d81c61e2c1bf43139eb210943a343118eb615fa0b7cf5902dd06a60c081a8861f2f2c5bb8b5513a22d32186c7f709c90b760c982dc850335bc3628280822735fc47e8149022626ea119c23317950c2e5e1805906b615b40d680fb01fa0ffc509430986b61532183cbcb16ae145a182c1ad06b6148c2a6880081fb06b407e4303922a0d6c39442319eb21094118430192c614ca17fc0e300f90bee1be8b1c85f3258c2ed42f78c761e3a178c425123106a60b881a885430a8425c8b9d09690bbe56b89c085db006417642d98fb20b62176cbc500421bd460a8aea84e71254139800500e90ba65e2835504861c0a170c9150efd0b7600d82e908c50a3e14782750fe10b66402863885af219c4f585be84e738ac5e28e4105a20b5a03acddb1ab22efc03a827285af086c24a402b844600aa0d0c2f31c5614347198e4903410b0e5e2818d06aa1a2416142d387ea11f2163c811098506862ba81a0858b0c9c07742bd88de017a125c47d03a902961ad80d90149015606e8054834335bc6ac8bbf1266068412542bb847e05da0cbc05b103104c67e186a7032e04c215ac24306ae0b72159c0e110150aa64e688f6854f2e4c3cd82e0825704ac7a642a588b610e2146c4591fc9068605781a085130d5c07089808373038c60681b9191a22e2140c14905f504c67f38130828b11ac361814484ff188c4a48a9b159d001e7848007050109ce271853084c310943ff41fd93c623da07ccb0f1771004e06380f9002606b40fe83550c3d08ae7f38fc31fa604c20fec1fd17962f145ab85168263064428c40fd84460d6c11540f9978209840988bc5172e07f45e58013161e2d5c3f1853902622f141aa8395164a25cc6078b03101a20145e7802704a6215c063831f11a61cb42ee85c30c3a03e42a8804701f904c60fe8bcb16ae145a07ec1fd1796031c5e28355092228ac0ce813101520a9c07e805b030e0df405a827284f70b4c42142798aca0fb2136c35b17cd09860e28bc1181d06765e589e3033909060b581ee845b031c1d741cb83961432113cfef0a1d07864b981e0843715d4116872e84331f2c4ff41fd845e07f2109c9ab168e2b12103c9390cad07f60098737178225cc61641db96360736288851517a9072e3d486e083931dcc44d847e837b05940f7402f840e1ea401741839f86) (ReplayFast.packedGroup 6 0x2c42031cbc503020b2c06b8253146901866f881ca806f11740d48ad90f4900be4fd886710ca1ae44ad402d977e00b43c58061006e21244df802f128e20441cf402f805e01840ce82b2806f2f140178bc3005a2efc3c5806111ce2c944b98a81129e16945cf81e1047a01dc079811f13862f0451f89d3079a112c44c817b00b2159c1b080370afa26d40ec844d0836105c1ca81530ec22994621402f978600b40308bbf11ce1bc459289731502253c2d28077075603cc2cc88d7005e21141b9821b0c461c0454f8aa300c500be030819d177e00b403b897301e6274c5e186f1006e04145cf8bc111f2016c01740679c822f145e08ddd0eb60c92030c02d00122f0a016cb25177e00b4030884900ce2f04188891b161e179a033cbc300c206745df836f00ce04e409089d280cf2c940308bc3033a0944162802d01ba021403382ad00c206745e1835b151a2efc1b7802d10920c9c19681ad12720e644ee816116010216030819d04a200b408e8bbf10922e0437889731502253c23781e1168e1664567821302be1ba412581c903ad019e5e18059001a06b4197835b15a211ec136839d01f603f42d88a79087a0c0c48a8349012e07642cb8221044a1ad40ed405586ae0152030c061181d00166f88d591bb60bcc0028bc280c30184183802c80c301840428bc1001a0e5c5e18aab064e2f0c0d6835b151a2efc19684df0cde0acc237802d12e6019c14f816114da295402f8151174101ae7df84251eb20fa403540af9b022efc6bf87b5015e2c945608a8b147607a44a88a2b0f2d02165928d591bba2f046b7802d1cda2efc5e18df10eb604545608085180e36046bf84e30f7a1efc17787e7053d021608a8fcf1ab211a46ee850d0dae05dc5e08bc30eb637c417983db1cda2c8c0d581ad010a3e047df89731e1201842378d6f084a3d640168bbf16b2044c2338165124e0c4c0ca80df1e8a048c5b78e3f064e2aac054868b065a0a7c0748a6d06fa21da091cb2515822efc6c08d7f015e138c3de87bf0f6a0a2a08acbc10d0e094409141139e120f8c1f4851f0ebd037e7848b09040901ae23383a701bd01865e08113001a00b433c846f17860d6c02c80a5022a18c4324863d00f607540358061044627f208acbc1178606b41ad8b4280c315b417d806082272f0445d8a3f178602141ad89730bb6270c592802d0cf211bc6b7854b177e25e4585866f0226079c3b48aab151a05841938a6d06fa22d431e832d03b20a5c449879914aa127c0968b8e82272f045e188bb147e0454618863d0226048c5e041139f9e044c07182c482272f0445d8a3f022a18f46188bc3010a3d144b985db08de05847848e6d17822f0c3ad8d591bba143423486d71be20bcc1ed8b2306023bd44b68f81084a3d640bb81ab175e3efc233897316be29545f7834515260c4c4938a3704821ffc7b0826f15e638fc3af84af022504565e08bc306b62d0a06fc31301bd03de02c800d0ada0d6c197846f0d0e185438f80f708f622a4513850103aa062410e408586b61b040708a030a46099c13287ca805b00b459283c2805b00b40ce80850d822f1412f8bc3177e2c944a788f7178a1a2c5088722810b2f14016819d04be02145e2866f0841037e4938164810b037c0168b77010a06745e28bc3161e20fc60d885510ae081c49c856b000225345ec8ab3061a277a06fcbc3005a06745e28bc106aa2a32042c08512e630b2042c02d12e623e4378805b15023c240ce8ef5178a2f0c1aa8e6d08d22efc5e08ddd0eb606b4286871101be2c8c1a0896d022a1b0435a8367123a3e040fe8f451be215f417981270ebe00bc0424115978a2f0c1aa8bc1005a2a340ce40859f9e25cc47c8b250de23efc22c815d02be235c11d87cd010900be5e28355035a15f4197825f031a0b0c2d8843d063a13243668593079100b6180802d12e630b2016cef517862f147368469177e2f046ee875b0a1a1c4459181831f0200b417f802f022a3d140b4892706260aac0938df105e505a60178bc3005a2f040b48473092228ac2368bc50152003410780b482d337742868e6d17862f040168bc508d2037c77a871116460d042128f59177e00bc17f8183022a3d145d78f810c8e0ccc16f407d8ada1b8c217888e805f2f0c0168bc500fa0d441518914805b060c7c08e6d08d23774286871116462f0c5e081ad0eb63bd45e28355177e05ac73684691bba14343888b231dea3c244b681831f022f0c5e2825f0d1600b44938313005e37c4179402f9e122f043ad8e6d024e1d7c1d38aab032100b65e2825f1cda35642348ddd0a1a1c445918ef51e1225b40c18f8101be0d045e18bc10eb610947ac802d0e3a35bc0b4864707c60fa43af83a3005d05ae6f882f3024e05ac4938313032a3d1419383890c8604520b5ce6d08d23774286871116463c244b684251eb2037c1a08bc317821d6c6f882f3024e1d7c1f188bb1f022f1472086471ade05ac5e280a9179625cc1aa8bbf14d20e244eb8243022a061452d849103ca038c00088c1145615ec1db838d08e207520b5cf4502f23d843ff816b02ea3f3a0c8c2ed144905a67e781659f7e11640c88a3702d2100c0b281ee805b2f1412f8e6d08d23774286871116463c244b68f8101be0d045e18bc10eb610947ac8e41177e37c417981270ebe0f8c323871d1f9e35bc0168f4502f2)))) (q (q (ReplayFast.packedGroup 6 0x35642348e2b047e3774286875505760b9c5e0875b1be20bcc1ec82a70682251c51f8b2512e62c5c37280f300ee1694237801b00a22efc3c5836f1f0202f4036816100be3c24032819309ba25b46b78fcf015e1dac3af806a805f09443378be1122600ba006c02d17820c9c5df8973001a01bc5e181ad053e078418089c314da0174337825106de0cb42378be113ba07642a980f080bb2efc5e58bbd03fa017449e406f801a3d14234802d1c5608fc6ee850d0eaa39b4591809917823d6426f842517861d6c0d6829f0602013c5368ef506fa0d041a98baf1f0201b46f882f3010a0aac1898927067e015c7e782de80af0c2c236805680db15b40d6829f14da25cc193801b177e19bc237832d02c224bc02f80ff14a9013e5e081ad06b60c9c00d8bbf053e29b41be804f0f120cb43218829179608cc40984a9152a11cc02f843b0f3204bc1a3867d0d1a16bc2a78386809f2f040d6829f14da0df426f897300362efc027856f03ca15745af84730aa6058445084db179612a4339867516f208544c581dd13fa0752027cbc1035a0a7c536837d06a6013c5e0802d035a0a7c536837d06a63e046ac84691c5608fc6ee850d0eaa39b45918f0906023bd44b68b0b12e61c342128f451eb20ea45d78327003619bc128846f02c224bc594806f1ade29547e780af1c7e28943b58531150a29fc549875f0a8a0c4c5798495124e3d84319833f0ffe2cb4113404f9ab211a40168e2b047e377428687551cda2c8c7a28bc10eb637c41798085032a0c4c2128f5907522ebc7c08927067e3c241808ef50ebe05cc3ff8f6115e604ac0c980d6801b2f0400d8bbf136e09440068369058a2f0a006c01b136e2f041938bbf000e00341968bc2801b0034016801b136e0acc05183970ada09443378bbf14d225cc193829f060229544e18bc311de2e84225804f03b1001e212802d003626dc2378f590cde2efc53489731ab211a4715823f1bba14343aa8e6d16462f041938f0917860ea43ad835b06de06b41bf832d151a3e0406e81b9074a0a7c180870d16be35bc0368a8514fe2c2c5368df11dea3f3c057854506fa25b43b584051652044c3af80df1c7e025c00383ce810b0f6404240d79be235bc6ee8bc11c56101414081a6817b2efc4b9807701e61142051c01b177e2de44eb8b55169e252c45c4061977e006c3c1897106b20182042c6f9010901865928b8115fe2be44bb849300c20f0204bcf591ec2025c0bf8b7e812f3d647df81bc810b074436e40618fda118202ec01b17820384193808513d227ac2398b79164a0c0402e885d170a0b1c6258061091101765e081ad06b6238c19380e10a7e03bc129875104d60e443558953140a106c147805d0ee102163e4893f01dd01f651f8a6c80c32a8431c4037977e2c94255402f84a227ca015ca2b16f20f9a00dcc0f005e2efc3c58bc1178a00ac5e5866f00362f0c1b08b2512e62a040f0829f129e11bc04b807701e628fc536803713a6047c150402f80562f2c5e2824917822f0c1b08a8d09160b1400d80e3035a25cc14f808502c22772015cbc1178a006c4f18bc3177e07f4245802f17862f1447180a306c214fc2358175015204bc48f818f01ae133c26d81af005614b200dcc0f01f600b45e1801b17962f0405e8f81124e0c4c6ee8bc505a211a4715823f03c6390423780610e662e4c1b082490e061a2c15f8a25053e0c044e18ef500fa3c244b683a700ea0c8200dcc0f1bba2f040168bc505a211a4715823f03c639040308733172603ec5e18bbf164a25cc14f830106f63bd403a8a6d12660454315801b01b62efc4b9801b00ee03cc01381e517862c9414f8bc106f629b408a8bc5015211ac03b897301e6009c1218c49076e16fa06dcf8101d2249c7a2818b0625006e5df802d17862c944b9829f17820dec53681151c5639040308733178a0b446ee8075126611a411f81e317260aec17e83011dea0d0406d8aab003503ee60780fb179600b45e2846f0cde2f0c1b082490e062f041668a250d1604147c084691c5608fc0f182bb05a239046ee850d0e662e4c17e81751f9e10947ac829f0602270c77a807d06823c244b683e90c8e059207dc1051f0211a40168e2b047e078c15d8bc505a239046ee850d0e662e4c17e8bc1178605d47e78bbf164a25cc14f830106f629b477a8075068224cc31580fb0c8e045416f401b9f022f0c0ba8fcf084a3d645e282d1177e39b41c08243092a038c00d825911723d1208acbc5015205d41b082490d1611bc49187851622063c27c889d03c904165e08bc3020a02f45e54105820a2f0c0168bc51782122c23584691c5608fc0f182bb05a239046ee850d0e662e4c17e8973053e0c0403b80f306f629b477a8075004e03f41a089330c5603ec19f831305563d145aa85ff143504165e08bc308d605d47e78973053e0dec53682df01fb2f14124868b090503ee7ac84250226155c1f440e997960c6c35d40db8916303c5e0409d97962ddc16b8b2501e62c041ba81f7077e04f454f887880372f141b081930036053c51284c5013a079c46840bd978a092434582a30846244405e80da806f2f141248036812f2efc3c58bc504922f0c5928973173e11bc53d8b2f0b4a01dc0798bc1147e29b445b868b090502165e28249177e29a45e1897305320ac414f83a508e629b42b8868b0152) (q (ReplayFast.packedGroup 6 0x90c3a08f8100062f2c12e88c50d5a013c6b7805d02ea3f3c7df8f59001600340f18b23035610945d7846706aa0b4472081cb1e1225b45498313124e00ac3ff8f6115e61d7c51080570e6600cc7154061964a09ea02ecfbf1eb23564005800d03c62c8c0d58425175e119c0ba8fcf03963c240018bcb177e2f046ee875b05e6049c0ca8313124e00ac3ff8f6115e604ac3af80670ffa3bd413181571c55013e5128463027e13f201bc00700361ab40018bcb1f7e37c4005800d03c639b459181ab178a2f0c12187411f0205d47e7825d01520d5416881c51e123d645df8a6913ae1b6402781b909aa0ac455d8bc1075e190429782c106460b746b78057077609cc5ac8ef501be2c24319817d02ce119c7b0817f124e0984015401b9f7e37c4005800d03c639b459181ab000e2f145e182430e823e040018bcb02ea3f3c1aa82d1038a3d6415a83fb1782037401b8007178a2f0c0e28bbf0006006c5e540379e8a10945d784671ade015c0ca8313124e2c944b98b0f00562c0c3ff880d100a3d84013812b006e09ca02bcd6f1be2376c1798bc101ca2f0a02acbcb16f2050413f882880a3137c00385850699013e5e58bbf009e2fd4028873d178901460038bbf03760ad40dc8380809f2f2c00385b509ae275c3ea8bc48097001c5e1835b038a0f94305821100b202942b680550b2a1b240ea804b00f60df4065401b93ae090c00d4045813e028201bc00317962f140548355177e0f7c46d81e50922094c4ed8a2b071a000405a891511820eda019c007178606c46f88b571ab22efc2e78b91161e06943e184e30f9a0be2017cf610ffe00ae5968fbf08b208aa001c00700061afa014cddd17823564022401b94d20c52001c25100662f0c00380030b1a163c5cf82e0800700cc5e1801b005e000c017803317862e7c014400392fe001c1eb83dd07aa19bc1728133173e19bc172838f0056001c2e281c506b602cc4a28b25065600dc237866f177e03e421f84490f8a000c4504037800e063c2c088a50dcd00a6337846f0cca1a0c1f080070efe071406e834b128a0cac01b85e30bf600a40f6403788de19bc00385e5094200a6088855d0a92051c097802880672f0c0198036808b04ac6b78404806f2f04003858d0b1e1482019cbc3000e2f040f58009036200bc237866f0cca1a0c01983d517820cec237866f0a420c9c0b68050806700dc0c78007178207ac00d802f0cde0b945f6838f177e1e2c5e181b10bda1bac015846f0bc600cc479820101660a940fa81011142011201bc0071782024c019c02f1786001c3758bc108de19bc5558521057a0f541c5402f97860d6c003802f00362d245cf8bc100a608d406c848d14cd00be5e180070efe2b9c07180dd01b212345df89731172299a014c83301660af200dc007178a2f0c3458245006200a40178b9f08de001c5e2868b048a00c40148009059202a41b082cf05da158c5e086eb003617b419d837d15d62c442a481ed0c3615bc4c5807913e100be0038bc517861a2c1228031005200bc5cf800717821bac2f681b108de2f045e280a906c20b3c018868b09822c44134866d050615bc2ae841c805f2efc4eb80070b5a11bc07e8b9f0dd500a634587c105c20a0c242858d0cc9006e0038bc1036217b4375846f0cde04bc12386cd15d212b2005c00b001b072c15b4007981e00340038bcb00362ef45e1869506b6094c5df8bc1064e06b43f881fc801b001c5e5801b001a25fc014882d13de27b40fb4029978600344bf802d001a25fc0148985164900a6014800d0036001c4db84df07362f040b6832717862aac02c835b17962de4219829f04fa270c02b818f006610e42398a950b7900b60d6840880532f0c003801b136e00344bf8c2d1556013a003c007001a25fc6164007978200344bf802d00522f0c0d680370566001c5df878b13ba094433783cb07420174237806104462282014c02d04a22f040068037079601741e8802f05660cbc193800712fe2efc5e181ad065a0b1401489dd122a154c4fe8221044a1b340e6839308de254a01bcbc1065e00b4193805d04a219bc00d8007170200344bf8bbf17861bc45928a81129e0d6c55581ad06de0cb402d8037058a2a3406e86b5123a11bc4ee829f03c2304c01789e10aa629b410981d90b1610f425d883280bb303c5e08bbf14d20944003800d12fe2f0c53d83670609001e0038bc1181d001e003802d09be0944237866f001a25fc193832f00ba0f441e5839b036a05b40148051130a2c9202ec02d064e001c128866f178606b46078a7500ba013a028c95914ea07ec01980b707e20fd42f88a1680530d7c35a8028806707cc01983f307ee255a003c051181e11bc003802d064e19bc12884df001a0e6c0b683cb036a0f44040897f00362efc0fd8bc306b603dc19686cd00520e9400e8ad9174101466078bc0800f2f0c1b780bd181e0144003402985b600a434e406180c227f41cd40618cde022445a86e507e20b4a006c00d178601465558c0e801b303c00d800d00a22f2c41689ef13da08e44a3405180c201ac0328bc3005a006c006805117822c944b9846f128e08f401b8b1711c614fc22588990382076412a8be080c30034032806080d7006c032800d00a22f045df8b2512e611bc53d823d006e2c5c47c853f098e0a82032cbc3001a0176016823d1dea) (ReplayFast.packedGroup 6 0x15c0018055177e07f202bc01d045e2f0a00ec01d00ae001c4b980c704a20ca45e1879d075d015e02b8551000d015e0038b0f1782307400380c700260944194866f012214740878069092e00ec25f401d80ba015c02a8bc306b6001c4b980c704a20ca44a38b9f00ee03cc59286d90b4a071c46588cf1782114410481d7162e307401787450662294400d810d066e080c35a85710206041c3a582250a020a54143816302762f545cd80ab003a0ec202ec05d000e19bc5e1897308de146c57d8bc1138630740d685d503e901760038013065214745e18973038e2c9400380910cde11bc5808a6d1169016642e8b4e80af0154154851b08822f0202ac055028a001a02acbc30d8203841ad8745037e1f7410c405397962de45d8404f809e2f2a028cbcb13de219c2df404f96f21c9a025cbcb10ba2de44eb85be80932f042f6820c808b026c03f829c807f004c013403d8486082a011c023003e08a417140378aa20e4c0978125034500ce2a187a68063004c1268342805f2f0419c89c3183a07c2015c0c90175002e5e08339008217b4106882b001607d2014c00313c62ddc5df83b90eea025451184ff0971009e0018529000e1afc001819d1786009c014835b151900a612880270006001c1ae835b0469009e0138003000e1afc2944027800606745e08029004e1b640018bbf1092096a013cbc5000e009c5e187c1050a00c2014c0271786000c0178003004e2f0c014811d005500a600382510f820a4c1428028805f2f1408e800714ce16342c782e0805719bc593402980061a2c22984d11211009e5e08b9e803b039c275401b94d6151c158401380262f0a006c3dd0aa202341b68087021e04dc05a869080170db42b9400980262f0a002c003000e04cc05c8385055d000e002800700122f0c1ad8059077a000c0058b0f17962c944b982d91606203401380548017000c5e5800916f2001c0a2800517822f0c02c835b00a21bac55583bd08722b6400e800b03b215b44a8899713460114084400b964a2b12004c00500962f12002c02b1c7e000c5e5801b16f235646f881cb17862efc1ad802900122174715873309be1e2c5f68377105a2d4c5a889ef13da00bc47682d50df600fc46a8c3511ba056c02d8d6f03ba00dc177803d001624cc002875b0aea1364271840d16422b02005c0031796006c5bc802910ba00cc7a28f59084a37c400581cb001a00ac31a8e3f178600247158733177e001c3c5802f11da20b44f789ed0df6237416a8c3511aa056c1ad84df007e016c0ee8037007a2e4c0d58baf1f9e2fb41bb8b5316a2240438c81451f7e065402b831305e900f672b875310ea1f1201bc0070b0a18a40ea402f80062f2c00d802910ba2de401984e9138a001c0a28f81084a3d140158e3f1be2072c5e180091c561ccc7df800d0c6a002c7ac8bc11bba1bac555875b00a20bcc02f82a71f9e064c0d58baf08ce068402b402980522f0c00380c11f023efc01b8f451eb235646f8800b0396003401586351cda2c8c0d58425175e119c00d8003060e38ac71f8bcb08b22de47848bbf164a25cc16c8b0f1606203461a8027042a156440986230e02015446d8b5316a23bd454d84070fd621cc53f8a8512da01442718e571ade0ed46ed8049007a09bc189816f05ee08c409840299786001c0608f811f7e00dc7a28f591be2002c0e5800d005618d47368b23035610945d784670036000c1838e2b17962de45df8bc11bba2aac3ad805105e602147e782ef032a098c1898927005200ba01bc01b000626da015cbc306aa000c5e5801b16f2001c0e28bbf005621743c58bed06ee20b45a989ef13da00dc47682d50df600fc01388d511ba14940ac8901110610e41528852806f000c5e5802b000e006c5bc885d006613a45df81451f0210947a28d591be200340e58bc3001238ac3aa8fbf04860b440058f5917823774555875b00a20b341798a251f9e0bbc1ec8263172606ac5d7846700ae35bc3b540339796275c3e8402b80062f2c00d802b164a25cc16c8b0f16062034019402b800e2f0c12187411f023efc001801b136e3d147ac8e6d1ab237c400681cb060e38ac3aa83a9084a2ebc2338b2317962de45df8bc11bba2aac3ad805105e60f6437c8fcf05de06541318313124e00ac3ff8f61025635bc2024033804e015443e88128037001c5e1801b006605147c08f451eb235646f8800b001a078c5e282d11c82072c0048e2b0e662e4c0d58425175e090c46281751f9e097417481c51f7e119c6b780370d5a013c02b8933000a17b43ad80530aea13646c08d7f11fa05240a5814d03b20df42fd8225042e111c03c8187023609c201bc01b173e2f0c0ba8fcf000e006c01981451f023efc7a28f591be2002c00681e3178a0b4472081cb001238ac3998b93035610945d7846700062f2c12188c504ba0d541748f09177e2f046ee8235067601d4047804f126632340ca8313124e00ac3ff8f6115e61d7c77a8b25006d015e7c0842500062f2c7848f59177e0654189892700561ffc7b08af30ebe3bd45928973006f15640398ada8067000c5e58bc504862efc4eb8bf515760a240948483048a0a4200dcdf11cda001c5e28bc304861d047c080031796231412e82e9177e006c35680371e8a013c6b7805d00663bd44b0855900e60182019cbc31be20ba47368007178a))) (q (ReplayFast.packedGroup 6 0x5e00283b2802b001402c4013800a0152008c0470009003e5e081b10006024402086550dd622d2005c00b0a361d0c5e0400b802200540038bc3178201040098973001e00243ee823d164a03cc03b800b162e08240ec8b31003603ac3e58a87088100564b98c2c80272f0c28d85a5128e01f45e040118012000404686ba801f003c5e08b9e801f001c0208339001e151c015400f8012003c4ea89d90472251a007c00706722a4404580410012003c158400b9786001c5e08339001605c40d9802f15f5003e2a98a690205002e5e0817116d900260058bc1161e134c0058bc1100a2f0c0048b0f00222f144b98081001d0046003832909a6031c01e4009800e002404882510cde11bc2a880290072227a007c09300a616fc129802c801b15c459b400b978600440078473001a001c00580570039003e008800d000e003c00587f8801f001c02080910aa20ce4009810f001e094c0088bc5012613a4126853b01a1004e007825300222f14049800700260034048855112e616fc1bb84e9186601ac02e805f00ea00c429d80d10cae01c43a88bc30d22009409a400f978a005400385510122004400781dd0672004c04c84a900be00ea00acbc5000e0ce404885510082007c0108bc5003e0054008800d000e002c0668017022e066a010c10f0199007e0038339001a0044043804f018e0c7c1ad8bc28027025c5e28bc3002205c400680070672087c0fd8b0f00262c3c2698057100a0202009c07f00b500460038013000e02540488339002210b402085510cde11bc0148032801b06b45e1400b8e8600060118973003e000c2a88b25173e2f040208339162e000445d804506ea03cc5e18a3f02e205b461f81f500a62f142dd80910da2136c019812f01d602d429380828003007c0018023173e00845e08b2512e62c5c020855100162e7c5e08001003e000c02a892d0db2286c0218bc28017002c0488473025e00345e0833900820f542f0882b009200ca006c97d001900865e0833902da229a006c09117820ce4019849b1785002e04a8bc1067201040298bc50042002c1ea85e1009222b4006400b81222f0419c804106f21c241b5839109fa043c01980c30015008e011809300a601440358b9480471f4c5e0801f0602000403d80031786024419c8bc501522b0c042880f10220224037809f187e040c5f58245039e00d401180b5019d007e4b98069003e2f04000809c803f25cc034801f0a36006200fc007003e2e7c5e0400b978206dc0054021812200845e54017819a00540fc40118022005c03040138652004c28e40098012009a04fc68b176a2f2a04dc09309cd017e048805f179502660498214812f004c24e405b8126170402d80810d35004e0098026812b004c013409396f22f2a01bc0371795023e0fe8bca811b180c5e5408983862f2a043c155179502162ac8bca8103157c5e5407f949e2f2a03dc7ab179501e63168bca80eb22345e5407390622f2a037c3fd179501b61e28bca80d727b45e5406985362f2a02ec9ef1795016e4308bca80b3219c5e5405593ae2f2a023c865179501160038b0115f228fc43d402d800e00b400e403b8a7601040194039812219bc1948c09018e2eb2019c8ad0c2d00a602e84b8800b137c002401987ae03242b2874d0d85000600c8001005211cc0dd8419049a093c1f586c30a861bfa014c019000206ec02a8bcb06322f145bc86c301aa0c5c2df4021867205c424c86df133900665e1801917961af4235803f0002150c21687dd07d61bfa00cc01908d60084000833901222f142a180c90aca074c054803b00462f2426a80ce80472f140548361007e0ce40488475179a07640b8806309520a72010c001004221745bc846b019209e4274803f067202442a180c90076029c0d88033097203b427d84f706fa05c4058804500460a740f68c028043275c02c401980322f1434a80548033006412482531775006600c86bd003f253c0008bcb1776278c05c886510ce0f1c42f870b057100664b980190002242c00f841f15862e5440789c91022077c50781430042034c2464021883e2e545a28a0e803f0ce40d8801f02e2220200fc0ad06c50066000803f0672006400f8021130e12a433780291795000602a8bcb00062ddc4f1805b169a12a418780271776094c34a8bc5059a14fc5df8bc30bda0f5c05c8371078e00043858047082a00e423580f103b206041b080a90a59016e0608bc2808704643c9897714a215c45298553024208e402d812102321e4c4bb8a5114a6154c11c8329008620b411740439712269411b80430f420244081405b978a016c1b08b050f42065a02dc7930242046411c8977178a0d84582805b173e2c9411b81e1178215dc0cf8043067206c42ec810303fe09d405f405996aa2de402c40678122154435580c50ea101964b98b2501f100be587802e80c30d2412b405f833203b42ce405784a22f2c129824300ae16fa02ec0ed0bf9015e5bc8bc48053278c32f401d865208b2002c055003a1afc02b8bbf00062f0c540894f04a20714184805d170200142c6858f091a148417081dd17820b5446b805f14a100164b986bf1786071459280550006279c5df82510612253c54082eb14b2154c3378a67085211bc014800480bf2a0448688d50ec622bc3ba8095144613fc229405d80ba007407a8bc480bb) (q (ReplayFast.packedGroup 4 0x71400080070ea20072003c0030002004c0048007038a0072003c003178a07740208013003e0084274800908e6019a002c0030122154427486aa80032f0c0018001178a005c020803d003e00fc2398043001600cc274800f05aa0ca401181dd0122154435587a3007200ec40f87508003000c00d85510122002c0628361000e005c12980a90e0600640028007002200940004005801a0df43a784db03b200141c98187005d00360018091000e004400a804d02160034013401b800e004400086d9112d001e00180370016011c00384a9005601145cf85770dd609dc1a74007801600d4018800708e6006c00f8065001d00ee0018497018d001e00180310aa202443d38391001600ec37680c5048a001c00240478062000c01f800b06c2031405480470952011403140478006154404887a7000e0e4422b80048073000c2a88038806f000c0188036807311cc009812e800f0e4425340058006075405a87768007000c0a280068007000c5df8038800300140004045800a013a021c005009501060028092806f001401b403d800a16fa01dc005105900e6002808e806b00145dd4033800a1a52018c0050c1d00be00284b28057001403c4029800a26da013c0050f2a2f2a012c00500e5008e002809a80430014036401f800a01aa00dc00500b9) (ReplayFast.packedGroup 2 0x3000a00043dc800500022f0c4b98243005900160028029178900160018007001200140008253184600745e14005800a2f14020803c800f000c00480010bea2f0a002cbc3000600040098009038a0014129801c800b004c2398bc50082001400180130012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800800000004000400000000000001000a020000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800800000004000400000000000001000a020000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800800000004000400000000000001000a020000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 85, 87, 100, 158, 174, 207, 219, 226, 229, 231, 235, 250] 0x40008a40800800000004000400000000000001000a020000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
