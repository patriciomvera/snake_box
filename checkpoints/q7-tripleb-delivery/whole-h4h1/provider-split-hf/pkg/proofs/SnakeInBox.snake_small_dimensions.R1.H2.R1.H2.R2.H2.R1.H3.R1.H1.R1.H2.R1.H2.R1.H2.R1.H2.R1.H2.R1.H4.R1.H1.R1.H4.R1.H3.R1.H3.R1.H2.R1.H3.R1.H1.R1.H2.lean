import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be35c4b857)) (.fork (leaf 0x19226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0x12a824))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c62cc51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc53897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744d895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc4d82302)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda17426845) (leaf 0x5602c)) (.fork (leaf 0x1762bc5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422644a889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xbd5732e4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1131a5) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43685d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x121812)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a432829) (leaf 0x124898))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023c470881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10616d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d452895) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233448851)) (.fork (leaf 0xea1942a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6384f)) (.fork (leaf 0x10416f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10215d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69857)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x122894)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22e454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434859) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235464859)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbf57723a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d639c71863)) (.fork (leaf 0x1a62cc49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x104169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xba56d236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17a2744a88d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xca58d240)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac3282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x16629451883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d452835) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xf21dc39857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2c45682d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c43786d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239452865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b42682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11218f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219431825) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646a859)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865)) (.fork (leaf 0x1e62dc59893) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11d80a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1de39c678c7)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcd593242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda13425845) (leaf 0x20238460881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de3a473867)) (.fork (leaf 0x111197) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120890)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d452835) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11e88c)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de33c6584f)) (.fork (leaf 0x10a16f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae34c63857)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1101c7)) (.fork (leaf 0x1d21e434865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e470881)) (.fork (leaf 0x1762bc568ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc758730c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c658c7)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1b235c6a8d3)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcf597242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x87)) (.fork (leaf 0x1762bc558a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1722644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3582f) (leaf 0x128820))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x17a2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcb58f240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629c51883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x103163) (leaf 0xc3d802fe)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021c436869) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c63857)) (.fork (leaf 0x19224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c63857)) (.fork (leaf 0x1922a444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43282d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x10d18f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a473869)) (.fork (leaf 0x1422744d88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x11f80e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x5702e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbdd742e6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446788f)) (.fork (leaf 0xde19c2782f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1171a5) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1be35c678c7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f42e83d) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x121892)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a232463889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1101e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x120810)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12681c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6584f)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10915d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244)) (leaf 0x1181c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10d1c7)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc60881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1da3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc758723e)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61ec35863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbfd782ee)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da39471865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xced96242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xbbd702de)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xcad8e240)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11620c05803)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1762744d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc357f2fc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0x15224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21a432829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0x107607262))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1d22c454889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb5d64234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43284d) (leaf 0x12781e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6789f)) (.fork (leaf 0x11318f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1d239c54869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc658523e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233464851)) (.fork (leaf 0xea1cc32835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x6704e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11d88a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3b86f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x114197) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc9d8c240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x14e29451883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b45282d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x10c16f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee35c69857)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1111c7)) (.fork (leaf 0x1d21a432849) (leaf 0x124818))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xde19c27847)) (.fork (leaf 0x10e1b1) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x15e2b45588b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3344684d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2e45a835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d42a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x10116f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1d239c728e3)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c69897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x122814)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61b435863) (leaf 0x12589a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439865) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1b22644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10f1a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16625449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcbd9031e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1111d3)) (.fork (leaf 0xee1cc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x105163) (leaf 0xc4581300)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11a804)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54c0e98210838f071c554439f954e0b2c58782c685970b2c553439d8452132a1cdc383154d0e4e55087950d320e4a1ccc49115590e5e3ee885287272a8428e8a010d8909e613c827303e50e463398206870f087432586950c850dfe1968329041d0db60cf8aa286d7242c1b541c7838e23741b5c90f04210da655186e9169e1b8a1b3c8b3116e081a0e3caa911b2071c46e434985a20b5c10743419e8a3d52145c28b1b290cfe1458d92866b0a2c6c843318516363a195c28b1b1908ee11d8caa864f08ec65443258476329a18bc23b19490c4e11d8ca28487090c64e430f8486326a186c24319310c261218c9685ef090c64a424d849a31fa175c24d18f90ba61268c7a85c7093463c42df849a31da16dc00b18dd0b061338c18857f099c60b42bd84ce305215dc26718250ae61258bf684b7096c5f342b784b62f92130c26117b109ae1308bd684832f24135824117750ace1358bb685632a7440442af953a150204eca9b01390aa61ac8346854719ac373429784ba0b0a14ac7e5136a260a149c06d03e503be0778a9e8523369c6d4825f84be2a9a145cd890002362a13dc7570eb21d6c3ae821104e322a44568ab884df066c5514269942a2a8c02d8aa684c72a843658b2f0d9109665f78bf1012315f40488aa8849b31cc10e8c748487324433b8c92847b320457a8c828477327c1108ca0846716ec552422d98be31745768c3281bf311c06d8c488017002c62c8c471892040c005826504ce316406f8c09183230ac00582670496316406f8c5b187e31046198c27182e09bc6034103983a2bac60f40df9892311c5ff8ae11801002e13880df04ce306c1328c0d04c62ff412d8bed020608cc11d823d048608b40058f531ea22df2005c00b171508b61168b98848709345d1423d84862ec211dc23d178108ce1198bd0820709645ef40df84ce0994125825b04c230bc6188c1d183e30646048c0b17fe30045fc8be717b2037c120823b17722eec5da8ba902062e9a06fcbc917862f1406f826884e3099c132824b18863114619826d18563064605826f97ee2fbc56d8bf084db30cc60e8ae7183d09ae1358ba504262e9a135c23b175109a62fc8a9e84cf303c10f8c1084cb092c1318bfa84970994133824b048208ec5e58bcd178a2ee45dd8bb5175203fc5d3426784c22f6a132c25b17d1098e131826104b22f72131c25b17d509865e9800317a9096e5f0821b17c50966119824b179d08ce11e8233177d08f6121823d175d090e12682431741093612682591ea23d3c5bd425980162e22126c22d172d092e1198241177908ce11e8233175908f6121823d173d090e121824b1e9e3d345bc424b80162e1a121c22d17290906119823b175508ce11e8233173908f611e82411e9a3d2c5bb424180162e1211ec22d172508ee1198b9b047608f47a48f4716e508f60058b80847708b45c74233846608ec7a58f4916e908ee0058b8284672e44116ca9b1719002e54b8b7e80130024596800a84570024595800a84530024594800a844f0024593800a844b002458e800a800f0024582800a800b00145648006844300145638006843f00145628006800700145618006800300045608002843b000455f80028437000455e80028427000455d800284232a7454c8ab4841f2a6c54b8ab2840f2a6454e8ab083e72a5c54d8aae83cb2a1c00541e39506002a0efca7100150776516800a83b728ac00541d5944a002a0e9c821000d074640f8006839f207400341cd9036001a0e3c819000d071640b80068333205400341979026001a0cac811000d064e3e8800283231f3c001418b8f96000a0c3c7c9000506063e1800a82ff1efc005417d8f7a002a0b6c689000d05ae343800682d31a1400341678d06001a0b2c681000d058e33f800682c319f4003415f8cf6001a0aec679000d056e31b800282b316ac00341538b52001a0a8c5a7000d05162d080068287167c00341418b3a001a09fc59b000d04f62b480028277159c00141398aca000a09bc55b000d04be2ac80068253155c00341278aaa001a08ec553000d046e2a880068233153c00341178a9a001a08ac54b000d044e2a480068217142400141038a0e000a07fc505000503f60038503000903ee0038501000903e600384ff000903de00384fd000903a600384fb0009039600384f90009037600184f70001035600184f50001034e00184f30001033e00184f10001033600184ef0001032600184ed000102de27380088167138c00440b189c20022057c479001102b61cd800881570e6400440a9872e0022053c26d0009029613480048147098c0024095845a0002040c22b000101f6114800080f7089c0004079844a000203bc221001101d610f800880e304e4002406f823a0002036c11b000101ae08b800080d30454000406781620012032c0ad0009018e054800480bb0294002405780fa0002027c07b0001010603c8000807701dc000403980e2001201bc06f000900d60358004806301a4002402f80ca0012016c031000100ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10c2243c9b11366124424344758b6e11d21edc21b07b5162e62f861d18b90c761918adf063905d62f28b3d0bd505ce550817315e205d21d4c3a9154915f62468aac892b125455645738dce2a8a2b4c6cd15410be617c8aa88acf00043ea4565844e28ba114c22914e513960028822845708ac2724563843e16b22b0c8df1551157e46d8aa8813b026c04e422f800208ba2aec09b153a164a2adc22512a9047e10e811e85f70bec55442fd85fa2aa2180c30115511566110868a8aaf086c03f4033842600ca0d0c1a11545051e1108146833b0674551417982f22a822aac173154101ce001807282df05bc550455382ea2a820bbc1771541154610e86428447001c11142c5858a2a9a2a7c6cb154115363628aa0859b0b34553453d85862a9a076c0ed153d03ae0758a9e891f123c55645218c1a2a7a275c21b0ad50ba63088a9e857b181c54f42618f162a92081c60b153d002600484ea808f011c2908aa081770ba405d8c67045a317462f8c690c3a31246268c3704c230741198c1e817714f415e8c49188e040c15e8c470a7a02ec1308c3918420aec2788259056e09ac28382b317662b345da4103986630dc08182608177307405d8c1e88d7392c2358e4c82e305c4550454b818603040f945498f2615ec2f341978a3a065a2a3cce30dea3392078c0f1153d0da655186ed05450576551836902ba1bc41084543924624ac55c45078a0e2f1a15ec2bd18a113ee27d8f1c8a8313ec78d453d857a314a12cc25917e513c62788c028a7707b457b81f08a6f3be450b8efa8a6b37ec16c8dfc8337086c0cd45319a661d7c69a452d9c962444726452b9a661d9469a45278e02070c1088005041d148e6b782191ad914564928ab88a1b0d14572834e8347068c551450b84321eac3d68aa3153e118c02d826e8a131eac551440586962c541a24377921a242455c42db86a60ddc1a742c988be053421942bf8d2a1a6c1034219954a0afc10c87b515450afe3db8a9e8573163c303426d880a2ab2133caa30cea11e2132c11b025e2142126c2c9154d092e35586ad040d090e109850a825b04b432c8aa0847b01bc04a81f2847719b43ac874c81eb2a7c0778adf01e9037e6fd82e71bf9002e11e85090476090c12d8c8f049a0afc15c800b049609941338c6f18ba31c460e826d01be307c62f85c117e1037e5fb8c0b01be307c60e8c5f18ba2ffc60080d70bde2a7a06fcc19180e305c6168c3f01be315215cc2b9184e0b6c1168c3a857f0b6c11682bf187e315c0058c708a1313dc65c423d999a332c2848cbb047a32f2284c25b19160c3c19382eb89ee32da12dc2eb0a120af462b825b057e3102284cc6d057a31446238c4918d6317c5778c5c857b096c61e8c3b04da09861208c2284b7090415c8c2884830af4284850d04b6098428382408a1b09645fa450989e23012283caa70a12141c54f8bc50a722f0a284caa3178a01845e145079786017c5e245059af6001c6be45039b6a00146db4501954e370c1448dc489ff3a0c1c68e8489fb3bbc5018ef089f73c642568f1689f33cd41158f3685833cf40048f3e857f0ae461682c109e2099460442b9857e13e412c82b889f313c460344f7995a2a943578cae89eb19d43d5875089e72a8c0d5805106d9080e69982031a6913c65ff809b1801067e62e8c5f0c6218ac10840498a3e2a5c024419b810e01fa038caa3033601c40cf428384a60a0c11744ef8a2e1b32276c93712622ae2274c5750e75116e1b1835908b6179a273c9fb13dd138e2d885110a1513864fc89ee89b7260c5b08984899b235c554415d954611e40ae86e28997392c726832f125a2aa2249c493155913264af8961040d131e3638aa0895b29042568aac827f2a7c305813f098b185c10844c395420534201caa1024a069c0bb44018802100c10744b787720edc0f944b5954e0b341c644b3914e22c410844b1955223745b088de827f2a7c305813f0c0d12a646c8aa8892318b43178ab8890f26dc4d989b1136a084431386291571120e76889b91da51206494892f042111fe1a482ca88fb24a4492892f04221bf455c447b83d62b5c0f744798dbe2a8a02fc05f154d11de3198635157111d62b885e288e31c243838ab888df2a8c553840d08be0f1c161819b014601c4107446d8dce2cd4372446b923e2464108446989620be2230c96712ca081a22dc577155111664168852858f0b1c553445599d233fa079c0f3153d111e552868d0f15110e4708aa8880f0e8c20344418f72162439283c28877200c10343918722269a218c64d0c8510a633889a2884f3c0c1138f0488430e9c24a432f9c960cbc726441d8f2a2a9220dc2110fc6238220bc69113dd026e04d8591153d104e70e8e3288233a441128e9288173c8c205440f87d20842206caa708be0b1a1e2c3c51e59102e1e28f2a85ff0bfc5544409936626c455c438d871a2a9a203c4a50929101624a8b0309190f961f2860c87d307340e88850832f1e542d985e4832b06540cb885087cb2cd430743e195421e5434c83df95421b1c0b186c487bb0df455343db8b5e15aa1ecc65304210f5e38b864287ab12ac24943cb94b62ae21e0ca6707810bfe17e8b0b05fd0f1e551845f06d90f1679382291e510f0e52f83c18cea1d221d4cb5b0f150e963ca85b30bc506960d28aa2874305440b2821083a7)) (q (ReplayFast.packedGroup 6 0x1b86551866b135605ac2b946df9d6e3b1a36cc76d04211b063608aa2822f2a8c1338675022d1b5e671870119c91b466858d1282d32a8c334857302d21d4a366caa30cd21d440b485728d97050410846c9825607a2363cd330eda34d2240ce4b090239320afc74f02be1d22362c287050207ca361cce30df633921ffcd970fda36621fec3ff07f91b0633a8a1504ce045e08b85728d2b173c2fa85d11cd6175419a86948d671d5c35943018eb20c0235ec551040d1ace3ae8ab88d5f38bc352ce431cb11a7672c8e6a8d370e0c54f460d80b2183212bc257045d153e2a6811d0a9d1a5e50a82668d2b176c75586890d273aec347cec91db51a2e1c1850c8d13167427f83c50a820bac20582c087fb0ff455b46878eb60842342c34b162e0d1a341cd131a4d1a0650088548cff1d6c2c3874e8cfb146442a8645025e2cec2f4416792fe059c4c3451b8a36215409b84c68a1f143c121467b8cd21d643a8416182da05843a8410385d22d0c081467993f219c63f4812790a6049c42d441b9552071c1b585790835198e28c86170bd119861b582110fc61582316c9f912ae18b232fc4ab091d10e621c82c88cbb2aa43f48a510951196e28e8a0910a5196649c851d0cb10e8630b83a08cb315ec3ce85e28ca319d42c78a670e91191609781270bc918b6308862c88b70d8430a845a8c8702f405f81f28c8302f405f85fe860319b43a8423f955208fc19483008327072c0e481928c7f144c121463d8d421a74103463b890e184428b81748c73048408fc135023d18de0908149023d18d634984308c6715dc30a85e68c5b261c4c287e50caa0842312c985039a25fa311c95b12ba081a310c7df0acd187e2c1875b0c271d4c5a8874e8c2326d44db82108c1f2a840d5804302e5183601e80bf029600ca203c4071559182e55684ab0396124a304caad094e07242474607847208ba302c1a703560dfa2ffc3b5076607ca2fecaa1089604ac2fdc16f15f605c22fcc1a70356083a0c9c28d051e07ca0c3c1870326268a2face591cb60cbc71f8e211c550cc67528e790661166e7288e648b33389c72045979c4e38ea2cace011c290a461488dea8b2737546f545059baa37c2280c5050a01164669c8d4c8a4f34e46a944f789ee348a291cd0f1a45141e6878d2889bf137c67f42df85be336a281ccc119b513f616f8cd48657330466a4309856e148c70142b78522140c6f6429185220adc184832b1b3d0a461488dd6856f13f415b859b1ac913f627d85991a9d13ee27c85971a7513e627b85931a4913de27b85911a2113de26f85071a01137e18984f719d50c4e16f831319ad0b7e17b82df1985137637d81bb0a4d0f5e34e895d043a19c432783d6898329b445f447394da203a20cca6d0b290e5653f880c86e70e541b940c7872a031a026c3950099091e2398246877f13041df437189be1062187c4dd06e10906120830e84d70904626826b09fa319217bc24105ee13e46274427884e13ea2cec59d09f517ce7678ee08be33b3477045ef9d9e3b7a2edcecd1dbd175e7568ec08bab3ab475f45d19cde0cfa2e7ce491cbd172e7238e5e8b93392472e45c39c8e39722e0ce1d1c6916fe70f8e328b7737dc70645af9bf238322d6cdf91c1d16ae1928de08517356414545a99ab60a2a2d3cd2f1a8916966988d468b47341c68d45a19a123472005c00b19ed0c9e0058cf4861f313417b4241861e0904612430f984230e2160cf2f05810bae7978f32817702ec66f42b381763372005c0bb0016338212dc2b3198902ee2d082eb064e0c3c05d825b191916861598cc88b3f0acc66342c19e620b021e2cf25078913ee78984fa8a833c3c2a044279dda109a2ceceeb084d13c677484f089ff3b9c278433f9d020cfa19ace7f0669104673e841109fe3a2a208c4111d31148e6f485038522374a192cda506490c5e6d18316861b368418645019b3a0c22148c32b0a02140c6cd82911b55140e2818db88a0314046e3428b9ad60a2a171cd6905c50aee6b382ba8a0b358c15b432b8b360cac2828d610a4635c2282c5051afd166e6a585999a6e165e69085939a1a164667e850799ce13de669831385be32fa17bcc6304d50b7e27e84f706260bdc6428c6105bd13de27b8cb089fb312c27ccc21186909665da825886832ecc12c42c186820b0427c8f3a85830b047a14341868213f427c8f3889fb0b047a04427884e3c0427e8ef6884f109c78544f189e23bfc27e8ef489e3109c784433f867e13fc747433f88223a7219ac33509fe3a3219ac4111d350cc619884ff1d110cc62088e96864b0c9419882911b650cc62818dc0864b14046e74317862e0c941488db0864b140c6df43178a023732186c30d062e0a446d743178a0636f2186c5011b950c26184830d052236b2186c5031b750c262808dc885170a2c18485231af10c262828d8685c70cfc17185231aed0b8e2828d8485770cd415d85231ae90aee2828d82856f0cc415b85231ae50ade2828d8085670acc19280bb19120c32159c4f7196909ae135831706120b8c643426b89ee32ca12cc2bb09e2096415b826b0566141a23ec92d08f915b6418839b0689123655684bf091914567258e4d099614522b5c21b0ada15aa277c381080901fe10d808500fd0a0e000828289c72a8437884ee88432ab425284208923084c2714431843a) (q (ReplayFast.packedGroup 6 0x2a9c1278323014e0b2a03ac1e900ea07aa41aca79154920ce5508047041205e2418caa10f221d8a415c98116be2612414caa700b60e0c29e4827835a06a455b44eb8ae213aa412c37d102d208e65e8503154233b467786e5199e0caa40bc275102d208653484bf1345018672a8e570a5a38dc2cb405f80c2017c54f47a98cea28544d14619953e1ea430c82e8903f09a4137481d8fce110a248c0cf092114ce299853c903714cc163481986be2ada40bc359069d20563ef865a902715dc30a85e889230afc24848119a6607f469a480f895a07a2353caad094e123a2d2c5a51a3e34aa0a2c5e5028a178a1d4c3a909b22ab22eac25306fa0c6a2daca9f188e16d411643ff9bf622bc6fe433f867e0ffa186c33f0ba90aee15d830c85670acc67845d7817633ca1ffc6a70bad0c963538ebc862f0c5c1ff83251bc51e7e18b8dde8dfb0c5c6ee4515865e2aa424086ff0dfa1452233ca1508ce2a8a106c20d0f3e2a82161caa71356269c50f825f0585159e3fb85668b3703542cd470f954a1ec438744e381d2138a378c37d04ea0d3231cc1490c710ec641786f0870f03741c3411f8762047a406c4d9095a28cc24942458fda2a5c12245038a02140a405ca01038920263f489f910a5201e55684b7091d201628c8858866b39ac19a4801954214443b147ff8c9e1542378c52f0de1090e29782428ff7066410847f98ffa1b0410847f5822e1b8410847f3870e081a2cfc3ab075a07ca1a8c38306a10e1e06980cd0e260e1a079c7e90cb503c654f80f115a203ca29cc59f0ba9137e18984df08aa1b94667406180c214e455147779caa10463bb8e69082106d667181b519c9041e083861d153d1fc62f38b2f0bd11fbe38f871d040d1fae62f8c5d020e1dac54f47db8f5a2a7a34ec69d0669159e31187db0acd166e26487e10acd0b866fe8dfb05c22a9a172c2e105ca2ada198c59b06611f6641c8dfc8faf2a840bc8acf02ed0a261448aa68fab029c107406583d201940f747d39a3e14c46938d3c8ebf2a8428e875e8fa313fc349c6a70d251f3e6998d350a561dbc55c47cd9a86347c69347cb8c2226aa3e4caa7049a2c3416343e587ca2a7a0e0c6ef0d8e08420bdc12102f506f60de81c1156d1f1e04c85568f8b1a9c75d47c384ba0c723e0c45f04dd1efe2bb8210823f055408f47bd8f5a1d223ddc05b08191ede4d68b4f134d11be551846f154e2a8c029845f058e00e41e347b58f2615ec2f147b393022d244c347a7925e18443d1c003066e083a3cdc8030acd068e55181a115a2068a3cbc1210f1b08240f4446f80b611ba3c5c0ef00ba03aa0e7c85b024e073c108478392820d3a3c0cce319ca06ec0e1820e898b185426247639542195c4fd854c80c301845534743955a1d0c30584b68e872ab4255849485f312ac17c474184420842344c23304c1157e49a893f1571110e55484430abd14de29b8ecb0be61d8c344470f8b6609821a0c5370e821d0c7058e1b1c0a1c3a12dc34119a22a8c5508cbd0dca096c66c8cec8d2b14dc3a087430d29174629b86888b3f1d042e843318e861d0419844118e821042280c3410b3d13ee1ff8500861b0ffc18642598682096427d8d52862f0ffc18b45ab87fe16aa159c34105651dee1a0825a85bf09641a082de81770d0405d42b786820ffc12c82b6852309641a083ff052113de1a0825909ed13e61a0825909f10c2612c834107fe0c2470a44fd84b20d0427e477984b20d0427d8d4c89bf0d0412c84de86270d0412c831285ef0d0412c82f6845b0d0412c822c8b47002c2d145a1801616822cec5370b39109e29b842689e314dc27844ff8a6e13fa2ebc7430bad17563a185d4866b1d0419a433f8e8239c419f47778e863aa2353c7431d5516c62db85b9040d00c60b8803102ed090e2d886a704851bc62d886a70c7d138e54f80f70a5204fa0c3caa109c6145c378877682171c7438f8aa30f5619d40c382070c7a042c1334569954215a43bbcb49098d0bfe554837f05fd1dd669982011a691dce1ae834a8ee3297c33a87508ed7317c30e8c5c8b6b30742da8c1e84d72aa4711832f04d51d8e2418eda8ebf1e742a642d584b20d04189845509be151c66842d385a60b5455b475d86920944166475b9bce2a9c7048e0b0eaf14d46f787559ba23762120ce051c0e14d46e8859283b71eb438f824083ab07540ed89aa8e7f13645568a79154912d612f84b4864f1f844bf400b86820c9c3aa8ccf0e8a1cfc00547558566002a3a2c6e519751d0e74f89691d410d06640812d1905096612c851f06811d0673a89411ce51cfe12d80ba8cc3198455447398a8e32f239bc92f0999101e55684bf080d02a605580a9063d08fe11f820e8e671f5c3fb8566833306644d5473184ba0df419146978d2e2a8a1c3c20708c219cc1c3454f9542081c15f864b0a9d1cbe290811505791cb659d85e48e57186430d8ab88e532a7c30a858305d1110e59e84428e4f2a7c30a85830a410f6e2c483da838b21540e288528e4b095411741998332268a24bc4b90932125a38dc2850e2b0df4286470f9c321a567188e430d291c3616e820e8e133b1c76b470799c606cc67246ef9a661da469a46ed8a8e3344195426b9c5638fc72a42418b121d22116c241045a09aa374cdd91bdd1b9e671870519c91b9667181af19c91b8e725833d1c99) (ReplayFast.packedGroup 6 0x148c62e85910c62266e48f8999800a070237dcce319ca1e0410f86fa931f38dc69586d11aaa0b8c37e8d271a7a16bc6f98d511c120aec4858dd90b8237bc1a0498d9a2a236a4c5c005033d00fe01f81708d971b2c5514989857634546a888db9a3e1f4c69388da9303354415d40838106155a4becc33153e311c3b584f692ef390c20885cf0bea0cd419f80548223044455b497383e625c6129822e91171e4c445496f897212742494861841621824b6c4b900c51fee37087fa92d7030404c80ea90ab176c3e2868f8d1e17422a1c3bf0775054e2bb84b102a6150c0bf85e68fff146442a4541955a167c35340619c5a38fc03085411ca9199e33987fe8c8f191c333855085070a0c0f949558fd227e4528897e85230a44184859512a714d46e849518b2616524a7c7dd0f35253602f86969297299c55187f90f5125263f38988928f145c30b8174928715c415f415d86d22a8c108852902b924de262817492631fa426649238e3e248a496c11b0bcd1a7e34f866f10d9248e2c684ea853b0a740b94921841a0982477c36b0aee12c245ec5b311dd19762bd865c8d9b24e43f48852872b2a9453c8394884b1b8c10783f39c960cdc7264395954a22f45518425084609b41f98957072a119c3518a690cea20e408b86cb8d9a13d40cc86cb0e9109066f38aa71bb637bc12048bd88be2a9a45cc21f0bf11e8e7258e4d0dc61e8c24043db8ae20f6a1cac395154921ee3f3889a872b1c841ca47f58a461e0422a47018fc212a237dc6fb0e0208421cac723084610941ca84ad091d0e564918aa3084a108c3fa892112ae1c8c2be813d14d21ea443d825f11ea062c1588395117a22e2491c45f154d2486391857d097e2ab248fcd33118e34d23facaa5084a1c8c211857d123e15dc491892112ae2a8c23386a30fe924ae26284e30a52249e5a182e88feb2a8c5348b5910f61fd2490c72308461094490492388be2a9a490caad097e15f248fc7230846109449c87e90cbe12a248dc21f0691197e32f8aac923307cc48ac02502e1240e08a85e091a3240c10348bf8a3208422a0c32f1c41102e2a0840a911715ec32c890702e116fe70888d10b7d0156468805489bf22fc44584de8a6f234429b43419c2223441a042d5917e222c16a469591a21a522e8c8d10ba11656708859484b3222c45f82588b8338442e044139c22104a16fc88b05bd0ade44588bf056d0a4644588bf052113de44588bf09ed13e644588bf09f113f644584fc8ef3222c45f87788627222c189422d911608b222ac8bf08a9168e45f85a2801722fc0058d071a390f1646883c48817234420549139c223862488c8bf1a09243645f8d029217384470d437590322adc1ba834e921308140d48176920f24e428f85e28cbb24e432e490388c219cc4d149018a32144c10884610331126655684990972125247fc5e304660d12477ca9f07060d121a3c34715d20d3a474c66b136e21d2343c7590d0d238653387a8806700fc01948df8a960d1246ec38106890c2645f8e111116379c18448db9a7e2366685852291af177442948d383f22ada293c52705750e261c4800891a33c7c5348f208b4322fc68285a08f9b34b43e647bb8f762a9a464ca7915591a6e2f38b310bd5099611985b30d360d12097c265025e2dac42c48c7840207f410746a9851208cc1a283810b662a7a0a7c6a9029e2a8a460caa90fc6221a45fccf90e4633ea456caad094a123a391c723154921f66fd88a71bf916d6556887d0af90bde44585b5112a30cc17b489586c22252450c54b153d227e1c08a9e913b1f1476444179402105a44dc9b5130d22662c988978b2213ea44ac38301720d3206bc88b01c6035c6248c5d0625224e553845f050a14f2448c941069d223e4458a9f188e1dac189488d85ee222e60e8233183d222637e8df2910f2aa449c857b099922161ae888381720d2a440c82d105e081a43fc9f9130d21f659084928e331c5c38c820690f719d450a819890f30e9c35341f7869207dc169487789ae209217bc2f7045a1dac624483d942a255c4f7483b907620f42f145518d56154243ac9a916ce26aa439c12d025625fa328c7b90ca121c6106817090330d5440c45f3866e24a42f9482b857634f46a847618ec215623a0c26b0821175e33a89ae8577175c15d44fb8bae13ea171c5d705c516a62eb85a88517175c14542b78bae0ada148c5d705210c262eb83088be71d0410740559d860c9476485f30ba2120c76d4033818601540194625954a29d4395449b89361284413416d905618940b6821090df010418d40638646018c18d4693927214742f145bf9bb237d443785ad1c3616fc71785c31c8614e472c85db066a1a4c2e8486f9bea1d6a436c9610ffd21ae0e5809900fd21a62968e368da335043e685310da1219e26c8a790929219654f805b01e9218e297863e82d305a45a286cc8e17338c3858ce490c3128c115485f93462dbc4d2470d9bf637f406f870c838f071c554484f8a22081a426c0050421071e3df81c6903b2aa4485881c8b0318443fe89ac8ad716042b5484b9bf612cc6fe4849954e118c02d853c908f19cc2a8484594f22a92421c813165e18ca2ebcd5f041a357205dc5d70176210466c40bb817633c2420cce319ca33445808cce88cf119c553463f8b7218fa41cc7ab154920de0948210814f)))) (q (q (ReplayFast.packedGroup 6 0x29e4553828906fa2b541a28339153e0304061859f12e218242a54031873a29e4786803502de3744553837d1bce27e44ab84831d5e2a843728e61197a1dec05d85a1122230cc4468823121a34642d28ec31c6e119c7718d1f1a561b442d485ab0062053c0c789ef1a9233441448d5506560d3c17184550dfa345446d8df31aa216b415d8dd90eb637bc48585c1068237ec6fe80df056a22c419180630be60bc414a403182de374465e8c33111a208c4868a791e1a00d4553846508ae2b541be87e913f2255c2418eaf12722a843728e611d86119c7718a0d05c61bf40188d4916aa27bc144882d105e1aa42b6834f0fde01241448aa706fa27e449c80b1089e114c1b9804b013613ac440821d0a96094c165831d015a0132025c31f01520132024c04906fa15c4275809b063e1754178854b09520724406404991020874423854b025a094c165831d015a0bc40598e2101ad00c653c826d154e0df44fc895712722a7c2d987ad16aa27bc144882d105e0d14053834f0fde0f6c4908881043a211c096803104da2a9c4ab80b1089e114c22880c706e60efc06283bb06de094c05682ca806300c42018171041e009402480630096094c2a1439d94f22ab21b8c9f912ae2d544f742959c9a38842df404d85e20dba01ac16f1ba22a9c56a8de713f2255c2418eaf12722a843728e61197a1dec05d85a1122230cc4468823121a34642d28ec31c6e119c7718d1f14f234ac78686d10b5216ac19c8c49006a053c0c789ef1a923344416882f0d52355419587ef05c6115437e8d1511b637cc6a885ad057637643ad8def1216170434a83411226037c16e899d0482247c44084fb0ce6164443688d8806b119c5538ad502de0ce46e88c33111a29e47868a690972119422b837d13f2255c2418eaf127239847618ee3141a0b8c37e8d49052a2a7c553837d13f2255c49c8a7516aa29dc4f78289105a20bc354856d069e1fbc06180b1089e114c026837306e2097c16580ad006a0dbc09682f1108e0e741904035954202b455b8827040a05e401a8048852b29d45aa8a7713de0a24416882f0d520d3c3f7837104be0b2c05680b3025a0a5442384db110226dc243857109d617a42bf88be81672a844848ab701660d6c0bb8e210c150e764ff888086e3255c49c89ad11a2121c2b884eb0bd215fc28c8610867329a4553837d0fd227e44ab89390f5a2d544f78289105a20bc3f783db11022344339884704be06643a486490596160c10888b1120221420b7caa708ca115c56a837d0fd209d44df834f06be0a7c1aa82ad05560b2c12980b714f227e44ab8aa102de09b44ab81a7104e17e424e896f067207fc0e4839d077626e41de8371082905be0b98149029607cc0e5896f101a0dd4439820502dd02de4fc89571542119c05b84b9154e0df456a845704ea0d3c1af829f06aa20641658827040a097c12989d31042053c0a4814b0ce627bc0f9821b110127661c0854b080926ee19a8e5513c9156633689b70caa1d642ac47c78a961f1a305ccbd0ef602ec2d089111046243468c85a51a3e34ac36885a90b562a843728e370356060c0d38cd1084a0cac4dd85be818b09b4255860b092607241dd80110189035e3bd80bb1222346468f8d2b0da235246aa82e30dfa16842d285a90b5639841a2831b0646035c4ec8455131928364468823121a32f43bd80bb1222346468f8d2b0da235246aa41eb83d62bc40f64a079406136a4eccf0d1c6e0cec7268d4913b1035e61980d7111d27fe04d84ea93fb115468a49f78fb20ffc3c785e2933b2a9c1208e0509f6037c3ec899c93eb0cfc4f2c41100a927664c085be8387115429141539866223465e8ccf06562a943bd80bb0b422444411890d1a3216945508d1f1a561b442d481c31a923554171831712ae119c6f38a791e1a29dc53a873f15461a8c48c89e50f56099c02f86750ae6045c4ec8939154e101413a882504660d3c14f82cb04be26a40a949d99ba21bf46f985ad13b227dc55186a312321eac08b8675051220b441783450fde00a43658a6904da27d42da49f793de27e20e1caa5038501b6036859f0d8a00a41a249f58396167a48cc37d154d054e4d881530c21070e65e877b017616844888c33111a208c4868d190b4a347c69586d10b5235246aa82e3062e119c4f28aa30f561a8c667832b15422a9c6f3837d0e7e29d453b8a791e1a070c6e886fd1be616b44ec8aa102562a8c3d586a3022e19d44ab89f913de0a24416882f0d520d143f786cb124229a413685b507560f241d681cb12312766553837d1bce352455187ab0d46099c02f81170cea347c7308ec31c6e3b8c757848312ae27e44f78289105a20bc35487ef0d9609845348a590f261e3c0538d0b1a26349c4f98d51057637643ad8def121627641ffcdfb1bfa0ffc4558ab893e7263469e84550eea1e020e1caa706fa099c02f8aa30cea15cc08b8aa112ae09d44df834f053e0ab415582cb02e6097c0dd81c31352083c10f861093d3392c72686e30be5279653c8aac93b317041a049d3855a0aac2aa49d18eea1c3244cc8990b29273e6ed8dee8be724bc2f949cd81360ba24e5ce05122638aa16ecdfb05ba37f24e4c2411225271e3f4887e938b18444d449c1889a2ada4dfcaa7049e0b4416549bb88aa26224cec57118662234195845508ea17a43c98d0b0ef2) (q (ReplayFast.packedGroup 6 0x31723fac577121e238a120ceaf1d86379c12087a51bde0cd46ed8e59112e1b8c1f987f492f329a44bc8820933b379c5538ddb11a637bc6e8853501ad25e612f874901360c824bbc2070c46193c4bf4973895a28f4247496f912a01844bb496d8fc21e6a4b5c7110d0e1cea496c26d14d219d442f48e7866a0cfc473492b895a28f424742eb8cea0662160c2eb05811f5629c85f50fa9249e55287110f5609823e9c78102dd17ce68f8eaf10c6344c3688d270b56054c2dd82e308261bf42e18df30a7238242f987a48cf71d4c5a2867a8df31f4c4c046f78dee1be455c49239272144c3da45638af2161c2b141e9895a07a248ac65f16460f52489cb23091d244613a8350921b08b4195490b9c1221aa484c359068d199607f83ed09b203fc5528a7906e5054e4c689f31a7a115400281528c93258438e86490cca1542482c4bf0af924066e888d291f7391472c41bf99c606fc67248d38a0a16846f3859289f7342c68f84fa83ef2cfc2b041f583ee07d416948bf8b6e248a45ecd331a6a080c469414f829e338a38bced113723b4a323c37d068916a64b387170c8d159e06780d50acd0c5e2d4831685170a2c18b45ab8b5216aa1e2c28b0b550bae1e282ea8b83242c2e04895921638c2435c90b1c5d0ace1598910817702ec48842e39aae0b8a431ccef12190f6e1ed8aac8e2708cc45e46a192d62a7a34fc96f155905460a88aa48b371a84431449181921242226c0cf0b350eee4ae83ba837b11340de45438a862a9232ec7130d3d04be32e8aa88237046c09740b5816a21aa31ac71d12ba19cc31a42af80be0aba29fc05f153a14fa158c25f05610186030826a81ff03fc0148aa5112a1cfc2db88be8df7118437d48e79c56391472c85991375236e362897291b31c7c2c687ab078122fe23388bf14ce119c1b8882d105e22043f78524917f2a7c05c856d06e11496339836283d3072c04281e88a1f149428748a186e20eec440482394ce208a44fc12d110522562338029154a03fc49188950e3a22041b848958e7e299c44a867306c62a7c1b880b90ad92256491888106e11f6e1ae86848f7b02e43ed854281ff2a9401480ff0b6e16e423086fb0f0e1e1423380dd14ce234433989050e9103fe4ab8467154a03fc1b843638b1e1ef207fcaa5105a20bc3f7846700522a9453b8b5514ea248c44a846700522a94417882d14ea29dc14480ff1246081c5538ad50f1e1df41b1489596d620bc4168207112a211c339887512f1225644a8487049214640ba489590ea056c26d4363954e24e453383630ce61d2412f87fd11f6239c43a858f0b0e058454f821107060b2c4588779890e156c204427f894e123a124c4870c2215dc34d4093849208ba019c27f0065020e060809301050d8e53383628d3b052c0a481f289f71de427d45eb84ea2252019c14b006515fe4de8ed286c7248c468429d85360a721a6c363069913ae722869c89cb0dac30884e504210aee54f80f71255096612c82ba82a31c442bf40ff95461a8c3d586c10d2e182c33a8a6709d61fec38e87ef0b0e15dc2d880ff0e961dfc0a885ea910727e43f4897e90b321645b5885090db0a442ca881113a12186253872f8b3e123a262ca9f0b1e299c39385210e5e184443a89ad0cda1ff426248238dc2252a09fca9f098a249c09f46c9894e1b223eac3350f4b3b0c757848310a91a3e2ed868e8df722044a782068d97115428346af8a461bec22a46958a5e11e2080c10101e9199e19a89f48c17299c40189650f5113963fe87e709c917ce48586af0669096e12d890c8bab208c48645a19c0e244a2c8c2750e290efe29482e8821b317c0868c5c84831d6c4858aa71c6e16441a0891310fa0b741df82408b2338dc26c8694816f0e2c05b45838f4a150a088c6c50e29043e62e810f022115fe3c9854396aa0982275caa30d461eac33a86ca852b0a2414a44dd94d2297c2da44a984421c3224ec6870ea1114e395869a877b0ef427d445193f220f2227c19f052110566198cbd15422a7c623876b09bd100e1c0888287d70c9476443dd846616cc44f840487b7167c45643bf89f61bec1dec1c30b210eee3898666873b24b42f140c7997a2a845518cd10dca031a01ccdef01ad00a65528a79005100c61448715154d00a65528031155a00a41b984d9155900a625f8aa108ce25a41f583b3076a27e4024882d105e0a2455387ef08c60df43988aa300c61a8c3d584d90d520ce41a28921153e21bc02585ff1102009401380290cde0b2c2b98551025a05e40dd80388677392c726833306762ada1b9caad097e09b219ec1fd028d0ce62a588dc86473554171429587ba0d120e0c33d0be506f6267835f10c100e601c87d482df33b448641538dae07020a7c4dd19c9035e7028912806300c45568a791549031e195845480632a940188467154e13641b880c585121c52059c1c9039607ca023c5f912da209a022c047008a214a01ace4b1c9a109419d8333037900c6552803114f22ab2018caa502a61cfc0188aa7006a119c05940b781320c6a059c37d06e20a241a280b307560eb445083c906fa0dc414483450d5220bc41684a7154204ac53c87ef0f5a124c5aa81cb124202b2059ca7904d902b62cf80a780da245201acaa502a61cfc0188034809b072c362404b8e3e0f6a024cb5513dd00d62338371016e) (ReplayFast.packedGroup 6 0x119422b8ad5072a110c55086e5197a1d4c619888d0a0605bc68f877b0176346469586d1001616947718467154a24e41b886a9052a39841568dd10b5635240238d0b0a621ed40a887d904321eac3d686a1018e2a7c68a80c30bfa263a023cd1f007e119c5528443072a3b8c2d78753154e118c56a845708ca25741b882ad1ba22a843728cbd18662234281816f0ef602ec68c8d2b0da238dc4ab84831bce1fa44fc86a9052a064441787ef1a920c8c37e800b0b4a16ac73089391e1a3b0c6898d270482347c550803f0dca32f43a98c33111a140c0b78d131a4e119c5528443072a3b8c2d78aa708c62b5422b846512ba0dc41568dd10ef602ec68c8d2b0da238dc4ab8de70fd227e414486a9052a064441787ef1a920c8c37e800b0b4a16ac6f985ad1cc20df41a789391e1a2334467832f05b60bc41ad8873117a1f8c69e80c71302148c6ec875b112e170446985930b86225472183991cb20cd419f8055082201842ca8dfb05ba1f6415a85e3008e0c8410681770082052c0a4806d11b509067108241018603043778eaf0b7e260469e898d1a6634d429586c7018e1dbc0c781830fc605cc53b8a75025a147c4c186bd10a222a4308424195421b9465e8c33111a140c0b7877b0176346469586d106461bf400585a50b56379c6f985ad0826118c71b8415111e26344c08dd90eb621ac09e8cd10fc604ac12045fd8dde3aba2dfcdf30b5a104c6ec8def068217f42df8dfb1bfa088445884808ddf21842cf81c911b504f64358c33111a140c0b7877b0176346469586d106461bf400585a50b5637cc2d684131c86173c6f78a9f0ed6311c0bf813d11a6164c37788110bea21b43d188e68be732f4446850302de347c4c6877b0176002c68c85a51a562a84291852704b21bbc36385f319a117f66f985ad082637642df8def0dc61c341a042ad9cc20df4144834f0d5224e46f38aa10dca32f4619888d0a0605bc3bd80bb1a3234ac368800b0b4a06f44128535107e0a7c1aa82ad1c421ed416588bd1a16094c6898d271a7a0b8c18b85bb082635244c0879f1be6382443585fd140a276423a8149024221c22fecaa10dca32f4619888d0a0605bc6898d271a7a35244c082ad1e1a2a7c20a87ad0a46221c44b85fd133a0e624aec443147216ba491c0e90caa25aa48cc941068e2a7a450c37d04321eb454f86a113e5221e10682050a862064391869e90bb146430b85e48fc7063c0c187ab0d4624840bb47d58b72248a3a9c39508ce2a9455380c506e11bfe2d981508b5f1994221455192ba19cc4d54443954a29e455643999d5e38dc72185cf0fa90bde5b68886856f38242e0417f98662a7c623897d0ed6054e44b853109f504f618482b70b4225ba07fc39501fd04ee55683a3097e0e6209cc4fb09ee14c444b403f9546287c37f803f027a0e54552871d0d46255c27040ad8fd2214a053c7e910b900fe55187e3143e2a943d586a312c62ab426c8aa10dfe1f8c55283951dc62a8c50f87ab0d46258c5568f0d0cea15cc7308ec3197a1dec6678cd91a3e02ec005848312ae284c4cc8e3714b2298c5348919014e2a9455186a30fc6287c37f87ab142624644ab899914d2120c55083951dc6258c5568f0d1cc232f43bd8ccf19b2347c05d800b080a08cc55388250a6a09d471082f70656218c68c8d2b0b4a1b44490826d007e2a8c48c840504661eac0a8403f9a16054c17183171a9226043cf85af082602b455084dd07560f2409583ad039600fc0f940ad9bce37cc3ad89be814f37440538371043604e409d8aa71bce00c414a8a750ea630cc0c0888d07fe0cac4318d191a56169436885ab0b7605440a9892104da0b8c37e8df31c1217046a489811bb237bc1a08eaf079204ac05640a795461a8c48c87ab12ae26645348a6314b2120c77189631e1a2ab433a85731cc23b0c65e877b199e336468f80bb00162a846e884e106e2228410e8551154e379c01882950d5229d4685812d186624841368d17111a34ac2d2832b0886054c2d582e30dfa37cc2d68d490a8626040bf8dd90eb60ffc6f785c106823abc26e83ab0792072c05381f2807f01b401f496392c60f0a509c67514ce0f04479885e93332a8c33a811703331d240cc87508ee30a044b843c394be2a8c33a83c30ee2045c0ccc14103311f8e3f184d913312836363814f8eea053a1bcc38306f210124ffc361068d26664cc89ff0fc52816440856d043a152a4ffc4bf07da09b24fac5b102a127ce362833886f31e4c344435786ae0de41a549998dfe28e43f1c83515591f4e386821f10951b5e1b086f088871b4422186d702dd1bfe37f866515591bfe53c8aa482a7342c68f88630d06054a221cd4113321f4a0e3c443038d00e65538de70a6a00e2270c88109c10dde1b586ff06ed1c96140872488871f8c2214199935606640b082108fa7350436887750fa513ae71584ea8cd31eac388866893cb1fd4308410f821e317a332c3950cc90aee07482ba911728144d8898683b307640eb888a93a31bbc0cf469595461ec434a467b8f3e37ca254c4a9109519a633487590cf50a0e25b8282937f21ac12046bd88122ae450289828c7b18f435e45f390961e8c2f949bd968a1d4a4ddca5d14d60f523d2caa30cea045c2b986f7042109067578e371c86173c29c87a504820cd437788110f46396223bcc5f08ee))) (q (ReplayFast.packedGroup 6 0x347c12c44918d66229413d4079915601e2224c12b0f190d8628e84c685bb25041a342d786ce1bea168c2c7014614f214dc25f0a7907fe10c81fe84a30d8432186f083f7104c2e140df85a20b5c06f41f5842e00220f1c25105a20b3a09ec653136e136a06fc1fb03e901d606b899d05ba037c48f88968097256c4b6403b807629e45564047816609fa01dca7900962a7c1c1805b050a02c401d845f0e36191c1a382330182030c3ca84b70ee201d409e89eb14ea279c4ef8a770866250407982a10536011c16740f3927203ca08fc25f105101d60258a9f01621e541428383068a0304119869900761c940aa813d13ce276c10e81350a160984391871f0c1218dc247811f095a04b44bf854d0fc2213a025ca7913f6078c058871b00ea0a141d787950c8e08cc4a383a706fa0d3c4a088430c2225a422f83d909b6194c32682110f5a012c3ca869913d6277c1cc8567101a081c5348491135a097c29941e381621c6c03a8285075e191c11983a706fa0d3c4a0884312d227ec3ca89470c220f6426d81e30d6214443d6826107321fbc406818b14d2277c4d643a585b20b1a0f1c8cb118a0e9203ac28501620df438d8647069e08cc4a08795128e210c3ca823303c601d425689fb12ae0f62221c7ef06c50f7e2d9879507be110a1ecc611130a21ec1ec44438f2a24da20dc131028d00ee01d8a7915590e260d8820e85d3014c16341f7841e0d2402982ce82af106c1b581f6827b055c09e41ff8cee1b5413741fb83fe07ec10742e1839218e201dc4d7007501e64578ab880770a1403c83b900fa00ec0aa8a9e854318ec24385770fe101e6142803b153e01e43ca87ed1272147432d871b08ea0b8203cc05b08be0d1c1c182a105320d1416784330186030403c813c85c3117c41480791409089e3a58b590e9901fe0e5807e83cb0a14345403b94f200ec0f1c4a7074e16cc3ca84d700eb123c3d684428077149c224828509ae0ee403e815512d20e242d98795128e29e43f6837d0c8e1a7c1a789410c6618443d984ad092629a425e89fb12d21fb41d785b30f2a251c4a086330c221ecc5268a47095a1eb4170828508be260c09686530422078c295855105320ebc4b4828508be12d416389ad00be01640f282e9096e1cac01d822700ea20622a8c51d032e21440ca88a5135a079439541e38f5a16cc3ca87ed03c60a642a8825f059915464d689a70e8e278c13041e3928214740cb8851032a22944d681e30e5514ae4a087ed08be0ae42958299058d14ae28e8851114e1032293c5b30f2a1c8c3d685428893135c14283890b661e543d68443125611241be834e8a4b14440ba4449928e1fb44a086330c22255c3d944438e46150a1ccc72304c10e2614284d70e290d0625e8ab685c3294432b89fb12fd0af625e83888573017c02d82bc856b29444bb42ad84261fba155c43f05910906281816f0dda218a101c7ad057106462bf8ed08307014c16b87c882ab0e0c46f413d82aa07ca07fc51d1402220442940b189b229e455640a99272235a036c2e11179011e12f803f935a2d444d44029805213642214029954a00fc1ca8029008e02a4553846314ce22dc459828908ce20bc44087ef11a219cc05788f30e922a7c3c283830a1a01b2057ca670a4902a607f8463154d011e1ca80471406119c552804912ad00a61ca8047015e110c2338aa5154200fc3728d1f197a1dec05d800b1c6e00a4553846308ca3b0c1568289032202a4221839500522a9c1568a39052a02c406080c30ddd02c65528443072a00a45538aa1007e1b940238e3708c61194156844b14720a540c88d491ba232f43bd80bb006230cc446850302de346468f8d2b0da23984119882f0fde379c786844915e60a247718a9f082a1eb44c682e30dfa37cc0a885431302342c1068dd90eb60f244b884990d4e18240e581f3029600940bc8183104e334416d8e21027902a64ab86a90e2a191c1be8c33069e2234058850302de346469585a50da20ad46a482410646349c18b82ab1ba228e441786fd1e1a1fbc1018c490f5a038c1a08981131a34f406388bd0cea02a21a0c28906fa0d3c4a086a91cc23b8c1cc4203997a30cc446850302de1dec05d8d191a561b446a483230dfa002c2d283170d520904693828906fa0d3c4a08e611d863b8c55083991302263469e820309bd0ad655086e5197a0a24501846312ae1c54619888d0a0605bc68f877b0176346469586d1001616941be834f128202c43548e6109063abc7618465015e3b8c54f8c47082a223c3b5898d05c60c5c1a087ad0e221e4c2bd85490c3e294430b887b05690d0668582ab1ba228e43f486fd1e1a379c6f985ad0682347c2918cbd111a140c0b7898d1cc2149c40888bd0be60b6c71043419bb216fc3ad8def1c42170446688cf068221fc33187d910261842054c0ab12f202a2101c203021d0e6653a8a771bce37cc2d687e90906255c7578dd90b7e1d6c6f78e210b822334467834110fe26cc4fb42b592460842156c395008e280c2338aa50092255a120cd131a2a342c06387ab02a101b65338957116622dc1258b6d127213844178a7714ea1c742a8867311a223cc47587490f421df43bc86450491011e2338aa50b5e011c4598395116e092c01f88f711ea255c553846311a20334270404792ba3c346f3803f154e118c2418ec306fa) (q (ReplayFast.packedGroup 6 0x31c35187230f261eac34480dc826f072c05881371866137c62f8c5d021a18c446d4137870602e41cd40dd89b212240e586c50c8d0046553801104b62334063888d186612245518aa101720e0c30680b3002a13641cd40118022003400a80b28023004400780170165004626c848500222a940ed8aa50e461104387878f0f322c0c1d880dd019a19441c087b90cea28544338a7712ce29a431e82eb033225e44d587490ea205941d0852903be180c37581d5026e2ae455386c506720d1c3b8894105da156c23e8aa887632a9c362833900020ec410344418d462a920edc6750882076c534826c86572234195465d8f2615ec528875e8917034407a4489801e005c0594485954a004442280b106e50e6e362834481031eac32e876e80df1f944da86aa80230204008800d091201bc1cd88cd0baa08b462384850d8a2a9a242c54b11b90e6e0408011091201bc1cd800d0d8a2a9a1cdc339082a234211ec1af0dd502060408485091612240e58725154a08f41cd88c504b50e6e5528489119a0e6c06386a308a10e6e4468c33045a311c1cd850c918b1a8c2284081890a12243918289010212240184081986622342ea88cd0166031c20a80010102237c62486510702231446e48df986622342ea88cd018e10545528cbd1542137c62f8c5d021a18c446d83d70b621e4c351892691b7342c6898d491a3e349c4c0899b1a791a2e144868b154d235e66c816e91a3072c244806f02222a9a467cd49064523366a48988914b2a9c01080231149232e4d38b711349202e28e880a918f2a943d68542918b038c18d48bf9a5635021b0ca0106c122c6086899a915f2a9c12e84bf10de0ed42ff88371157009c29e48a98afa19d453488a792ae28544d54861850a2182452c37d0de104c609881a48bdb15ec2f6404395421b8c1f989e90bf2010c3eb8555025a281a12cccd115462a8465e8258913f0a143f843f192d219dc1f889a68baf28542eb48878c2200fa40cc79310310956553825510911a5634a8aa28a9b153455045d394f22ab2258c5d30b9a12c20afc7ad0b1e057a43dc66d10e726dc4ab89a690e32a8c09a869588c609ba118caa30cd61a52049c231012521b628986cc8e0b06bc3828aa08be71f9410842e9954e0d2423182e90be507c637f88d083db07b40f884ad113d2186144837090af2a7c30d89450a411aae4c38b4b13050aee3d882ba87771aac1dd410382062a7a40fc467103d09663728258907f285447446f1954e09d43784837812a00ac0f9439792720e5a40cc5750d3510de21b845f08651fd62fc836c847308e43b847f186fa1e0a2a6c51d0a991ef63b88aa686ff0df41a7432d8a262022155c6a315460aac34c8aa08653119c3e4408b9552022c19641e78652079c1bf47b78b3e07cc11bc23712e11c9605983b704d905063a881410e91158e343836b0ac60842237c46f154d161e4b2872487830a342a9416995460f042c38a670cea05a408b82110c221ff44d7475d850a191a2f9c75d041d0da65518a1506d1174601d82ab1541173e7158e450b9e14e42ed85f30ba11ed6208832f1ca91ece55689130925029e49c851d1412029a3cdca69097e217a3c6c175028a20da3c0caad075e135c1b947798ade1a6a131c26310b50d0625c834085ab0b5426f8aa084ff09fc556474b82b2050c3a542b38566338c05d877b197a32ec57f8ce486df2aa449d836e87bf0f7c55041c7955224e40e3415782ae2aa228dc51b154101d603a8aa6808f011c556476f93ea2a923b1c86115591d7e07e89228eb708cc3de42bf81ba0afa359c0c90d6502360468aa88803072c20045af92b616ba101c203153d0aae13b82aa8307060c55343d587aa2ab23a9c91515591d361ea8aac8e8f241455647259166253a303c2890c0d1c1e4de875087fb08641fe429b871a0a6a306c2870c191bfe45b88be848309042ea42cd89ae09f4484401d803a00641c442938046007c1c4402d812a00b4149402f859a00bc29e46fb8c2208443fe87b68bf717ec55046f5948e293455c46f186921bbe55382cb15aa0b32376c9fb07b11b5655680b30cbd13461d3843887c32a84500851d07c112462cb8490857f2a8415f8a0109a11b461ad8353104d160607d80f7142a1602367c14d1541192e55382850c951af6550879d0ec5192e22f882889a3192c3af422b89a208aa0f3c8c7024a079a131cb3110ad06ce10785f90366098a359c82f049618fa358c21109661ffa322c6ff154918e60ff863795f60672046c08d065b0cb417e427b954e118c02d827b1091061e55087950d1a061a30fca9f071603b2303c25f0a7918060588aa48bfb1acc38886128be73b6c76487c5066a0cbc72c442992ce285421445bf922e247455c45af8fbe1e6a2cac13913a2225a2bfc25f0c0d124672b8410863f08140f7427b96260b12033c491114609ea02ec06700ba0c7a2b3cd131a5a1b420d8c6f503622a8a2abc2890689154e1198344808301041a2455186fa018e12e80628a67147450486ce8a572ab425383a3091d149e49c87f48a2302640784449810a1122285c93908e9131e213840b01620b02200c0870aad0e266718ce50f022a842a38aa30e0e0e221fec09b0c0203aa084c8270aa5014654f840107fa014410a810901dd1156142826484b322342808cd902de0cac22a898d1a16) (ReplayFast.packedGroup 6 0x125204bca9f012e041c07642c5846613ba0b0c7b70589040628e8a9f127219640b080b90201069e550814d153e0e043c581de81972a7c06584028263069c098455f89ae2372269c2330b621f0440a44a19552388c2e7449b954e04d434a448b822a044c0b0445d8c5620621bdc6570a65032e065848a835b121c3554105894206a40d68a9f020a126c1a084d308b9041654f8097020a0dec076427b954e09741c5827a87f301a40f943c7829a0f1a1fac3f507f216ba2adc5a31559005e2d08ccf1546311c619876b09fa005a288c3af1389143e4858757103d11be68588d0807300e448043538a5a38dc71f42f9811e0be2138cdd10a0a234c40f85ce83571e4c3bc40738356014c039421386a60d6c3688ab708ae0db20f2c6cf1a16159a0efcaa7050a11ba0e6ca9f06fa05542a585110d8905f653c8aad097e219a0b0c7930bd9013655683450c12013413f40cd83ca03340b0817c80cf299c03386870ffa232c0e6826282fb05f446c846082fb1eac50a867514ce06620b0ca7714ea07940668161016228541be88610689058628c87ab02c2299c33a8a150c1608cc2a1817d03be236423041df9356077c13889b10abe21644ba88d90495058653384f48283017c45440cd8c1603342d881e514ce20bc2cd8a9f07061a8c2878675142a1eac53c8aad0162156c289882f042602cc0a08199050225a44eb8891038a214c10887ed02c2095c465455b8a2620bc4fc84510d9a156c55441e594ce19d450a860b14ea29dc058871f0e3a1e1c3bf87ef110207942cd8513153e0e0c43088a7090e22442f241e591021a8c31f852f153e07942284277874e09da125c2070496211a3aec4d70eb91e3e04c819a8e93376c2824537895a14da0f1c46300b60e0c0f1458b912a2a9200bca9f188e162c00b460f828215743a4443f9542053421f860e886710fc21940619c6e0182031c4bf00c51c363868aa68e7309542e045838b661e3c2c14485891a121465e45a1999e1682162c81f04ab379c6f7424d849a2c5c162401793fa1ce42804015954e005c00a86c504a91236246816f10c6210419545af8b5e2a8a473c4ad147e124a46fc2110c22252246dc8970712070a468c6cb0ec21c92466ca9f188e1dac27e48c582de1d1411648ab83861d1428148a980b611e244ac795088d02de25f825d016d15e62bc814312721e9a446c32309bd1d8668f81c28e0726dc38187608b4702cc359422d845a05bc43188411219168644d8cd910c6121465e890c825f04bc55442f78a0227f465e85470b4232ea097c7e914a20bdc097447d8b4611f243cc5070a46169436788aa90d71d1c45442df91360b7a40fce0b10d51e7e70588948b83382c2e040dd8f3e03723dbc79f1be91bf637e80dc85c734fc17147259a7e2602159c2b31a2d14ee1598d1880170acc00540bb8176345a291c0bb1a31141e05d800a85ab0b54283450385aa148a280c2d51a2912364468502886f2234280422d845a140a0f6c53b03d904d657c8aa7052e04d4362442b88561232040c081154909de13b843684f309e43db438f8e4a2ab20ceca15033900261c780088f4f1e9c554416d82da2a8a301c603154509ce50a881e846f09cc11b46b390f22ab22c3ca79155915ae45b856a857f20b42c340cf819e1aca069c0d3057d012e459804a916b2a9c13a829688fb169423e48ab86460a2a23ec47d0515226e11685008d9f347c29888be8c8b2a9427cc7ad0c8906e61598d0b0016345c2d241b780761b3a01ac035036e06e419d415389f2054a3f2caa10d020f8440582108f8f044c481419d84d2119c551819d15f6207a31ccaa3043219dc31c4797811e12ac224c1c90f2d003600a800d0166112210bca1100cd002610b84bd09aa00223e0c94106950f9e1f3814688bb11741c780088f4f294449847999c6e09aa3afc51902361782340c51d028916863728aa282d72204340416382c605ac26d452786ce149a078caad09ae125202eca9f012e017407845938b42379c2c9472d912e0074385899a8c6f118c14b413b955a129c09d44e792ae139a2b2c9b10ac911a6554808708d114de51f87b2895f3abc75b80b10a6d08ae257820b06b608aa219c27d09ae10ca319c01500261f1a301c05b078d17a639685e88bcf024404285e68be7392c4928e4c8bab22d424745af8c6e09ba2d6c3b9076e152a244c3ed0911156e1428aad0cbe0ee41db815489ef1b140aa44df9bce2a9c06e85bb12a61bf2246c3b9085a0ce2244c3ef0a7909061208cbd0f2a2a9214bcaa706fa0a5a120caa7154a02c4120822d188e223461985df0bba0e0c05c8885080a0d14554828910110956553838304a9028e553864b050a0e0c02d80a308190c76190831d013629a43a444859546333c2a388d688fb159c191445993f21f7c22c4441905a16ba20ac9410d0905b60a687c082cb05b40b285f3130d0ec668f84f68087392c72686e3084a1e9c0018042874314743ca80f30a16220215ec46505790e6e3c7879915710cf63f2889a85c324e43f4863310ba059c10841db955a0ecc24641d5805622aa09bc3b505c104460d38125067903762d68de71be500460088c47045a17544668aa5091210540e580b102222a9a008c011154d031e37f82d6802332f40088c49045a17544668aa109122a9409b8011189208b42ea8aa5119a))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa41978e371c461dec11688790a461b3c1918dd10dfa104c2e185391d86347c786890d13fa1be46ec81051c86396419a87c507f61a3c4808ed11da6064409c89c308ed011e53c8aad16aa13645538a9f07161c4455080470bd60de4202803304ea08643be878501820d3c2bd82bd12820d541af80f5073a147c0d38aa1155a112c13c859f0292048c24c8108808f29e45568a9f09b224e4553805b0f2615ec10b879316aa29e455684d91a922a9c54f805b1dc619744ab83bb0196011c50a89270b6e1382023caa10dca32f466880510ef6312411688790a461b3c1918dd10dfa379c444890d13fa1be46ec87391bde1fa42bd8aad153e24e47308f0d1c6e30cc3af81f509021e7c2e18e430bea0cd419f80550822395471f8e2b1c42076420c80c10186167c0234419955a07641c5834506960a1c17a80b30c661d8a10bc7e901961d7c0d3ca510f26136453a8a7712ae271c1248785042d038626585f309d1032e49c80cb018a086440485c702a101465568a9f0716016c12e84bf034e0144070831a83eb347c4e480d703ea04e407c84188a2b18140d1450581821e3a274c6f70a29134641388328983093c45244bb85122814257c56f03ad127e31885e881fb34d43b48d328043008c010870c81cb0394074884a803703ec07e884a8033006400d870c893b21341c4443393fa352437c43fd9ba22404282879e847710ec1fe823a80c3018420844198fd612a21fdcf0d15521e64208832500aa101c25743f98232044c42843c1866a3c3442a43a3941627c42b242c58e221d6a0d6c14d086501761fc83c100160b1403383a3108a0dca028ca9f154e118c0d68383074602dc25f810704ba04d43e1868500ba127c1fd80ab00a10fe6388800b0f26150a1edc637154d0f06388806712ae0f041ed88450d5227e41dd85b10fbe1aac3c0899506e10f6e00587930a850f065548067074612940be40678162232424e83db0016019c162caa7042f16dc2dc862314a21fa42d98a9f046624e453a89f910fe08fc416875d058a0dc410b87111322264c3a84067893a21142d98a9f0466019c2af838107820a3c2ad4067893a16cc1ed85b70b72118453a8711153e08cc49c857b00161e4c553838307f208743398405052a237414086c50d0a07340688a770f8e0abc2a284190976299c383806713aa066225dc60f039613721fcc49d0b662a7c55383db0b6e16e41198939001616c444087dd058a23741fc8287055e151420c84bb0b3e27e42d98a9f0b72031c16280990b621f742db888108c229d438882331272085c309855d080215e225dca9f154e0e0c42282330099085e024821710b512862db85b90a3a28043f9882d07ba0e5a24ec00b0e221e4c2a143db87b629e455643db8e222a9c1ed849d04661d7224ec00b0f26150a24dc25f110d0f6e058800b0f260f6c2db854288131e4c2db854287b72a9c005837d093608cc2d985b9108a0f743e0829508c212844fc837108120eec1ed853f0b62151426088bb0c421ccc4cf89a1093912861ee800b0876299c33f89f906e20eec1ed8a11141616c410887df0882098c47c88a314ea17f224dc00b0f26150a24bc5931c55122e66c88c48877299c18044098da61b741eb84e087f3046440243db82321ffa138c68704e10f1e4ab86ec870b29a447342dd850a135c26841b38c22087c0d942b59ba20412027ca9f07061b14060804e84e313a410840eb81ae1e7a027c04f01d508fe3f482b4847312a44a84213847621ec2c6843a83eb035c4e4887d047103d64ff80f483af1c4c07a41ad89760e140fa41ab94ce102440189ad02c3232c33b819c829719ec28741318dce067a082cdd902c103d616e85e2812f27f4365400b81621eb45aa805f04321b6c07a8aa905fe29e40828a9f07021a845568957154e27e40a588850f2629dc53a87850016052434e86c503b2094c29e846706e20eec0d5400b9a921e1453a8a7700be086436d8aa905fe04147718a9f0702120c4ab81a71d86379c5538f0d13f222146198c491cc21e4c1dd800b0f0a255c10c8aad057a2aa454f8381110a1a8425281d91142003c04b83ad07b6218424c813110cd002e757800b08ce0dc40d5c4e10ade06ac0d4c83b0359002e7118dd119a2002c44d8cd9118a14ec2d283c50d9e0c8c37e84131112347c3728aa900e20db40d7837b197a24344fe86f91bb2143c6f78271094204e406b81a58fd61c32098ca69034904165538aad153e0e04350814d03be224c1e3875d02da041412980c307f2201a04bc131075a0af455484a5153e0e04233819d03ae13cc1b68069012206a424b869b0426025c11f42ff9542195c1c94239833e04e20d2c34711ba1b440d2867700d2268c2bf854a83af04c41d68aa908ce0674279836d00d2075c17f41d9875608e20ebc4970da1069e54f83810d42126c00a869c829703d45548825154d03d63d680f482031b1438a40f58db608643c9805f12721e14245895714a21fa43d780cb0b361e4c2bd82191192032c4838a7902022a8454f83810d4204ac07a814b0d3a167c2a08aa703ae1dc41e885fa81eb232453c80cb153e0e0435080f50186167c2a0804703b20f443de40f5953e0e042bd879301961a6c04b865d02022a8407a829508ba069c1088371000a119c3fa459b90fe29d412444ef94f22ab2083c4bf0746) (q (ReplayFast.packedGroup 6 0x16420644cf81221b22057c7ef015d05fe55087950b6621743f2401d9ba2379c5538021003a0a4c373870b13361f4c44c4021988e379c553817f004111de71b8dd11bce2a9c1c38e4b1c9a1b8c267892f095220ac1b64397905a0e5a1c5cde70e4a1ba403a40199c7e00644e5410d92722504046406d886e342c05d8567117e11dc09c40059a1631241168d131a4e2a7c619806d10561c94002891f021a140a026c38b155a07642ad8345009a0a1c2cf80b30a09156e55680c1018602cc3b1453f8272344a138c393154206b435a84d90aae09c428d87e48a77342c29d41b59a1608b46898313042e234441581b51179100655684010ec514ee365849e8a2b0c64249406d845a344c6198d2710561c9407e806c8a230c5424943c38e422a8c3d583c28a1f02ec1624177841a1e540bb41539892342c6e88dd91bde0ff402884fb02a6035c62f8c5d044218ac425450191a6035c0a9850109f5069662481a5153d054e6e88dd91bde054a283c7ed0122235417d43e58b0a0f92227c3830a960d121b1c72306c5054e0a98900834b11c4010415381ae06940a940219a1630cc4a8802100360884408844e8a03088400d819e89f312a407c819e8613191c06180c10ec50086685895100420064386891f061113a6485850f0042006448f882a86131fac18444e798662332085c10b13310a8e551848101c20a8a267c32f099e2aa21f9cd0b0dc60fcc26788da89a7342c2258d13199e2a8c5508cbd065611aa15bc2b70e7214d43aa44719a1630cc19581c308e1133e07e88110f45131e477821088133b0c20444c18042006c35744bb873605d2250c051070d127e3b082e2829f127c0a741c786d6071a238c59501ee11c20a7cccf154605fc0a78896893f1b1c44b43619d720d8224ec675114d1266241835e80db067c281403981ae00e40368896890b234441584fd08ef043448f44719a16225c458815288d7347c693882b141a2342225c437090900de01b824c88732a843ce81ac885b08ec10743c9879e0f242fd437b913a3b8c1bd442b803227a41c344278d221142203c4070919106677184fe882f3b6c2784411894a1cba193c95f064d102e27883c1851a0f02204c89d090610221b6c67b1bb202046f7853901ae176c065836c86f30a3c3bb83788813176c1bd437987d60de2203c74511ad0f0613c82c0876338fc07289ca827308b43a28138870f170c352853907810dee14783799db60de4160436d851e0cd41b682c086f313fc13c436d8fa209e2192c3250bdd0d861928eca86bf1f142f7434b9c8a396a17cce430b950b7e7218e5a85ab141c2d342c58a0e1692147cf0d0b390a36786842684f33c34205427192821cfc1a541ab92be06aa135c9690a21092e230824a820f041c556425585f22aa20f1c27503c509261db842a847713045534017802e2a7a084c653021108ae2c18aa4842f06bc16a41df887a08aa0a5c14b154d06be2468500835b0d8455041a794ce08ea0c8ce4b1c9a11ac48e847082df05bc02383bb0dfe06443c987110eb61b5c553419193f2220443680c682df2aa439f835d154e1a143c982c482730b7c0b7413592ae27c450580488247104c2e4405d8a32127a023ca79154e0174556804709ae1c6a07aca4904e1017653c805d09f22a7a02ec0470f021c443c98047155a135c02e83dd07020b34554827d080a030c06084b70af603d428e8aa1035a0e5202ec047155a0174119875d154d017602e851d00ce0e040238aad09ae1e4c091878311fe15bc28e80cf08b21fca091c6591552011c55684d7051e0a3421686d480bb011c556805d04661d74553405d8a6235246e88c33086e141c65e848d0a4616941e28047154205343728ec307022ab426b8f0d1cc21e4c71b89ed13ce054453b8a7513b627ac463892704323124668832b13fa1f3419186fd00ba0a14553405d8f0619f402e8047155a157c06180c1096e135c5508439154d0176757805d09062aa4711832f0df2104c0828dd90b86390c29c8e590bb60cd43e28ec91db6131c2788ed71d8e3adc208826b1202225c1d887eb03bd0426336870280bb294412489c6808f01740238a79155a285434c8791070e249c3d5876f09b21aa44b2841681a31b9c385849c80bb011c02e8a79155a2a9c3c882c506fa042455484d90d0a1c443c884f9094203442a1821910c9042626c877280bb29e4556804700ba2aa426c810880bb0bfc55380470f220e1c53c8aad09f22a7c28e84d900ba033c09184f9153e016c1be83870e221a643c8851d06f606bc26c88250976139c26984670a860864450814906d9048e0008281095e081a084c4a10cb1032e71b80ca81ab0d7c267834e808f13e402340cb8bea014472140819c6e172c2e18e43065e38840824055942a0baa028c2550f3d011e5aa89570776011c50a80cb0101011e02a8eaf14f22ab426c8aa7153e0e2c0238aa9110a30cc4128e6114ea29dc6a4805b18922a843728cbd1dc633440288463097e02dc3988015026a1a7428a40cb81aa138202aca79155a13645538a9f0716011c5548885186620946e88e6116aa3524624871115421b9465e8f0d1dc6101c4ab83bb00aa334450a87ab0812138202acde715520cbc71b8e230ef608b443c85230d9e0c8c37e84130b8624344fe86f91bb204146f78e4303ea3964135866680a3) (ReplayFast.packedGroup 6 0x2ec246856706461bf42098483142a21841848eaf04de347c002403799a20cac2378dd9020a09bc2428eaf019638ac18486a70b6a0eb41e683ab1c7e0a240e6802906f219e472589e9060e00da07ec3351c56227471f8edb0eee00ac20540d9849215f4534875d0186030449c838312ae1eac33a87a90856181c33c406d80720cec71b8c33086e342c2878dd1003a0abc6a483c50dca120c7618aa507aa197c1978d1f00da0c8c37e8e61009a09247578ee31bce22240878cd1080e344c69380fd056e0e1c06c8104821f29a4255838312ae27e450a86a30f5619d4430804904ca0d1c416882f0fde25e449081990ea20bbc00181e6807330cc21b8d0b0a1e374400e82af1a920f143728c490676120c7618aa5017611ac77180cd1bce33442038d130ace0c8c37e8e6100722aa4710852d082601dc65e832b08de04142428e2b11f60de468f81a50b3103660a98e23197a01de31a83a080730cec32f83d50956007455282af08d639846e88de71a9230cc21b8d0b0176033466884070ace0c8c444850f078a1bf46898ee300b61b94624804d0d3e0cbc28a8511097a3abc68f819b1a4e03f46ec82b700720a24430802d0d8a119c03581a30b5e1b4434280d918ba13f4455838b00a2172429c8409066a23ec7158e2d1c4606440d240399bce37bc68f804d1d5e0f5425e832f0d3e12ac7308dd11a9210dc68580bb080e159c191888900b631241c1853d05b60d1c22b835b021e0d0427e88ab042a06fc01c861f07fa01dc2e481eb0a720bd42048e2309d511ae157833b05610db632f85ad06890ac6124857d062a192a157c383067627e42418ec3154a00746e88c33086e342c28780bb1546333c2258a150d461eac33a8d130ace398443086970d8216ac27c83090fe20d143898eaf1a92030406183230dfa10ac771883d1bce20b441788890fde0abc2c58545197a11cc195846b056e0db4137801b07aa0ac43cd442b942a0924403865f10d624b42568aa90c22265c3f4842a89f3033455144859ba237646f78d0b1866140219dca79154906fe34f83d505b612f468f81be806b053401a833b042a180a234c7e9148e26cc43f442b8aee1d2c26643bd8ed21b620dfcd0b156e22f40df83bc833703040cd44279bce2a9c71b8725071613a46ec80cb0b4d0cb671b84831d861c941c58dd90196172a07ecc49153e342c619848511a203f4415426f86da039413742959c422aa42418ec30902212c1c3890b1112379a137ce21155238dc1b68105085509a655489390fd227e433c885b06d607443df84cc84b324e44af8961040e220419642399c9606c672686e307e624bc11c41af8e4e1f2a0d6cdd1071601442e4853908120cd447d8e2b1c5a388c010819181e632f2086c0f707f204fa07fc2890fe22a9a00bca9f0ed6311c6198d130272005a068ccbd035e342c235825880573adc2ce401d89b200ac1198aa1003a2aa414a80f2803b00742d184ab0f6500ae00e85a315422a943ca80ff0ea62aa200ecaa1154a0e4c326801d0b6608cc2d88a9f0fbe1634553401d8b462a9455083930c9a0e84554865f0956388c73084831d86374461984371a16143c05d8cbb091a159c2d5854d1282352419186fd0826173c7718aa7082a00746e88c33086e342c05d8cbb091a159c5528aa1072619341d08aa90b46197c2a68d490646173c6f38889154e10547718e230a1e16ac37e8413126a24fc4a08e610d321e540d683e109063b0c06180c1068e10440168289106e21847578135084e29dc035846704d233440d0826f065606c407380d90fa6312462e8d1f0b2a242c06887cf0b36157c1b68e2d032223ec2f1401d988e223c06881050056379c6e88cbb1866223c62380d11bb237bc21b8d0b017612342b3832315420e4c32683a11c46041449a893f1cc21a643ca81ad07c229dc0c88a9f0ed6311c5538ee31ba230cc21b8d0b0a1e02ec24685670b560c8c37e841309063b0c0868d1f09f203342818e2b19a223ec00e85e2805738dc19787f1070e00ac7578541079a11a22f1c59906f1173e2a6889f154d15362d18aa515420e4c32683a115520f5453486990f2a06b41f08957141214742f286810252184410887e5032a27744d640ff9542147450483971272178c4a189390fd22a84504851d0bc615342b8864d01fd172e19a8741113a171e75b8edb0b3a102a2d3ce2b1c7e0de22d2c57709990de619a85c9067e176c1bc45a394f22a922cecec309061c222cdccbb15423744148895105261b9c3e945959a1632ec68f850315421cb427d458d8ada105432d45858b66231a2c1cc33188e139c455457f8b661e544a340d198660342098c1d909ed034618987eb1a1630cc65d848d1a262a84468813101f60342098cd0b186632ec2468d1315420c4c09888d081332ab41d580b30b3e026420040fd81fa13f22bcc2f3068d01b66248a9f186610dc68580bb0ace22fc036813901fb03f44c544a19bb20adc1c584a0815f0afc05780c68acb081c3f7866f0e0d157e6f38dd1000a37646f78c491a1630cc03a84f90fd6140a2aec137016e07ca27ccd0b186612346898d271ba22a9c1c580d70a06006c27c4297954e118c02c8287052d14165538015050a0552189cd0b197612346898aa1042e0c4c28244cf90ba198c10684ce8a0b20ac3ba8d0b11a220ac36380d0881b))) (q (ReplayFast.packedGroup 6 0x58c240803680eb38840828aa91d8609bc1bc8eaf090213743704073806a2aa4552800500922a7a036c2dd1d5d0126039882f015d00d6685801d000a005c54f876b06763b0c55280350dca012414288611dc62854668806d065e347c2c18e611a9238dc6e88de7186610dc68580bb0f9a139c29d88890a1e16ac37e86cb090601d2039c9f902a501b66858aa50676001454f80350092218450a8cd10ed6347c2c18289050a39847718287003a1b941ea84ab002e0cbc28a830b00da197c25583cd082210040438343060501b67578d491ba2379c61984371a1602ec3e684e70a76222428785ab0dfa1b2c2378dd9056e06b2024c01d154a0cec0028a9f006a1b941ea8dd1186610dc685850f0176005c3e685ab0b661dac4ab89f909063b0c0368ee31bce398416d80731c6e0df419784bd069e347c6a4835b1a4e0c8c37e88890092379c61984371a1602ec00b87cd0646222428785ab0dfa349c1978e370dca2a7c3b58c4709063b0c1068795197a223c0da850303220adc75784270d920bd47114049918e1c7c38e88810092285466884e70b0601d6237838b1bb20adc0658051084e0de47118e3f00ee38b465e802080e73744552806d1bce342c00e8005002e30cc21b80bb0f9a0cec54f80350dca255c0668cd109ce14ec444850f0b561bf43658e611dc6197c1ea84ab0ed627e4761837d065e144418583451a3e35242c1838b08de376415b805100e601240d684671d5e14f40ea83cd00be10440678087015e0bea039cd1f153e1eb42d984831ba220b441787ef015e150c71187951c5632f447d80210bc501b6552833b000a2a7c01a83d514d2197c6e88c33086e342c28780bb003a005c3e685ab0f5a16cc3b584831d86053416e81df083e3abc0368e3706fa1a7c19784bd0fe2347c6938e6105b6209c6a483230dfa01cc6a48e37153e1eb42d9876b09063b0c6e88d0b00be1ca44f580d91c46104c2e185390bb6036c03a407393d6036471184130b8614e42ed80db186610dc68580bb002e1f341918d270fe20df416e8eaf08be29a44ab80750e4e01cc14d87a881b728546688de70b0622241964075953e1dac6e88d0b1bce01d44448cd10b060cb206cc9f900ee1b3428f817280eb255c4fc86750f520bac3e5825f01d21ac43774073829a29a44ab89f90f92224c168825f10f61e6c01f8677136a068445c86b080db00145528a9f067612ac01a83d514d20df41a28511153e163c22f87ad0b66255c29e81d500be0ae440380cf02061ca447888fd0436185c3088441072100de6f384831d8613a41c586a501f900d61ea8a690cbe1eb44ab89f91546285435186750f52218423c825f00be0df429e842302160122002c33b13f2120c7618aa5003a374461984371a16143c05d80050b6600dc3728d49078a00d45548e210fd224e403b8cbd091a344c2b383230dfa104c036869f00ea0a24142828710c219e436682631dc6119c50a851f1bce00246688889065611bc3658e6104de3abc35385410792347c319820d041608140e185e705ca109c30e807313d101d603680351c4230cc21b8d0b0a1e37446a483c501762a945548077197a12342b383230dfa104c689833b09063b0c03a833b0d3e00d455487e9006e016c00e8aa5000a16cc1c1895713f2053422f82dd08d203640048249068a0b244b980e7087a0cf4170888b0c06209c1128a77073501d67718e6106123abc03a8d1f1a4d01d66e88de7111213a423b406d806a388461984371a16143c6e8801d006e35241e280bb154a2aa403b8cbd091a159c19186fd0826344c3728005067627e429682b11dc603346f38cd1065611bc6ec81051bde172403682890d9a144c057406d9cc20c24757853908120cd447d8e2b00ea347c0e14035986610dc685850f1ba2007401b8d49078a1b94002833b12ae27e42418ec3154a02ec32f8e6100723b8c6f38035003a00dc552833b019a001406d886108ce197c1ea84ab00b61a7c25e8515033600b4362806b034616bc36880e70d0900d671b8035065e01346688d1f1d5e101c689856706461bf44448191065632f4036841501fe1fc408780488323349c685846f038612820a9c6cd0a2602ba087c0c101ce20dc035819c81b72a9419d8039003a00dc4ab80050b1e0f5402d87ad070627e416d8345068e036c073835b14d212ac34f84bd0a22209c29e846708ae012455b882d105e081411187ef03f21d3a036c5b30a3a1e540cb8459118e17dc06787ee80730e0c142836c806f2a9400287ad0b660e0c19d895713f2120c761801d1ba230cc21b8d0b0a1e02ec551844b142a1a8c33a85671cc2218436085730b56379c27c8a771c6e0c243f883451a923abc06080c3064610ac37e88891dc6012453a8035155238840b180e108260a541c388130fb2242a01ac10f07a9001619d84831d862a9400e8dd1186610dc685850f0176312415786e500b635241e280391c6e01b45548e21127201dc65e848d1a26159c19186fd0826398401b8e6100da388461984371a16143c6e8801d055e35241e280bb154a2aa403b8cbd091a159c19186fd082600e471b805b0dca312419d84831d860a1422f82dd049200247578d1f0592001421a843d1bb2041404085390bb60364668803508e21a9448080fc806f3b8c6f38889006e39847108c33086e342c2878d49078a) (q (ReplayFast.packedGroup 6 0x1762d4871104250166551871114ce1564180815f0e0a08643018a9e802f0014043812f006a2a9426c801701da027a00bc005010e04bc55284d9013e2a9c4b48005006a195400b83af136e2a8c22f8aa50f2613644fc89830fbe021c04c806701f203a41f08b5500ba16a40678719040e086c25b805904c103b60978969107e136453c8752813f29e432f40998f0e1e1421d4017954600140438035154a005c3c38aa7046616cc54f838300b6069a00bcaa713f22a9453b8a7516aa00d41f089691546001432a80f901d21e4c26c89b70b5218b44c18a490a6e20343ef806714d2033c38c8207043615bc41d89ef026a119c2298a9f00b6098410c8639002e047c4394087954e00d40028aa509b202640028aa5008e00d455180f901d213644b4808709b208cc3c487130eba0a242284087810e0ebc335805c813329e43888047154615f4534875909e9021e0238aa316aa29d453b80868073071407e4035806a00e442284d90d6500e6553803513ce2a9453c800509b2026454f80391552294404f80fe81331914002408793f21e4c22883d7110215bc0d4869a806b2a9400282ff000a2a945aa8a790f2613643228a9f010e03b445684a507560eb4249854b14d215b401a8005010e13645528a7901da19145538265050e22b41d68a9f0756152c04c403582a2249c10c8aa3008e2a9c1c1841500b600d407b80fb0ffa0dc430883f1033902ae0238509015502de550851d0f2624e43ea8475016d03b60028aa516aa1e4c55487d501da03bc552800515521f542db846081df249c55180470dfe1182076caa5000a2aa43ea89390af6021c3228a9f16aa29e43c984d901da2a940028aa90faa1c445aa8a7909b21e142db80ab14ce0afc063824b0ce61cd43a840ed82a2249c1ce82191546011c063821d154e16d41c0805b11420c641d580ed08ba03ba055c711008e16d453484bf0215021e552800516aa29e426c810d010e25a432f4087800a13645528b55021a27e4757864518922a7c2988c33086e347c16a8dd11a920f143888e6114ee29d453c8ee30f26043c0438151124e1e845518cd10dca002c20380cf0a461b3c19186fd015600145528b5509b2043453c8752815702ac0378e23033e2a9c6f3841309fa27f437c80731bb2041465e8def003a195c29c8409066a00b471580d701cb039407a83fe810f27e438882330f0a15b4043806f14ce1f7c33f8aa704221054093410f808e2a8c49386a908a104363c9812f008e2a8c49386a908a103be554836b127215ec330821101de1752085caa3142a266207fc793155215ec49c89c70a921e9c1ce81d281fb051433e821080bb277c02e406b803a01aa06cc9f914a224e43f488090ce225544e382630a26074406c40ef895a2302073c5a9018d036e44e835f0b8d03663f48a510c9e19542938210816f2a8428e80d314020e5c10340ab8fd2294449c857b13f20afc3af89570d5608fc45b89e480eb1fa452889390af627e403a825912fe059c327836b1102238c404851306cd027e119875c810f0eec2d840758a32046c2f440739bce374461986f91bb204146f7801d03ea01ae29c8e2b081200b419a405d92ae18b41c287ca80b3016431c4035953e1c4407781a708ba0174108400589b20012017c5990f6900b619788fa803b0cbc2e44005954e00d455489390fd227e40028aa514f2007454f85b3005e00d4552800514f20074016402f897e04ec1be895704ba1ecc0318731063612b425189c702ce00bc33c86cd04c6074417082110bb21cda017c289069e0104055809d06de0c3c04f402d95521bfc12c8a9f0b1e1eb42d989390fd227e429587b300d612b4416882f110200b44e3888302ce056c086836b038e084422184cd07d223b42e68520803b00745528005006a29e403a801500e600ba03acaa5000a29e403a8aa5000a00d453c8aa90dfe09640358035154a001453c882f105a1fbc55486ff04b22a8c440866f0c921eac2b286a312721fa44fc8a7514ee277423c857307f206041bb8aa9127214ac3d9856d095a1a2401684cd02ca17642074075816e1d1c0ed83b509ed01ce09b8aa90dfe0964035828902a901ae55487e913f214ac3d984ad02ce09a44e34035954a001453c8752805f0a5c2ae402d9552243c2d24005800a2a9a00dcd0b1866242c274801b1a4e067c29f401790c21b14016806b04e500166a480351c42374461984371a16143c05d801d000a005c3e685ab153e1dac6238aa5155201dc65e82171a3e140c17186fd082601cc447833b09063b0c3928dd901021edc03a838b005e032c77182dd1d5e0c342ed8e61005500be7308de7003a2a9419d8005006a01cc68f80751a162a7c3b58aa900ee32f46238c330a06085c39284370176005c3e682e31ba237643db8e210a1e16ac37e841306fa24e43f485b313f2120c761826f084e3abc7258e4d0d4e16d41e684cf060e07040148053005e093414482e704c500ae6e887251bb20e2c0658de71c6e120c7618335006e22747258e4d0dc60fcc76d892f095225442058061005501d66858a9f0ed62aa403b8cbd188e30cc28182170e4a10dc05d80170f9a0b8c6e88dd90f6e388428785ab0dfa104c0408e370f5a255c4fc84831d862a8c0a78a150d4619d44808e610d8215cc0658e2b1bce0cd471f833f0bb601d477186b31d5e) (ReplayFast.packedGroup 6 0x2a943d58aa703960724362801b06fa13642a9858b197a12342b388cf002237446ec87b71bce352468f8d131a4e388c2748e3715520cbc352850f078a1bf415b80811cc20cd419f85db154219d41a2834f005a00dc06183390506094c04e402d95521eac5568aa7065a3abc16e842112ae1a8c016406d9dc601b4213803798662a7c623876b0a0500b6534810a8043006c5538de7010e120c7618aa51cc230cc21b8d0b0a1e02ec0028dd1154633442038d130ace16ac0558aad0392072c4678d1f1a921bf44448d27006e00b401b8d0b154630cc21b8cd1080e344c00280ab155a347c6938dd11bce02ec2b388cf1112143c2d586fd154e072c0e486c51a92021c2418ec3154a398400d84d7019a00ec0508aa1197a00441c586e505ba376415b80cb00423abc040833500c214e406d402d9dc600b403b86e5197a00441958dd9056e070c040838b01960cd419f85db01da3b6c44e83eb1d5e018401081a501622a9c3628aad06fa379c7308dd1068a0ce409880e304a6388419081b1084d03b627f80b1078100de6858aa3186610dc66884071a2600140558aad1a3e349c6e88de70176159c46788890a1e16ac37e8d49039607245538087154a398400d8e371552388c197841309d2170c3528335067e00dc77180ed016201b2076c0371dc6006c554832f1ba230cc21b8d0b0a1e02ec5518cd1080e159c2d580ab119e1bf471184131a26347c6938de71112352404384831d862a9473080a10162109a036caad081204c47574037954e00140558aad039607243628aa3019a006c55380ab155a135c44f808709063b0c554832f1c6e342c5518c33086e33442038d131a3e349c6f38d491ba202ec2b388cf1112388c27486a50a1e16ac37e84130b86398419a833f0bb62a9454f80a113d600dc036817e819b135c553864b04a60ce2055ca79154902866688aa3153e1dac2c1409d85da0c7204cc46f0dca0c4a043caa5000a2a9c0438a79155a07240e586c509b203ba043c08700362a9c12e837d154a00143918a9f0b6602645568b030392072c25f80630d8a1cc418d88c7013a1e54050824709b205f40838647069e0ecc45782f1048a00a204cca791549021e5538005010e026453c8aa481332ab40e481cb0d8a1364077408780362aa41978e231bce021c7718c33086e342c2878dd11a920f145528e611c6e02ec0028723153e311c3b585b3013229e45524099955a347c4638795048232f40088567119e085c2818dd9020a1bf4444838b0e720be43528335067e13641fd40878f0229e4552406b9552388c035401b954a006c55380cd000a021c0e481cb154e1b1441a84d901de006c00287230ca22a7a024cd0b01ae13041c5402f8cde10c2016caa101320e8200ec14f002d006e0438d1f186610dc685850f1ba235241e28e61154a02ec5518cd1080e344c2b38d27119e1bf40768ee301ea3b0c2418aa71bce222400e808709b2006a00ecaa91c4214b40248077082613a45508cbd0dca157c0d28e2b0b3223ec53c84d906f1006e55280ed01ea2a9c00d8383010e37445518c33086e334420380051a1602ec2b388cf1bce22240e481cb0d8a299c771850f1a920f1437e8d1f1a26349c5818265089e22445aa8a7914ea29dc01786e5003a2a9c1c1889104ca255c53380050e4614743ca81d70a861a042f282190f42121c055825f0ffa047c377846710ea19b439e82110966046c094862f0746141c2998ab90b7e25ec114401d997a0cac0e1801d1c4615e40148253105100766e8838b1bce2a9c730841309d20074715802d066a0cfc204804d1d5d00be53b8a7516aa255c4fc8aa107c214743ca85690d02179424381290fca08444ee81951359006e6e88aa3186610dc6688407000a021c68580bb0ace233c55280ed01ea379c4448aa714ce120c7618ee30a1e35241e286fd1a3e344c6938e610e462a7c623876b0b66231c024815f0b061e54711801b07162a8465e8413003a38ac372802d00420cd4017833f07d60c9476d84ff14f213641e040f5810e1364002808703962a8c07a8a79154903d61b982970bfd03be1b983b3067103b6553808709ae30cc21b8d0b0a1e37446a483c51546334420380bb0ace233c37e8d1f1a26349c7308aa501da3b0c2418de7111203d45518005010e07240c984d701de192c129844e81eb2aa4710852d0076104c2748aa1197a172416e86e506563abc0e185390716176c71588fb066a227476d852d1a3e35247308aa51ba201240d285990eee3adc2ce8a79081503be6e88aa3186610dc6688407000a021c68580bb0ace233c55280ed1bce222426b850f1a920f1437e8d1f1a26349c54f876b0b061c941c58dd9056e014407784550e461e5446340ef954232f416e86e50042120c7618eaf1cc238b40168335113a3b6c00e85390bb62a7c04384d7154a0124711802f1d6e167453c840a81db1e0453c8aa4810f021c55240ab82c200fa04fca79155900160028aad14f22a9204ccaa10c9a0e4a043ca79155900d61198556802f333c5518dd11bce00844a882930d861f4a002c017154a001426c8a7904fd001601a8087002e2a9426c800512d229e45aa86690155021e00b8035000a2a945518087008e136453c88ad15521f540734087802e2a94002803515460eac1d680470e22299c0af8aa7153e0e0c02d854b034d)))) (q (q (ReplayFast.packedGroup 6 0x9d4421837d015102de14c866481572aa407c80fb06fa0144054c93b069d02862ed837a813f01dc48586a5066a0cfc4e789cb1c7e1ddc1f585f100ea027c160409d9546334404e409f84f2120c03c409d8dca13ea04cce3f06960cd444e849900ea0b0413c871700f100e601c8aac8127168444d848a810f3b7427840819db60a3203ccedb083101de6ed87b680eb3b8c14740738b820be2038c41305f101be2e085c880db164c3cf406b85222a9a02ec05d013101a60688aa080cf104455640618152001202ec01505ed013e1c1881680932a8434c8aa90cba1af402785171166012202ccaa914a21c0202bc005154a1eac1ee815080a3131c554402f805e081a027c711155215ec3ca8a510cae1cec32e89fb0dfe1a6441888010a9e1324103868706d610c43f384cd0e7a17140a8404d8fde231a024caa906d6294440e84b10ac500e61b983b501dd00d60a58de6805b342c5518c33086e33442038d13188e139c04c402180be0a6a00bc2990051005609c844a8017028444b4005954e00140058017016e2a92002c02109b200840028015050e0a040594015954a005c3c980150d46001439187ab0d12191a00ac021000a005414082870165005600a82330c8d005600b8645153e2a8c02d8015154a002c37f87d50f2600143918543043200b4027821d05ad00b6002801700162a943ea8015004200b43c987230a862a8c10c857b12720e743228a9f006a2a8c02d838307ea212201ac2bf01ce299c063821d0672094c1d5822f03b220a43f6846702ae23d40f8402d954a005400b800b0faa191437f8a9f099201d41c1803501b100865568a791549005600a84d9000a005c5528015008e2a8c3518793124e1c4c1438281016500564228aac8017002c0588aa48017008400a8aa500161a8c00b8793000a1c8c3d5868907060d141438281016500865528a7915590056552800b0d46005c3c980050e461c3c54f400b802a005c5528aa10d3210e4500851d07c2034c55180470f2600143918049153e0e0c00582330b6e1f042b6816b0a36202c0ee82110aea29d453b87850bc219fc31386290795002e00b8aa5002a2a8c002802d1542012454f83830d320f843c987230a86002c13880cf0186008414080b28043280428e80170f262244010882d0071012632280168043005c3c9851d095e1fca00acaa5005a001400a8265050e0a040594015802e2a943c980050e46150c00a8aa514f201240268aa8802b2a943d787a1002a00846f380171546019c067804714ce01744ab800514f227e47118c33086e33442038523058a37446a483c503ca233c37e84130c8a31243728e610f263b8c55487231d5e01bc0cf84fd05ee10cc0398dd9020a32f46f7806b0cae035c53a80e4802b005c3228aa5009200b40028015043205441328287050202ca00acaa308c6016c2d78069009e113c00a4049802e191454f402d813e2a92010c02109ae00b455284551542147400b879307c228044f582850072191448c402d802e2a943c980211552001439184d708aa150c10c805100922a8c016805b00d205b2016caa5000a005c142838309ae0d1402b80c3096e152c04987930e4611542a182191546117c0a682dd00b60b2427980711406083c10f8aa308be005c5528793000a1c8c01684d708aa150c02d81ff07060a1444889e700b2135c282405994ce047c02c806f0f76217c4f086b080a3005c3228a9e8093005c55287930d46249a016caa50f261c8c0238aa30d461d743d58688805738dc19786a480432114556401d84be1bba00dc037029d005e00d8c33086e342c28780bb000a1c8c6e88e61154a021c7618483154e379c1be8021108a2ab458181c9039613646a486c50aa60d3c33a87ab078a162c5508cbd002212346ec8567119e1edc37e82b7005a005c77186a3142a007419c814104a614f418e802905e201f413784951d5e29a409583d10fc601b200ecaa7000a211455681cb03921b1400d837d004213642a98723154a1eac2c58aa1002e1a8c4908087142a255c771802d186610dc68580bb197a12342b388cf002237442878d49078a1bf46ec87b7056e020468f8d131a4e379c6f78675068a0d3c2418ec31cc2223c01b80490196014419a8477067e3abc2ed80ed1db60fac030802b084e388400e8aad06fa1c8c17881d912f202cc1368025079100ae6e88238802f00840028723108a2ab45528aa703960724362837d09b2021c1a28017018603341c78a6900d9005e016801b186610dc68580bb004200143918845155a2a943d58aa703960724362837d09b2154c2c58cbd091a159c46780111ba2143c6a483c50dfa37643db82b70102347c6898d271bce37bc550834f1606021c2418ec31cc22a7c44780370092032c19a833f0bb6005c3f48aa70d8a3524556837d05ba27e4757802b1c42255c11589eb05e611a453a8a7704c60a0c03c840c802f053c00b806107d63b6c205859d12ae1a8c0858eb714d23abc1d380f080db1eac4ab86a3021500b600d8c33086e342c05d8021000a1c8c4228aad154a1eac55381cb03921b141be84d90aa6162c65e848d0ace233c0088dd10a1e35241e286fd1bb21edc15b80811a3e344c6938de7010e120c7618e611c6e2aa4711832f09d21a9419a833f00da021c2418ec3186610dc68580bb004200143918845155a) (q (ReplayFast.packedGroup 6 0x8c2fc8005068a0dcc1f783e307660c6c4378111028e1a7404d86130fae1c8c066401b812e013a008c01b000a004448480b1154900be37f8a750c6a1e5434c8a6712ae19d430582c30b6200bc24385248023006c5538383155200440208aad154a1e5426c8553009615c4349404b8022255c002801b00822a9c55684d9154a034c31a86990096016c02cc29f06521382025caa7009630cc21b80491a1602ec22585670a1e00445518547199e006c0208aa9154e018c65d832b012e127c18b8aad142a13643488e211cc2001471b805911ba3b0c5528d49107202bc53a8a77030e013c15180dd00ad018e5568aa3142a255c26c86750d220e0c4fd800501a623745528553128220e4057879514ea29dc2b982a10d6e136a008c01b000a004448480b11549004600d8aa7070600140088aa914ce01045568aa50dfe012c02d827b09b22d54069805100a7255c002829f0652268c33984e080a3001412f811f11ea02dc377404b803601045568005154a299c4ab8aa30f561a8c36084d901a600e44a088e1107e160447a80508023006c0028aa5002202c44844011800a2a9c61984370092342c05d8cbd091a159c0208aad00363524191847d070238dc55081bd1cc22aa4710808d00b6018c76184d9068e23740258355015e379c26f80530142052c008869f053e0b1c377845708ca094c1ba88270d3a08144e940af955a03942ad40638702078c12e846300c607da046ce21155200145538c33086e012468580bb197a12342b38041155a006c6a4832308fa2a941c089571546285433a87ab0d46050436080591d86136453a8a770546379c26f808d155a237406080c3186610dc0248d0b017632f424685671a920c8c71b8e6114d209b42cf80a109a6052a046c85f0ff6097c10f847e80b3010400d8aa5016200e2027c7610e49010653c8aa4804f10dc68580bb002a159c1918e61004e13ec4e7401b8036161c552402782961a9419a833f139638fc3bb84d9064a01d41608d1f009e09e200dcaa7004e006c761800506fa211402c837d00363b0c12e8a9f004e163c5338957000a01041ed82e90dde2a9402f821f05b21eb42d98a770406040c30c885711fa239430b861109ca19b44d78a0b0dea02bc53a872a80b32aa42558359154a02341748058815f1d9c114404186fa2a7c55187b909b20dcc24480c71549009e0138aad14f22a92013c0af00363b0c25f8005154e09741be855106920c6c26c837d04ba0dcc3238041076a0ecc1f681f3004e0b3a063c6a3129902be53c8aa48037006c2c38aa48037031c54f801b000a2a9434c87950f5a16cc53c8399075202bc1ac83d506220d3a057ca9f154a031c00d8aa900e7012431a86ff0d3227ec553857f0f5a1e542d9895707520e6453c8a67000a1a7c1be80a901aa184406780f1094e16d409d8073097a02bc16c82d301be139418f866d01a221ca078c9fb12ae001409e83d909ca203416c80ae81a31ff4401884f07bd033e5338aa306d21fe42eb40c7818e161c55240c789b2006c0148aa7000a0d640694059953e299c551867506c6136425587b300b102be553837d062a1bba02cc00506b2299c1a782a9071a08cc02c4029805213bc552402989b22a7c5548005154e0df455280d3054a0a7c05780291036033a00dc01b155a29e45524059953e255c50a86750f72138c0d7401b8036001455384d91049015e01a80a0803701647108aa9000a2a9c29a8e37186610dc0248d0b0176311c54f876b002a159c2878e6106fa006c26c80d30aa625046a4884306460a2c6f384df154a2d5453b8a750f2a1eb41cc863b0b0a034438f81fb00ae129c08384dd1a3e002c24e802c80af2a9454f87950b0a1c7c2bf80490c6a30cc21b8d0b0176311c3b580150ace0c8c4fd895700ae0f640a58a47018e00b2005c0490c6a30cc21b8d0b0176311c54f876b002a159c1918957013e065c270861b141628543e7800a80372a9c1be8e6100b2388455480050a6a38dc61984370092342c05d8c47153e1dac00a856712ae143c5508cbd111e13646a48323051601a406e8aa516aa29dc53a87ad1bce052c03880d10142027c2538107013a285468f801b006e08ec44b86c70eea247c3788003093503467258e4d0be6132c029892f12522a8c50a87a480a70df44ab80051c96393437187a3084a24bc1a482e90de203a4029825f0652221a02cca791549015e71b813d0f460282027c06b01a10126552804914f22ab2024c645153e012455280050162013c553404b81821012024caa500921f545544049954a03c402b8645153e2aa437f857b000a0eec025804906ce081c144805900022a9c499893d0706016c1a682330182152c0a8869d04321eac3d087af10e206aa02bcaa309b2015a07cca9f0b721ab45518a150f6214bc118813e81433abc09180a080b30eec02c820680970eec025820681eb28544ab88e90b0204fa078caa501622a9402380571545028629c80a081df11b455140ed953e18541f240e78e92125a072c3ab046d01ce1e783d3091d01be037886900e502863528335014103462cb80d081c708f423c40db8c2e0efa06cc11d0dd5028675784830141035e214836681a709d41bf40d186620d8403c40cd83c21eca043ced7010d032e68f8036805f1fbc01740c7954a1a4449c819709c2283c31240a9800a) (ReplayFast.packedGroup 6 0x17441248a9f04fa0df40db87ad13b6279c4ef8b5504ee00443c0855301a61d7433a801f000a002c55388771552135c55280170ba206dc01d841f0cea092454f87ad076e276c4f389df16aa2a8413b875d041a130c01180b3004a05cc0b880e3025a14a426d823b0365008e00580110f023b0c5528017008e120c553800509ae21dc55481b704ee3abc7308e211c6e352461984371a1602ec01d8cbd091a11f42b383230ba209244478a9f0ed6311c03480dd041a279c20f84c3008607ec29c85db1a3e00dc13e837d087e117c2a980d30a6a008c3bf8675153e1eb400589db13d6279c4ef8b551542001427180db0a52162437580e3023a0a740bb8243025a18f4193880d096a2082011c99b112e01dc48586a5066a227404082c104f2105c76b86df0eee38fc4e589cf1bcd007e463845b0732007c3e588870c2229a412f880d10de261c25b87e10559007e30b852901b205d200bc005154e2a94005801110ee2aa426b80d312761d7413e837d0aa62a8c00b868d0f2a007c5518017154a1e543468005154e002c008878110ee2aa426b80d3127609f41be85530afe1ec41cc802312d2002c359884315460f1c025880d14d20152011c00500162a9c43b8aa9002e2a942bf827d09ae0df42a980d31276210c008879515461a343d883990c2221aa00fca9f0182030c25b87ab07321e5453b8a75054221aa00bcaa3154a002c0088781000a2a9c43b8aa909ae034c3ae837d04fa007c54f80c1018612dc1558a15125a1eac33a825f0282005a00fc005001609f426b8aa706fa034c43b8aa900221e04552801f15461ec45508b5513be108c21786750d821a5c2b9805f058e14f414e825f0376246c135401f95461ec4005800505562854133892d00be097c00bc53d002e0b2a008ca791549002e005800504ea2a9a005c00b09de2a92005c005154e002c55283590162034a005caa71552002c1c18aa5003e016c00886ff00461a6431a8957000a13844408467074a029a011caa50162002c00f8005154a0044554827b0dfe299c553805b0706034c0288b5500a5004655280b10016007c0028aa715522a9400886350f2a1a6402d895701a61474285805880232a94058800b003e001413d8ec31a9230cc21b80491a1602ec65e848d0ace0c8c23e84df1bce38dc5538aa9154a29e471085351cc200441498647015e3abc01380050092002c5548aa514f22a9c32380af07ba007c13d8ec31a9230cc21b8d0b017632f42468567064611f426f8e371c423984008822114ee29d401187ab0d4619d450a85f30996120407086eb022a046408983a30975008e05080230069009e668832b0036052c03880a10a7202644e589cf1a3e0fca011cc33197a12344088d0b1056347c341401f95522a9453c8aa700160e0c5518a150cea1a8c3d581410046007c0588a77007200ba00fcaa1154a2a8c3518675142a1eac2b98011037604940118aa70016050408b8a790442255c00f894b11c223d405880aa80472aa400882211546285455286a30f56045c2408c33086e012468580bb0896159c6678a79001638845538e610526001471b8d4908fa0c8c01184df00c602c465d864700720cac0578ec30036015a011cc33086e012468580bb0896159c002800b1a920c8c23e8e37155200441108aa3142a2a9435187ab022e120433a8573154e05046678a791c4239841498aa1197a04940dd832b0036037401a801f1d8602c432380af0141007e002838301aa00e41cf88b509aa037c1fb83e68017002c54f8aa5155201cc014400b809e2a7c55287ad0b6601245548a791bce30cc21b8d0b01761dac62380151c42001455385351cc2004411089571c6e352423e85bb003e1a643ca857f14ea0ea41cc858514ee1204069864701521c7c0fd89410422002c1be8463115e0dca005cec3001629a426e880d078d002e02a802d1a3e002a00fc005154e14d45548de718662a7c3b58c47002a10dc0248d0b01762a946a4847d0b76159c1918e37009e1eb42d98a791c4239840088811052608842418aa1197a223c02e814b00e2009c55280b115522a940248a79153e16cc3d6804f00823b0c3518e37000a2a9c29a8de718661dac6238015086e342c05d8d4908fa16ec7108567064632f4447805d029601c41be80d51cc20044408822101a625040468675142a004400f8023154217e40928a9f0442255c00280f709c614a4375811d0f1a08343eb8189031a063c0c282bd053600fc3e4408d8902027c0658896804f334404e8027139e12044e586171c7e0d2c19a833f011a3b0c05880490906176c03a88110526342c61982c104f201e468f83eb00d61242046c37d04ba12fc1ed831b00be273201fc0df007e26e40a3404180222a9c1be80b10081013e54f8aa50f5a2aa46f38c33086e012468580bb0ed6311c00a8567154e0044149850f1546333c50a86750d46139c08b80ef012e127c18b84df009e01cc0088aa7153e311c6f38aa51546333c27387ad0d46285408b867501de30cc21b80491a1602ec3b580150ace143c1498097093e0c5c26f8029009f2aa411084810b66012453c8c330ed6005471080050a6a204414989570906342c71b81fb1a92006c0138cbb197a1adc35d86b913f602c437980a902ea29dc46f8a470c49012e5518a1510861a440ae4041826612fc5508125003e))) (q (ReplayFast.packedGroup 6 0x342c0248047000624e400a4003803227e4005802315460824001809101120044090800b001a11ec25684cd02b2073c13a823b030617e420d820e800700ac0118aa30022005402087650eda08041de81fd09da000c107823b0041006669a88bf06460c5c26f80170d0620ac0a580710a72007c44e8335003237443008590802f334412d8093188e17ac40a400d802a0ef40fe8003085a19e2000c00b00462a8c0088209002a002441689650002183412881f301660034042804f0056010404d8371026a284400b89931322089c3b2876d09da008200bc9f9002a002c4e3805109b5002655389f9006a2a842e98601005a086c0118aa3002a002c01881010b220dc40e481490242119c017801701720024201893906ae0d9426880ac802f00b42e98d490046011c55180111a1600d412d85670646379c5538601001616446e88889043604040138eaf15421e5c71080c90fde11f426f84830dca32f47308cd1002a2a7c623890d00361ba4082801700de14e201ac00b0c020054553801d0e29005e0a586e90b7a008c5518015026e3b0c00f889d066a006400b8a670ad6272c0af884a805b18042e9802d153e002c55385eb13f202e41c180150d16105428680ad006a08742898206806b002c54f80b50d8900b60058031154e16444fc80150fd200b401a80ac8057255c00a89b3005500d600a85b300c2144c026402d92720052015ca47138d00963788dd08047008c553800b0c021c52011ca1505120dc45524021802a255c4fc87e90cf218444e380211305005600a85d31549005655280151542008c3d5802b0e4600943ca844680572a94011801515421a644fd883d1552002c1ae860105120d3c04784ab006e0c1417e40259552002c30082330fb62a9a011caa90046002c30087db154d008e5538035005a3b0c6a48aa9154600442558d0b008e334400a8cbb0016388c730835d004a02f405f80b9188e08b4486856708fa0c8c0158e37065e0df4045838900360374300803b102e008a015c00b1552023c255835d05fa00d4300830b005500d600581c90c860a043008714805b2a9455484ab009605f2011c2b5007d00563008aa90016005454f835d0805005601a8aa900a62a8c00880150fda12ac005835d011e0bf4104879713f2015401880230c0a1c8c0e588c7007a002c03d807d005a0c14286403d81661a7401e841d0aaa177c2ee82a710a501562d98aa480a7002c55286010d4611440628aa6806b174c5524029888a2702011caa90956002c014803500460c1402980950a19014e554803500160c143218772804b2aa404784ab06ba0092028c12d03d1013e00280bd00fd008e0028aa906ba023c0114015802a0012013c3ad004e1822025c641000b001400540438ace11f4446404192ae07b200fc5db008201e4021801e8093334455180110371011e6688aa30022342c1594043804e09e2020c02700e900fe01380a08077009c0334039908a2ab201bc02707a900d6013874c8067009c2a0402f804e1a7a016c02704d900ae01384928053123c013ca791549009601282fc800b135c0024025814a0952011caa909560bf2010c12d101d0076144827501e500460088026801b129c006401595520d7412a401182de2a92002c84500161e045528015154600144ac86a3142a0f0a002c015154e00741c18aa30016001413e8aa5002200845548957142a1a8c47086750f56097c0a0853d0729008600a8aa70016001413e801d15460d641a880c3018212dc3a186d514d208d412b8675142a217a00ecaa5002a2a8c54f87b1154e00444ab8a150d46008400e882315522a8c54f85b300562a9c005800504fa004407d80ed015603e447588ed01ad0086008872302d100764ab8011107e00ac00889bb005a00a200acaa5005e0054005800504fa2a9c0518383007617440db87bb15420edc1dc80330166152c0f98911010617e414e4015954a29e46a48c33086e009c68580bb153e1dac62380150ace0c8c6f3802f154a002c553803b197a223c02e867b000a17441d38eaf15421b9421f845f08fa137c2d980110a5a3b0c13e84830f5a39840108cd1013a273c012806f0a72176c68f801d001621dc002401d9c42007400b8335113a008c36f87770b3201ac11d891e804300445338957142a1ea407a8021098900be5548005001621dc5534027954e009a016c0110016001422a82cd102e0e340764027804e0044097402b80222a7c2d982ba804f002c0138877000900a637d8010804f2ab453c8aa4804b273c075895300d9008e0408087004500660158018804709e400fc601058100663748e37003100764e780e712a6272a00cc01d01d238dc7108aa90d4a0b7c00c89e8803b388408286e91c422aa435282df0762120200bc8fb06a60d2a008c01109de2a92008c00b000a09f426b8aa706fa21dc0698553155224ec0088781154a005c2e889df13ce092454f801f041a116c14f885d110e007200fc00b00221e047618aa5002e011c2418aa7000a135c43b8aa9036e09dc7578e611c6e352461984371a1602ec01d8cbd091a11f42b383230ba209244478a9f0ed6311c03480dd1c4214d4550801f013a01dc48580710a72176c20f89e70986010c3528335113a02041608279082e3b5c36f87771c7e272c4e78de6803f002c0028aa709ae2a9443b8aa9002e) (q (ReplayFast.packedGroup 3 0x4840e4800912ca005400189c7095a0afc4168d49008e342c032837d1c6e388409b8ec309063abc68f8e610032005c2b3832300861a0c6f3801b001220b41b889a1133e1fdc0c58015057e008c551801100161e5c1048121039212b40f7844901220194508813513f205243ee80450ac20034113809b02860c6c19084bd09720ccc19b89250bf21bd40bc817b000e042401481ce803711344618e4d03f614e400f889d066a1a940a584e9105622244088024803324e400a40039a3e0054004882d06e2352473089b5136e26e47578a1108ce379c09a848300462a8c00081371d86004400587971c42072415f8e370fba) (ReplayFast.packedGroup 2 0xe45528001154e001426b871a800313bc55380011542005400586010e2a0072000c0010392003c00980030c0200ca001c009105a27e40118aa30002004400581210292072410480150fba259400189c709b612b40328019008a001c12785f902f21afc300859108b1001e0118aa30022002c00087970412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a004006000008000002000000000000000088400000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a004006000008000002000000000000000088400000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a004006000008000002000000000000000088400000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 82, 87, 91, 157, 183, 205, 206, 218, 229, 231, 235, 251] 0x80008a004006000008000002000000000000000088400000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
