import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d232463889)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b4558a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12681c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x104a07) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b899) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0x104169) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x107151) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5602c)) (.fork (leaf 0x1e22c456891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746d89d)) (.fork (leaf 0x15626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x188f0a2ac)) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2b4558a5) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xf61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2ec598ab) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1578fe)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1d62ec5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23344684d)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1762d4598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2981b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a232462889)) (.fork (leaf 0xde19c31847) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c470881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722d454839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x114197) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5702e)) (.fork (leaf 0x1622b448831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c678c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2ec598ab) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b44682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10d18f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1887092ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59833) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec35863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x10f18d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101d9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1101f7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x11318f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226c54d42e184ae2eac12d42df89362f4424a42af8aba0aba14cc95105310b6e44c815485b31f645c542d79bae37b216ace2304f63892162c97116f50a9e59182a685871cbc160c7070dfd0afe7f581771fd90af65918b2b05450aee7898f2885733e040ba8f828567403415942b788ca14ea15ac7c316e90aae155901685670aac80a42b18a8a2f9429d42af8402151a156cb79118a310c46142aba02205e480942a98f2e1e540aa42a796562e2a0efc1df16e50a965ba87c3186e1eea151c90f12222e2a09fc13f02b10a864808c4311fd0a7e4338b0914890a765bb873510150a6e24b8bf509310a664a78154852f14fc5bf429586960d140a742938c762dea148cb7302ce13ec0df426186aa0982147c16709210a2e5878af2850f244c4868158850b11942ad853a850327a44f98b8a84c72614131427f939a27145c5427987820f0c0a7426393120562130c34f029d097e08b811902ad097629d8249877a0eec0a7424787220e5c0ab423ba066410a0e0c1c11d0d08d60e08e8484670704741423183823a02117c1c11cfd06160c28d98844b06146cb4223830a3652110c1851b25087e0c28d908327064c6c5421d8326362210bc1931b0d08560c98d848427064c6c1419b833635b2108c19b1ad5082e0cd8d688413066c6b3420783363592102c00b1ab907ee0d48d0683ef06a468241f58352340a0f7c1a91a0107660cb8ce4833f067c66a41d5833e334a0d1c1a3198d06e60d18cc4832332dc0dc81911951074e0dc8ca483a32da431e41cf96da17e20e5cb690bd507265b485e883870edc0a7406d80da053a0e0ce7b000239f20dfc1d516e500b6084802d021d06f65198a3502a9069666e8cdf033b18e45bd419b9ac205bc6b141939afe36040b5cb7302d62df20c6cd6f179a35c20c2cd8d02e6363a0bfc67d16ed03f66a68d4b1a422f1c69140f581ea34da005c00b1a8e34dc0be800b034e06a46a380fd19ee341c68c800b0352065c6a380fd1a9234bc6988d211a46345468281bd19e905f66858bc281fb34dc6768bb319dd002e0df80fd035234240d38cfb034a33ac0cf8cdb030a05fc0c68193033605f40059041207e31aa005c00b18f105f60be8c868337066c64841938326327a0c6c18d195d05fe0bf8cbe830b067466640fd8352069c0cb819f0346347468f8d0b1a0e33dc67c8ced19ce335466380fd032206146538ca91946325c07d8c9481fb32dc07e8cb0837f06a40d381971a6634d46908d23037634646838cf9037b339466e8bad19bd06ee6918d211a162ef20dcc1b9192605a464a41b9830a325a0d4ccfd02e233fa0d3c197034a33a20cbc1a70352065c0c88185197232ec6598ca71952328c64b80f9192906a60d18cc8834f067c66b41a5834a068c0ce8cca834b067c66c41a39982000c661419f999e05b4668419d82fe065c65e417f831a05fc656418d8326063464e41938336064c647419b8336067481f903d18d106760058c76833705f4642419782fe0644655417f831a05fc64d418d8326063464641938326065c81e903b18cd065e0058c74832705f4641419182fe061464c417f831a05fc645418d831a064481d903918c906460058c72831b05f4640418582fe32240c2818d206e40d4630418d801631ba0c2c17d18f905fe0bf8185207240dc6314185801631c20bfcc7f02fb2dac63d400b96ce31b2004c009181e002a0bdc009181a002a0bcc0091816002a0bbc0091812002a0bac0091806002a003c00917e2002a002c0051736001a0b9c0051732001a0b8c005172e001a001c005172a001a000c0011726000a0b7c0011722000a0b6c001171e000a0b4c001171a000a0accb6d16d22e1a0abcb6b16ce2e120aacb6916da2e0a0a7cb6716d62e020a5c00b16ca00220a4c00b16c200220a2c00b16b200220a1cb45001505065a1800a827f2234003413d9116001a09dc889000d04e63938006826f1bf400141358df6000a099c6f7000504c63308006825f197c003412d8c3e000a095c61b000504a630c8002824f183400341258c16001a090c607000d041e3028006820b180c00341038c02001a080c5c7000503fe2e2800281f7170400140f98b7e000a07bc0070b720012078c0070b6a0012071c0070b66001206ec0030b62000206dc0030b5e000206cc0030b5a000206ac0030b560002069c0030b520002068c0030b4e0002067c5930011032e2b58008818f143400440c588b60022061c343000902fe1a0800481770cfc00240b5867a0012056c33b000902ae19c800481530cdc00240a7866a0012052c3330009028e198800481430c24000409f860a000204ec2fd0001026e17d8000812b05fc002408982fa0012043c17b0009020e0bc8004810305dc002407982ea0012039c173000901c60b8800480db050c000406b815a0012034c0ab0009019e054800480cb029c0024063814a0012030c0a30009017e050800480bb027c002405b813a0012025c09b000901260368004806701ac002403180ce0012017c05f000900b602e80048053016c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x40c211dc23b06860cfc813434383f640ba15fc2bf1fd20d0c7ef42bf857e3fca1c1c3831fce0d0c7ee4383857e3fc219cc3391fca0d0c7ed4339857e3fba11ac23506ae3dfa11ac2b91f1508ce11983571ef908ce15c8f88846308c41ab8f7884630ae47c24223844608c419d8ea684630dd475a422386de3b0a110c22104460cec752422386ea3aca110c36f1d81085e10b822106763a8a110c3751d61085e1b78ebe842b085410b833b1d41085e1ba8eae842b0dbc75e41c1838208541c58e6a842b0ddc73c4209846a08241c58e6884130ddc73b41ef846607bc1c58e6683df0ddc73a41d5846207541c58e6483ab0ddc73941d383a6088c0be8d77042d074e19e8da2837306e41108215041235d20dcc33d1b4106960f78339034a07540dc81d30705108e2f0804316dd10862358b7c870b3dac7b489d116f509765bf855904b9051e0b7819902c2051a189cf411e860c4c1c2417b82f62d4203ac16d00f601d2177cb7d0ab20bba199c0010665107e0b680b1012201d2160c16f05810f9e5bf8b0b14462bca142c28516fd01a6032804b07cd016e02d806907cd06c61f68bb107cd06be5b881af179606c220ecb7f0a86300429f40af82e202ba20dc54316fd106629d8b7e882f12445be44158f822dd2208c0071089103e000885282ef05dc56c417982f22d22206c17b0b2d03ae0758b6e881725ac5bd430d80020c32203c96d16f510164668b788807232c5bc43fb82de051a0bac17508c50fce0b6807481cb03945b740ef81de2dba073c0e716dd03a60748b6e81db03b45b7437d86fa2de21f8c1690055076e0ed8b7286f70dec5bc43ef89262df21f4c49b16f90f8624c8b7c87bb125c5be418182e606020ebc1d716e506d60da8b7087b706bc5b8406f800601ba0d5c1ab16e106ce0d98b7087af05bc37f426984d22dd2135c26b16e9099e1338b7484db09b45ba437f86fe2de21e9c76516e10f463af8b70879b23145bc43cb82f62d421e4caf916fd00260048b56878f2bc45bf43c590162dda1dfcafb16fd0ebe57b8b7e84172bcc5bf41f58a7a2dfa0d1c0090b41011624f84a51711010e022804316f217945b8417d841605f46aa8d4d1a9607d40be8d5501fa352c6a68d570db234dc69d8d270346342c0bf41f5823e2dba0bec3af03ea34dc0be83c5075e0efc0d18d291a1e07bc19c81a503aa06e41c181d319422e8465143c5875e2dbc6918d27077e068a0becd211a4e05f40d143bf9a1602e20d6c1ad16e10d6e1ad8361029d054e5be856316fa059c0a940c9819a03240a741df96e6056c0f181de876f0ba4028810887672dbc05b811d01d10e0e1c18cb483eb07d469f43418682401a1d8c34120090ebe0fa8d40834b06946704339867233c21d5cb75012e0ba413243a996f6219c4f08968874b2a9c55682a687432dec216843316f2219c4b843999dde0e64778439f9c461f3471243939e82262c7a143919c461f4c712438d96f20df4055837e871739840cb8e5e871338c47198e231c4a385c5f68e0e870f3bbc48a8ef0870b26445c543818f722dd2198c38116f10c2e5b780e7176e0392177c32909350ac60b38498840b2de41c28b9f070107de558832c83bb0a1c198815883b307745b941bb930e260c5c541a996de03bc5cf80ea834f13fc0c484dc8337175c462419785de2dca0c9c2b116fd063639d873d02a9061624a8b7c82a7140c185411382a61c445b840f596f2225455788cc81e724f449c815481af04345d88112801706341c381850326067c6be819b03ee07640058197034e06a46ae8d4b1abe342c0dd80f31a1635346a58cdd19be035c3488b6e81e7339467c80f51a16352c0798cec81eb341c67a8d051a3634bc07a8d4283b3076468a820501fa34aa0fbc20501fa07dc6978d450016357a1c3c33d1b4d06366dd8db9070e36a40c68daa870f067c6bc821d044a084619e8da4833f08441c381f51a8a067c0fb8d30870f356c0fa8d3f1a6e35646a68bc91a9507d60cf8d2d1a5606ec0d1c1911a21067e0c881d91a2d06460fa83870712067c0d1838303210e260d28ce2870f0ce467943839962016465943779cda001c73743759d520014755436f9d6e22cc75c43579eee11447ba434386863f645608fd686872de41a18fd715863f621a1cb711fae13bc7ec4341a0060c14800433fa04605ec81241fba056002481641f783b2346c0fd8339034e33da0ecc1f7067e06940ec433f867233d20d2ccdd034a2dbc03f8cde867b366c5bb873f1b390cee74e8b7d06563a6a132c26516e90ce6676809919dd0cde7748efd1dfe3bbc7788ee317fa3b6a19ac15902e2055a199c32106b60c32198c86111990cbe3e487c7050d0cb65508c4b15350c9e7dd84a31f790c6e5248c3d14950c561d683a302ad0bae5ba82eb011e055a189cf411e8626645bd41c38766070a137c26f16e90c462a08b7e814f0f8c05383e886170ca42484309943a287c0aa43078e6e2dda182cb0d0a9a2dfa0fec1fd03fe053a181c25f007a03a2180c819102e20745b78b71008203a217fcb7103120bf65b8815103c606ca17dc04116e10be645288ab02a9016602c8b7285ef11d4239814e85eb2dec43389cb12762c2417842f396f625b461e896e80e32df40388095092d0bc64b48b7a85d70994135807105cf09dc0ab42e5932a266c0ac42e3955e)) (q (ReplayFast.packedGroup 6 0x2c2422cc85d1489002e11d84590b6636f42bc85c5001516ce0e9800a8af307ac6d444239f1a11c47c7423b9ade044c6b841a596fa15e45b94047808e0694211823a808f2dc402381a50b662dbc2f1823a808f2de411d80470349171e81081fa8b8b067c0be45c3950229fc0ac45c180d2016c07745058a0a13ec55145bf9a9a047c6a5413d96f2218c202813d148504a609480fb02a9014e02980348b7b286c57e4035806a0fc22ddcb310aca0fb22dccc1b058916d627d84dc8ad32de42ce8aaf0ad216d22dbc41707c20c7c044815683bb2de414381dc8b033c3c7938f390b0116d65bc828702b2218c20245918b2210120f8cdd103e2374a0dcce230fae38920c8cdbf067506060ae818081fb064407e81b88b6708ec02181a48b633b3c77145af9ba21db46e945ad9f762a047de41eb9ba207ac6e945ab9e820ffc7a145a99f3a3eba2d3c5650ab20eba2d2cdf91c01168e51985988b43388c3ed8e2485cb3d041728f428b3f0b1409882f08b3b286c4338aaf0ad5166e19284168b33216420745978a0a2dca1acc35f06b2053a057c08b015d165650d8aaf0e1a0a7a2c9c25f01d1160624784c109223d8424a82330b0116163e285848b17162c5be41dd82b207744308591982a100a07acb7910ce03d22c7c62d02a90a4e149863701cd16361eb81548b170c9416f45898a02068a2c2c7cb1715160e79c8f4e80ef01dc1f944fd9d121534745405580aa13f2092c3d1024a0f4a2c0c4991f2a15dc2bfcfa11f663f0a2bccfe10a0a3f8a2bbc4af06ae0aac2258211056608922bac87510b62874207456f8f9205622b6ce011c2d15ae5228139149915a65bc8aaf0acf219c093c3cd024e10122b0cb790bbe2afc1e6455396ea158c0b383aa8753246c48c8b8a81832dec58e83a8817b02f4060814e8a9b21a45bd454595922a9c551454396f2139c020837c84d709a45e7826a8a831c345408a4280132b4400442a5882e0f8c0b58099054914fe195897f07c514f65b8838d09be0f6a29dcb7f0aba064a151c2870faa0a8a137cb7504ea056c137452d831e053a294c445016e1092292c7330e5e0552291c74f0eaa2912238ca3716fe11c45be451f829a145e0b183fa8a2b2dbc05e84ea8a2705340c183fa811f2dd413b808f04d114465bd862d163a143a160c72f0581143e5bd8867097d143642d840e83bb07745bc450b829e07f40a3442188421194585820a833b06745b7450996e2079c01f81ae84df2dd41368bb504dd141e39a8ab1154913f601a80c1030e0fc227cc325061913ce10d8219029d13ae5b782c900f6039a272c46f08da053a270c1ab17a606b226fc1e303ce055a16fc2df16f907de39a81f689b32dc4164814d035913465bf8b091436082a1b2c03703420fc21b1c36306ca053a267c9cb16f513365118a2502a90a8e15187cf050d132e43a840e899327445bd44c793a2272c4e78b7916de139c020837e89833d4479a8f171e4112fe5bd89cb05e112f67cd8fac84633e447b6823089773d1c7ac44b79e3a3cda25acf1d1e6112ce77a8f0a8963075476f44579d963b7a1bbcecb1dc90dbe1bb836e887b38a471f443b9c52391221cc33d1c2510ce6fe8e12885f37f470c4303860637b2103c2071b910e2e6d78dc886eb081c6e1433b9b5e370a117c21507163bda10ac1d506ea3b820eac33b03aa08541178e9086770cec76641d5884e075421e8e56884f0eb421d8e40875b0e8c21c8e2a87470cf42198e14867b0cf42178dfe867b0c0c2138dee8607087c19e8dd8843f081c10f8dc4840f084c1038db08057007400d8b6f016e0c0a006c00f001a05a4029829500550cd61d68917123a0e8c19a42c382de28943ca82c286872d3459f4341969a1bca19fcb4d0bf906460c884568373064469d81b90686354a109c19104260cfc69e42bf857e0d02221c4430681114e15f8452895f110c22944a59f723f2224fcfb71f91126e7dc8fc689333edc7e344979f2e3e9a24acf971f4912467b28234891f3cfc7aa448d9e7a3d52245cf3f1ea5122679e8f52890f3c4c79544859e2a3ca223fceeb1e0111f67768f0088f33bac78144779dda3c0a23ac2231dad070672581c088d739340e044639c4238d2230ce1f1c69117e7108e3688bb37d4704445b9bee382a005c00b1bc911660058de288af34ec109419188ae064468944579a1e34a20fdd01b03f5089680c81fa843b406c80f4211a032407a0bec17d1b99074e0be8dca801705f40058dce833f074c6d9417d88ae0844112821d02fa067c6bd445783a636da22ac1d31b6907ee80e81fa8557403c15543419ffe0d02229cffd06810ec67fd83b088973fe41d842bf9faa0afa221cfd3057d0e0e7e8838286af3f3c1c143399f9a0ce211acf73046908ce7b8823285733dbc15c83571ef50ae615c8f8687173b741bac33b1d91088e74b822284433a5411042179d26085a1b7ce8f04290cee117836f06ea3a3419d8e9e86eb0dd4756436f86de3aea0e0ce5d0381082672d820883df39640f743779caa0752117c43d045e0ddc729838b1cc50dde1bb8e70887b38f421dce2708733844219cdfb085f37ac213cdd5067b370410fc2071b59084e6a881b8840f0d0c19e821f042635cc6a78206867b0cf46cf43439a720cfe6878d24834b328c0d2423b994206920fdc23b03f60cfc81441fb83f6) (ReplayFast.packedGroup 6 0x1aee5bf8a1b0d3d1ae672882cd1c9d05f60be8dbf1b8d1ade7838f05127e2dea2c6c59716f9133e266858c88632de4267840488531094218842917110c6618c830c8d6b2dc440b8576851f2df42ad828e8d67065402946b1948e30ec52546858d021a140aa46af83d207945c446ad954630bc54c402d888a00b2355cf251f863ce47d98f4f0d22191a354cdab07162dc46ed8ddd03d636f419d46a790b203cc20746a58cf21a8e7a58f4d07263cb425a466184b6198404382468d4317c430c469f9276180a339ce2305123892301cb090929118e589817888bf118c22f8e231c4a386c7078bed1c1913f65858a44892f22c454d4141948a0504524449596fe082c61b83be846b08d424b4217846a12520f7c1ef042d074e0e98dde82fb05f46f044978c06125a15cc6031f45088e15c8f471ebd088611084fd04463b62302c2211da90b461108ed285730ae430242339ec608ca166c2cd16e20b444198b6e8b6f16dc5be461981b619ca057c021015d111e49984468bd317a45bb40538166014a2d1c89b0b4515d644d85748a7f159429f451f8306147a1b2c35506c90ac65be855b056100d602880348bef245c18a891d0709145e4a7861888d311a428b44938bee2dea052cb7d014a02fc249469d8efa1c1439783d683a301fc0e8438b86de0e2a34dc8b1115e05521d7cb0f075d1a662338469029d1a5e3c0820a8d2b2c245bf469390ce2de2348cf6104651a3e276840c8d0f1c241eb4447961e1dec318417f888e109205cc0b902fe2dba088c10f174a044222ac455092900d6059818700691a0e025805d04b119fe5b7807d035119f67a586798c0a3d7415c426b804200645ba82e7011609aa032c06500d6096233bc021003e006417380ae824735340918d4a8bc33e647ce8fb5094a12bc15585c70566112c2f083568ceb2c5c1e54659914e1962339c3090ce32174207466f870e2de225dceef17fa3bc2118c4bb046119ae49f8b7a8cd322bc0c642db913e0b6a20dcb7f03ea2ffc20d41b396e206d45d181b28ccf2ddc60f83c48ccb047c3738b6e81d703ac5b746638176055a330c25500c6096a32fcb751c1a0e7c70b8e2c8cbb2df427d83dd17ea18f2211cb6f1a46108a2bfc6030afd196e4e58b788cb3270461040af84be02ba173c27505cd03965b7804105920392054c41701520f8232bc70b148919565bf855b04021072329c945129205521c8ce231c4a0e443ee8b8a8237046c08e804504bd0e2671983891c1a385a328c46709f1193e0dc85a102b10cae711832b1c491936018803301c90fce04983f28c9702c4059814e8c933d3c7e18f611f6608cc323c6031f41063e5b8818f0c45190e40d8abb079519065be84fb082d18f65be84fb07c118ee2558b7c8c7300bc0ab44bf8d1a1a2c0aa410b80fe12fa084c109176e042a28bc1990a2d18de5bb868c8c67044c521463196622bf2317c0ed03610676451840f10ea21e40d8407f80fe0672311cb7109ce188a315c5c30006055a314c781161e2bf2309c61316e5189e5238c271499189600183f902ad188e02081ac8c37186c295852116fa2ddc346816f0d160554266862302c62dca311cb7b10ba24ec20b80ed1146103a310c163082d187e01e85d08c3b2dec42e8b090589186e5b984fb16f91866511850c84d32dd41368baf04d1185e5b981db174a0762286c8990a19185633d868f0c1e03ba309c04d0c230ba40df460f8cf604645b742998d1a0a620fcc1f9005a029c0ab413b9db63be477d83871d8e115a093c405024e04ec0ac41f9822e0234087406181ce018407441f39ba2374c0f981f902ad183604b83e280f306b403c83da8c17095404082588b73046c08e8b888b03030c0ab457796e21c3c55883d0884716fc10944018992114420089c0870b05cc0ac423b96f616e420541a5834a0e142118eff1e223be42c0419f847636fc5b98b711b5607ac0cf8dc71bb512460d28576888706942214455870a1242118c423070a08c219cc1a506710ae61c282b886df08ec22a41d589fa0dba023c23b09fa011c0ea8ee4842f13f410b43ad8476011c1d68e44844313f4110447589fa11d20e9c23b03a5182611d819e840f011c11d820682fb08ec0be4215847613f402382148963011c11d84fd096110e611d804708710e8e11d8047074508be023823b09fa08bc7854375808e08ec1ba44278476011c2134607808e08ec1d68e3e860708ec0238302843f08ec023821e842708ec023821281fb08ec02380fc867b08ec023833d1c311176005845c88b7002c22d44af834a12ba15fc1a5057d114e0d28452870706941c14357834a0d5a24bc423092d1256211849484670e141194235870a3d9c11a460588463e4a301c4231f291806339867702a917fe5b78119007603ba0b2c16507f517f60b3826c8bf70b5471845f9954e2ab45c5432b8fca1f8c0ac40ed86562df2075c0ed173a03aa2fbc40b1872101a2f8c941128605522f6c0b7021d0cd677783351de117ae711828d1c4917a63c6829c8bcf0d341a9814e8bcb353436c8d4a8bc72dd42b1816704cd16ce26685b302a917867e28fab1f5d176e7dd85c31f791766023823b1b7e0c0a2eac2c901cd174e03f82f08ba32dbc0748bab01d9173e0b381d88b9b0e647718ec51d9d172e155844b0566171a2e4c4ad16f917165578aa28b67))) (q (q (ReplayFast.packedGroup 6 0xfde5bc866307da0dec1fb84370b710cde23d85270a6a3eec7fb833688571cec25f42cb8ae610ac165477989ca1952241c55909061d94272469796f2010434b4135862e2ddc2c688a715462a7409a8a1d097d198e0d8857f0093012433147739bb61c9a3b8ca9d18b22a623b7c5e709f1180e5bf8a1b0c0515262a485468edb189411844ad9f323cb479c848f08aa3c842608f350d223e642e386471f763ef42d685e1095a1d9e312867c8ecb0ef433347639df21caa3b0c33b05ad1d7e106820f029d104e228841313811d7602180410799199e04983e289232f8413342598f1a199a0dcc1b91e5a0cd43128efd09121c9422a8f2509323ce4248425784ae2f2c12c475b85ae380a3acc0a705cd1d5e16b84328eab3d047a185ab07091d4e19c875187620aca259c4570bee12ca3a7ced11dc50e164cd83848e9b3be43958f208ddb2c2437641f390ce1792002c289000a193a0d2cdab0c1205f439482130d521c9c703828d1c8e164c1688ee70712117c277847508fe0aec7968b71038206942d5872d1dc607cc767833d0dc11c667968e1b0b4a391c2c982d11c2e38b423e8ee71c863bf40f787251d9e121c77181a48c93380c38c44918c9212423a5c1ef1c06390c38cce0d0cbe385c38c47499c8607ba2c0c3ed0afe16022e5c6910932191c7d98fc306ae172a065c55101960fb2206c57f048d0b2e165840c884f109c0ea474790ce2c242cf474596fa13ec5b947439f7604cc7de474189920e8239fc3bb0ca10f6e7918f351e2e1a8a163c2c707b517be046811086cb014405983648a270b74086433f841a144a199c33f0bdd00de199814e801b00dc00646d1812e04221d0c9f1114e2702167c2cf086e1032060c42d155e2c7406083a10c5a1ba436844b189620854259873987323b1239bc45709651cce4c484928d2f2de4216837c8a532dfc587869685d72274552426f84de0baa1d4ceef07523bc2265c3b5085a14a217cc2f910ba2874265473190ba132a397c5ab02ae1cb67a083f91e851bce5578895154918967a08f430b56189417246ed90ce0bc235ccb7d09f62dca144ce23051238920b8c3b5032505660b881588d6f12c4259445b922e0562199c2490665112e22582b2866f1adc22d83368b8f116c2e341c18d6e116c0e045e188b617820d2c6b708b606922ecc6f30dda1762248c45b092112ce35b84b2808f1bcc37686b9008d0eb637686f30759121e35b848685771adc15d42078dda081a258c6ed0de612c221cc6ed0de610e21d1c6ed0de60e8a1bac6ed06e9109e37686f3084d181e37686f30c0d0c0e37686f30605087e376821e81fb1bb407e42d78de60b5a19ec6f30dda0cf222ec6f308b9002e379800b1bea382a155c45b05550ace22d82b28e571adc78747298de637ca393c6f31be11c9635b8f108e470be430c456f8f8e15ba390c039019908be5bc842d0a85085637986b70dda085425986f7045d172e22d84530b951c7e16a8e0c8e3b2dc40a881b3026f021c12d41338d9e05c42e1412b96f6219c099815501e604ac2874133826604dc522471b96fe064c10682488c67044c5238c590c651c667178df9086500a6014838e8e2f2ac439a8a9a8e2b0c5c1ed471196fe24ec26846c18ac61b02386c70909f9165e2cb84fb15311c2e37986ed06ea0b5c2bc8302887710ec0f7470593f21b22380cb7f16161a5a37fcbf706f51bf65578a1b15351bee04a81568dcf219c37346f996fe24ec1d746f789763b6a22dcb7d2012159480543898de637cc22d428d9c3a0e22144c28d0512055a37ac18b16e51bce6f382031bd117ee5ba8e0f1c3617ea101cb770f1e080c5ba46f18c8e3eca296c8a31152055208fc11f0de106560ca852c887b10f40ea46ef8dda34dc2df821e88470554329840e84271bb410984228ddb342c05c462b9c06385c31546eb85a23b9a374c89b114205522f2caaf1499084e10980fd0bca34da373cb7b13960b12310cb7d09ca0ca431046e58e760f5a371c11314890e161fc89950709100e0218041080518362b1860c862b3bbc18a8ef08dc307bc7168e428bef3bbc2fb8ef08d57021c0ab406780ce055a104cb6f0ba203bc26485d283df1ae40f741c18d72117c70e81c11c6211d4723847f04120aec16884891dce115477e84991e221aac24841d58d7207522c9c6b9041111ae35c846a89df1ae40e042158d720852258c6b9096108be35c822e87e32dbc03c8592870b0e140ab4317958213bc5bc430d862e0c32066c0cd00a20fc236fcb7d06520bbc03984168c63251c318449d82ce127236ec16b0c822dca2bfc3ed00be0f8a242c5590aca0f2219bcecf1dd20cdc23b8f11090a3c942448f3908aa3d3c24c86910afe1242145cb7f12760a2a36dca1f0d0d1b6610783bd012601d22e3cf211e76123c22a8499095e0aac2e382b308960d5c7e18fb30c8e1a4436bcf4f09821b561c98f2c8b4b38c41c4839f0b491b4e50f81f68da304c44ae895b024d1b3e31d85c902ad1b366e887731ba51b2e777891d1de118ae16a8e2c8a971724315440d8a961032274c4e915822de2364c9cb11262702363c81310422e2a362c00502b118ae31d862a8d8701cc1f4467780fa19da360cb7d02ce190213ac58d051d057e5ba827502be09a233fcb6f022e19fa35fc68b03191af65be8503051d13be2778ab116e1) (ReplayFast.packedGroup 6 0x19ec346868b02fe2de43ef878d16de1a2402b83490a9a13fc2268109032e0f1458484cd059a2df417786270f320ca43678397071d1f7e5b7868900ae2dd4174859c82ff05fc33d8b6f09fe19241ad837396fa1564009417f82fe272c02b893b0a9a13fc2268b7d06521b24449838f11be0dcc55b84048157028c055838e8213015c27f8b7d0ab20422318c78d099a18c2084cb7d0dbe11341948109071e023412346d186ca053a2cec44d0da10ace79683db098219e411982b282ff05fc5b7867a86f306640a7417f876a0de45bc842d0b0e0d740bf437986ba161c49d8abf016e2c244e5889d0b3a0de41da844108490de62a683790b3d1f763c088170d9507e605b82e9012e11140fc46cb98460f1223ccedb08fe11e47778ef10d963b9c48b82d10c9e1f6e71685928f072c7438487830db51dbe3b7814e8fb3094411582968fab03f41098d3709da348a3c7c2d10f1d1f4e19981ce8d732abc44a8aa2825b16345bb83ff0d721f3a07dc12d01f60c223e7c939127a1f360c682c68c8b3cd476886448f8f13244e046ef96de348c37747c39dfa121a3e0cf1709690ec644a83b08f7f10f41cf87848f771e1421c87ba8f7b0e1c76347bb873e10f20d9c1e303651a4e34983cc8f73219c467462396e20b2431147b79db60e1c39b47af86a2132a399c0e305c900e65bc834b00711916771874c843b191415a41fb843a07ea31acb1d0c6911ee21d847b03dd18d631a87328b3f167c09382c48f5b3d2c119417f816e05fa3d5c6051dcd06be01d81ae883f086c20f47a984920fca3d3c2f7006d014e0298649029d1e8e60e82b48f431a343cfc68b061104e627484e7149a291409c81268f371c245224745860a2c2420d43ff8e8a0ffa117cb7906a208ba3ccc0b90cfd15be3ba856f0f391e5e324836505ed18c658486308f2b156438d825c8cbf197c3a441f5980a07d236cca1d0db108b6164822d06151e4e07e833a8f1f3b9c3c5cefd0e5108961da878e84233e7c7d78fc506ae0afc108878b04491e46020842d01cd0ffe5bb858d00921a2c17c83fe8e07287c3c487030e261b923c7c55908310cae3b186670d96115c195843c8f171d4419c8fc11f3212f23c3c649006d1a9625b86a48cab27c436443379bf238042178336876f3cec7a740c981920eda120cb750ab6080432a824104d11e166fc83a3087a1c7c0ea4009966e002217cc73b05f206323c1c79f0f391c967dd854b1f791a9e59885bc8c430ae42f040138026003c31046a181aa0374350446b91320374353422188d60882277c4ef044111d62358474855713bc23a421d85560872108c2ab0421121e39284868eff1c9479347298e4a3c920e9c1d30e5105f60be87288b2739242c947279bba1c9a3bec56516f91dee3428b768ecb1a145bb44f589ea2dea376c6ed16f51d1e3448b768e631d1c5bd46d992621cc2360c6c116f9186606a86188d3f1a7c5bf40af803e02ba276c66d16ed0b2e27682ca801b02cc006464981621b6214dc29b16f9168e4a085a2875b0eb432443db87b62dea3b0c03b0232079c026806e8a2716e42898b888c5701ec20f435386a618aa390cb7103061362303c1870306053a0eac60703a918ae0c387208b9711547a785ca84db099402e826c8b8b38b421d43ad8b8a18aa12ac11304a907be1d681ee8e572abc4338a448cb327c432c472385ae10ba38cc9cb113a2702159c6471f3a3ecc7d78fc31f7e0d5c15946a984521dc20cfc19f0e4d1a5e35487268ccf3bec3954229955e1cec39e86e904510c0618083c48cc71cf4391818c8b8b11ec716417794f205da206c32908190ec650d85c485670afc19c82ab0762087415981fa8c0311343b24599938a27ac4e044f58c6a266c24944bb8232079c03744838e760634374859888f70e7c707445b836a044c522442b812e0ba4084403980720cc21ffc8a70ee10b1e453877083cb079416343fd85723eca0e7c059039d0fde7778ef10d96116a1facfb30466191a1c4cdab16e22dcc6df81eb0ec104ee39584bb02750e167718762867f11c42e243378c920b5471642378b1a286c44a85c480932ddc024858d155e2274345868d04530c2455141c7888a199a0e2c4ef08ea1c620d6cf411e860fd41fe8b8882e32dfc2ac8170830b16e42e841359c8e164a067cfbb0d9e3ef2024c04916fa134430182030aa62dca024c13516f22dc42c688a70ee21bd40248185009211140248b770b1a2dc45be88a70ee21cf437a8b7317a215645bc81ad000218640768765019e1c84241833f029d06b639d8600830b2dbc020842d0d2e136428a85e6821b0ffc1c240cf97a20d4c2f38483067d01266d5860902fa0e243948b770b1a2dc45be8135114e1dc40cf87271c0e117c5b98b790dea14246df873d0e7607ac5e885591d8e3cb47e58f570cf61a245b78d231a6e1bbc164804109b216fc16b82fd035e06b47cc8e030e5e0714146833d08d611d40678bb108020dec18580b90d1612fc03e8229046e093c1f883091c7221740248f171c4609c46fc831f017e3eac723819d1c5a38341d682df0b2607bc1688336819f071c0e2872f16f219ec5b780410d123d5c2c687710a022f4427a85591d8e3cb47e58109011a025c0ab8649063e39242c982d11c72390c0f7842b0002192c7d5810d1e2e0fdc19b8185017e046c1bd80cf059d)) (q (ReplayFast.packedGroup 6 0x18c025826680bf01ac02f8266863306245b8430b8f022c2c1e4425984b22dda160c66d16ed0ace0618f991e82172a0d7c1af16f90aa6035805f04e100be0ec802f037d0a4618d81d797a6075a141cab1155e2dc40208b7884fb0a9c2a98b7c84b72c243c3413f8cae04fc52641af863a1af2093c6c3082d047627884f70b71043e08e843f021d03a65b9846706f22dcc5be84fb02ce0a4415880a903b2025431c4015802a2dca072c30f063100f65b7803d023203a2033c3ad0e910056072801516e22ddc0338b7911261a2c5bd8b7913962c2455f86e70e62049a033cb770cf62dbc1b280670c36096c5bb8c07002a2dc4290834f00021a3415481ae84b701ec0a7425789320aca033cb770cf62dbc1b2852f0a621a3405c83f304ae0aa4000806684af14c42978c07002a2dc45bb80b907e619ec5b783650a42186c0a78261035f06bc39f8b7c835f000404d84bf0dba289416041379e9a19e2085c7370565039649d8b7a818f192c0a7805101ad03160d78156802b2ddc33d8b6f002a186c0628b770cf62dbc5b984d700690316324814e815f2dcc26f815702ba185a04ec16705d209c2042c70f09f901de1ad87e280e71b6c34d4071810a01da033c61b029d00ce057827d05062e2200ac01516f5005e5b782c900760c2a00ac5190a62301c49d80150a9a026c04e8017061e2c24039803305e201fc5bb8067008219ec5b7406789ce2ddc33d8b6f059201c43cc806680fb19ec05c85d516dd019e30a81568067139c4e789d1098e2dbc1b882c900ce01f40388157006603a405c4071826e0544262825b00e1019e5b782c90c16095c072864d00cd01ce00a8b77013600042908c0716e61e0434684bf0d16133438486e502d6190200bc52f002a026c00b852116f2272c49d81b100e62c3c27a88930ad101ce00a852f0136005c2908b77180e15ec2b885310a322de44e5893b0d1206c4056867b16de02e416480651126104c5b98b7d16de162c0f884df019605740ab825f0076013403780c70189005e2c3851316f100562978c0700e6005c00a8b7904c213e45be40739612161c49d8b771396219c289867b11262dbc20980b90592042c2ff852f0a42301c5be873f064a130c20b83e900e61602360c6490da105fe1b78b731b7e371c0bf45a59c0217ec70e85a48a7b2dc45b78b790082018429e43ad84260dbc6e387731c060cf41d681ee83cb07945b8446796fa0c9423386c08c1b0c94306478796fe24ec105471f96e6076405484de8dd32ac454d45ef96e2079c01d845a8b1f1c242c7447b874611ea1b1c1170bdd075670781d4819b053c1b180cc8ceb34dc2df83748cb71f4415146559d8a1eda1facf4b07e91446238872a867f119419f443b96f624f428841f188ca19020f6cdd11ba62dcc0f881ec878f1e341e343379382228c25f41b79a462dbc69b85bf0f0904de0a88137036d0b5e4e6867483df084c1b78dc70ee60cec16b83371bf20e8c0f7871f08750d76374861902a900de5bc8abf0d25004e0098b7d08e200dc1a48b79139622cc2328b7f12762c244338abf0cae167a009c03706ba004c49d865b069222cc5bc89cb10ce237c28f401396fe00dc1ae801306c21a3433d8b6f0caa196c1a48b79139622cc43388df0a3d1956079816f0f0d144e49786548637065c289415382a60c6a01bc67b006e1a245b7859d16ea2dfc49d86028f232dbc16487908f2f080470645918576122201bc03716de19ea01bc591002613fc1b287970c9200dc1b9415b85ce056a0c8c57103211f9e17681a28fcb06240f0c4df03c11f8e359814e8b23015c5bc89cb10ce13fc5be844d065216421e5c82107950f4e40b870f07a51a7e41a81ba8cb722cc1a4865b1381049e5bc886716121a4c09385d7099a195a2b3c56716f1054e09281328027004c0a984710d121a7c5ba859d0cf62dba0a9c15316ea1f8c00986028fc7004c49d8b7e8fc30ba45ba463d96fa059c31e41ed83da055a254c0b50fc10f2e4ee83ca894712a42518b888fc3028c1f743af96fe1e041d743cb960a0f2a3efc157048e013c1c745fd85d20a421bcc1a106f116465bc838f1126245428f408980e6022430b451f8b222de2289c16b037d0b6e40b83c483370db41b885d0818b2dbc28985b9018a1742055c9cb0335004e2a680ab127e0ed400988b306922de455f89cb1382237c202401381560b6c0098b6f0cf5004e5ff84ff06ca092400942db89fe153402b8b79157e11344e5839506522df20adc15b04e1066e44e89c0830b2dd417482ee8213083428f40ab8a9a04242c380ab11660d245bc8abf1396101416d8b6f0c920d6c0b7819b11be2702055c67b01560ca45be40ab821217f422684ff00ae0e3c055818482ff05fc2bc87728dbf2df42ac86de830b02e40c2440f8d1a1a2c25f80f30d36103a2fec4ff0a9a015c2268b79157e272c1ca832916f9167602b82e90b390e561ca8b788ac31b1c271c835078905d608e8174830b2df45b78571180e15ec1b68371030a17442a7825f02ba129c31e4109821211945be41098212064c2ac8b7c872b0e3c4498915080906165b78371072a0612077c07d01dd0b6e45983490ac1066e5bc8c4f127a03cc16d819a85df2dd42ad816704c90b3e5ba855b0bf9069e27381a68323138c167417f871606443934109821211945be41098e6a) (q (ReplayFast.packedGroup 6 0x17ee1688ee88b2738bc2c945d99c5e1d220e9c1d31c09175e0e98e068017074c005417d82fa3812296c17d1c0d10ce0be800a885f176421744238bb210ca1c5c5d91c05084e109838a86df084c1b740fd81fa0e2a02ec05d16e50b6e16d8b7681bb034c06e43ad8a5a108a181c3030759068e22781a284b7096c5bf42fb90320bea185c30b16fd13c658c8642878f0f1c5bf44ef8bae2dca0bfc67b1a4613bc33d8d23042605fc71c867b1a46084c1b7817d0bf61dd432d88170e6a13c2277ce3904260dbc0be817f0d3a13bc09a86cf0d951b9669b85bf067917ee34e85fa8dbb161c3d746cf9b7e2dcc69b85bf0e1513f65bb865b1b7e2dcc36e817f0d9e13f469b85bf0e16172c69146dd81fa34dc27e46cf9b7e074c34e86cb044204d471c4389833e36fc0e986cb0d9e0e2232dcdbf03a6067c34e8e3909de04d432d86ca8db31114215469f88be1a7a2fdc4ef0bf604d234fc69f09dd17ee70385fa85570aac6df81d28da303f41b746cf81fa084c69b866d1a451b2e7038e0305190b0650d81f6855738e4155869d02fe03f41098d371a460b0235ec4650b41180e5ba8e0d073e180a34ec00b1c0e117a34ccd370b7e081a2e4c69916f915460e98df90016381422f431980260c622a4c0a509520dea12bc7630e6e084679684c10d22191c7d984a507b6095c25a86791f763ef42d682110b921db21d1c5510a9107561d181d48cab19545bc45579db63b8c09d429196e6065c0b5829083ab1efc0ea428184fe0a044e041a385da155c2be81a28807147c201461185ba031a0fcc3b503f109d613a8b7289fb1cd427e41d796e6140c0b3861105d2015c0eb422f8a9a219c117468f808601041e8463b8b9e12fa248c49116dd05667dd8fbd14fe18ec0ac8b710ccf07ac5b9413b82761d8a2b5c56b0b3d151e49783a0852f0a5c00a84650a8d115e3b186670dee115a169c43705a61a3a002c43d09c21b34002461196e6015c281861086472df419186bc89bb2dbc03d879086a30d442c384dc8baf0624011801f003613ec05745cb96ee19ea14ccb770d3a0a62068cb7101aa034455f85d70b9519966a68d4b024619942fb46c3888a02dc1b1427b8fae09ec5ba46b38b1a13ec3b843af96fe24cc1d741bf83ae06fa056ca1b06590126056804916f51a7e2d28134852f0c44603829687972dd41e5883d0d3d1a5e0c68a9888fb16041f4410988de042223bc47708fa1bdc773433b9c621e5c70d42d984260cea11dc23b01fa34dc1098d2316ee19b2151c5730afa2e220a2c911121e051416c82a284771a5c1c4823a8d57097c08ac11b063e0b7a046c117011a0452308cb7302ce18421ffc0f307fd08ae05180ad07d9089e115822706e11a9e6e387728d3703cc36445b7826a38e211dc2011c721d2a0eccb7b058a274411d402f805e16dc0ec4693863e2df2088c11b02210bd603f82f48ce32dec49782c486e72df428183728c07386c718437d86121ba2035caaf00d50bbe56482a682b31b340ac41ef9b7e2dcc5b88dab03dd0bae55782ea856f0adc5bf42cf876a0ee43018b7a80d70a0c18b837d16f101765ba8167005e0b3c177805d00d5189e3198627149a0c5c1b8437d8dfe0df2330c3050cc10bf618b8ab105f916e618b8ab10a110df618b828306f9129e3878768816302c45bf41ef83d607ba250c2350c41046e08d84a1094e16e2334c89d0df9166e2cd8b7c85f72dbc166881705f6039a195cee30ec60cac778465b8faa0e22204c40909920cda274cb770d1107ce5be8157063e0fa45848a1b0d9e07ca201cb710806101427483708827104c5b842b78ab20ada32bcb791616286c387872a8c9b175c01b42db8eea0b6a0acc5af02b207b2211c15510ea108a320c3090a0d02c650d80b080d701ac0ae81568c732dc40c4862281632c2c058463586121bca315cac915a2161230dc04d01ad021655f80848bfb139c13085a083bf031c0a781df04bd0b9e173809c8bab2de44e5869283bf2dcc0c382e900a2077a11dc40b047601fc07341a78026069c5b84491816e1742132c49104c90cae3b1832b122e3bba2e7c8a50db107d65bf81f506210e060b581670701172e5b8852507a1133e5bf84650b0e05c206ec0dd01b2044c26745b596e613ec2e7452996fe17c429445a1831216d22b4c2d50b422dd22b2c46516f9074e0e98dd102fa18246d58da917be374a08fc11f16dd14c65be8565167907265b780430391072e5b78043039503a62ae80e8818303045bd447b8eee1e0a1f9c66907e50eb623d81ee8387070c3b7424184822dfa181c303075903361bc80cc80cf0c0c033422d845a2dba290c79516fd14664a386a6828b051432d45158bfa2dca0f8c1f116f913f63ee8b7689ef19ec5bb41a78692069a27ac67b0f3108961128b7e882b18d45bd43c98dce2dea0b2c46f04320592058cb7f079231541054071816201c21e5cb750f4610521afcac5079501561af805489e31b2c5bb41ff83fe18aa1b0c3610d6511ae06a846a89c3007400c81ec898f008c00f81ec898b158c1f244c38a220ac2209c04109b10fce39e818d0e7603cc33840a196de2dc43908515029d00b6174802c80db1d6413840278142009c036402d812e00b21e3ca1b0e010dc62708b70863b02a4173431b878e2dfa133c6a3046501ae0ec802f0d55018e187830c8097) (ReplayFast.packedGroup 6 0x7241e8433395620cca0e4c0f90fa6072215bc4fb08ca0ada21ac101092d103e1c28e16810b02145be43cd939619c2042cb7b010a227407f843b0d520d5418488f107e502165bd80851396229c55784db0d9223b446e88f70f7203e430c868b0d7e18d21a8c811106a1f142084333902e1cd425343119436111a0e7c62d126a124a042c1cf14362dec2ac83b506222abc395893b112a0ccc0e78a1b16f6219c0428b710ab20ed41888aaf127622542828465056e272c2b543338dfa2a8c08088f10d42163c4e586ec856f06241a841cf96f62abc1128471112a0ed415b8aa30ab20c4443385110e1223c420741cb8ace0f340e78333039509b602c858d037d078613681e087ff0d4c13c41db80b205ac0ed43ef88ae3c821d5cdc70e610e161c585790eb50bce47088fd05e50e061c0839f0fb50e063ad86ce86f7225437e43778ec61a721aacaaf06122a6a138c8e111fa09c2179cef105e50d0e5858518867f155422487e6834b1eac0d242d59d9e0b5219bc75b0e450bce76d838485ab190c1aa42b59c72050a159cb1d127a03cc184879a84e33bc476d878e84af1de45bf423996fa156427283e883cf2dc45b784d909d6053a0f2c2a90ced022e045827704e107365fc8740838b08e413841c188e212e418b832c837324ec57e41a58f161734365414385aa1b82097c6050b8d045e6fc874481df3d447a582230466128205fc451088a1b2205dcb6f022e03ba053c3931e5a3cd2051cb7d029e13941fd8099839a0a6a005c6891a6e19ec691836f16de1a643988fcb001616343498dbf01321b4c0fb8a1d097d02667d58b7d004200740678d2306de14b45b785bf1d8e2de41558f1716f60ed47ab8bff07760ef479680230e5e0c545b88dab0c0e07ac1c5833d051a028c7cc80a71f322dbc2df8d231b562dc40f5833d07760ef43038ec716f20aac78b8b7b076a3d5c5ff802100460c5429a84810a4e14cc2728ff70756003471c8edb08f204d404c81a4814f02a4147816316ea38341248439001a164c76d84790dd60aec3c584891e7211541598ff70a5e38e403387bb1d9e0ddc12b40a387760ef43038f99014d002e010801d019e19ec691836f0d1234dc5b786990e6214b42df8fcb00160b1c05a80a30e6a3e646df8b711b56062c0f5838b067a029e1468d2306de10cc7638b7916de0aac78b8b7b076a3d5c5ff83bd1e5a008c00e872f00420c545be8fab05be14d4293853309ca3fdc2a9800d1c723b6c23c81350382026615d81b880172dec3e782c70e76229c04c867b16de17ec35c8aa31b7e1cd46d5867b1a460ed43448b7116e607ac0cf86ef0eb61b942eb828d0b7e34dc7ab8bff0e762dec39e83ff0506062c18b81e51d8e2de415585fb1e2e229c7968023003a1cbc01083151f962df418f800b099210d421b8401066e1a2c1f98e3911de04d40338edb05a21bac76782bb0f163b8c2448f390ec63d3c79086911e6a08d47a586790c423fdc29785350fce011416f400b9f562df42eb828d0b7e3b1c5bc82ab05060c5c78b8b7b0016117c0f58021003a033c01183151f9601ac1bd8edb017e029423f82df02ce0aec29a852716ea38347fb8f99087238e42c981b903890266163873b0e6a2dec39e83ff16e6229c5be8559063e02ec5be831f0ab22dec3e782c716e61cd45b8873b114e008c00e84c908020fb42c080a707f20fbc16f80990126025c179816b08e2139419f8b750a8a2a8c5bc8aad06a6166433d83370d1612fc3fd87f913ee217430e8381056a0b1409781430b0a074429883430c7d02ee05d833f03ce0b7a05dc2c70e6a2dc45b988a703ce0b7c2388aa3062e1dbc5bc804106f602ec0d8476f96de19ea3b6c1c706a613920dcc6eb037117ee50e84be83cf030c0d8406f8e762a6a027c1e7009e01ba1f5cecf0bf50f961f28bff07d51aae3558b7c828f003c27981468ed33b441bb4419927e24ec20c43dd96fa0fbc60283dc893b13ec24e450996e2062427385088cdf3eec53e8fbc86a3139c1a84315862a19ba018c7c30062121a269cb730f1a080c2a98b7c86ab1e2c36580318dee3b8a014c031005107f60fe835516ed07f60fe8b7486ab2df426b835509b61aec33d8b6f151e2df45b984d30b1a156432482610d1a1a2c0b7816302aa105c3acc0ed0c31136e49d866b056d0d561a7835509b51d2e054816b0d0d136e101875f0e2107f61a7835503fa2df42b18b7309a6163426d816705d200bc04b827701391c9e2c68b7305d2059c02681be8c37046430d45e391d2238c202425396ea025c2a98be10bc505d606181748427084c3938dbf05b1092e125825301cd171e78b8b7b1f56171a0dfc1bf16e50126061804907dd0c461828b0b06211d2621e81ed0ead1d1639186e10bb21cfe16a86fe8e631dcc2bc80fc8e531d5c2bc8422872b2abc1ca440b96f62c74205418596ea13cc0c2470b8e361d12326c64d16f11a8e2ac83290c010f4e1e98b7082eb011405f81748bc33e6425b8f510d461782380c867139610122f0c6910c8e19e42f046ff9c1a1d5a379cb770d111b9e27d87e48d9f2dd470782d51c2e1f6a34fc93b0e3103f607e87271b7e1e4a333c38b0eb6199c6d4445d88ba1a7a0efc1df16e5081e36882068d973bfc394469d9dfe1dfa243ceff090d181677e877e88ef181423b46438c0a3ba2168c2d108ed))))) (q (q (q (ReplayFast.packedGroup 6 0xc52071c0e301e20fda0bbc01900360c52097c1970bd104860cb8300820f2afc14f40f996f6098c0e740db8f161ef416a40b196fe1e040584017802e2dec06ccb7f0f02286c12d40ab8e022de2042c6c503d9018632a84b4802f2dbc00b8b7101561a240308b7d114e15641da80d90dba02145bd40d98e6a1c5c37e8471032502ae5bd80170d12041c03080ab01b2036c25f40ab96e22df42ac84650e6a1ad407c863511ee02ac34f893f0325043636d84be820f229c00b8b710e6a018435a80f908760d52082c9d309e1040e2e485fc81ff1f2410e4017802e2dea041c4650bf9005e07f8017010608045ba40ff8d1202165bc889d155e219c4e5840511c2021450f8a1d097d02165bc889d155e175407c88671396141c0e5400d830e0032041c01701062dbc21680410459020e344801716de021408181070666010404184e7044d020e00b8b6f010a2df407f8559006a020c2388a1b0e35020e5b78017010a03fc01a8105020e0d445be8083041a083c27285208203206c55682d681ff040c083833316de0104116836b044d020e453893b010616640384085802e2dbc0208085085a08b2042cb7d010a3b1c09084e708ca16840fe810105d61e82042cb7d002e2dbc042846508da03fc01a875e810b2df4086808509ce1af2042cb6f021a00d400b8b7d0ab20104042871a8203040439d8a950d3603cc25f88ed01b6120a090caaf114e048450f8a1d097d048635c843500de23dc34d410d802e2dbc07f8365069e1d7a07fc10d16de01040428ff7073e3d5c07f8a1f143a12fa07fcb6f02fe348c1b78d370d321cc4296833b0b6e0b4411d8ecf0c8600c47e588a70082016407f831706d22a8c7cc8eef09760bcc3a1812e821b229c38b86d3143a12fa07fcb6f0082089a042c2c101060c5c11340839436229c5518a9b11e21a2c1f9406196e2205c3878ab10e6a04942234017802e17d400b810702062df407f855316de02145bc8017020a041c1a8812116f601842f98b7d09ce1af423288a7056e0d9426d855903fa020c5be846502da04242fe40838612020c12e816f02c605543ac81f080c32df40308c0508e23f2c5b7808516f205fc7638e391a460dbc34c8d370e6214b400b81071ba604146a68375051a04d41688103066636ac1a88fab01c603c41fb8b7b114e36fc0338ecf0c8600c434584491db63b8c3b1869d021a173c49c861901da23c478b8aa302ee3014238853500e21db42cc41779fee12b47ab83b50ed904360428ec716de38e469b8017020e374c08183331b56348c0828d4d16f22df46df80671d9e2dec34584491db63b8c1b786990e6214b43ba8375051a04d432180e301e20fdc3b1869d02fe0b4401888a700c211c42a285f308da11bc3258fcb00820d4458e8059031a05543e686db0d660cb4568816b05222ab4189826d078a122c17482cd1c1a1eec39b810d125e0c440dd8ff702ee10b44d38293080d05de7cc87630d3a3c8c79d86d7042e3d5c78b85e0821b02145b78e391a6e005c0838dd302060ccc69181051a9a2de45be868b06de1a64398852d06ea0a3409a818d00c2070423680411e2e07d42168353014103fe1998b70810716643148b2b00e22c8c55283f301da23b416f89c102ee09fa030cfcb16de02145bc817f1d8e38e4691836f0d3234dc398852d002e041c6e981051a9a0dd4146813505a2040c1998dab00820d447d58b7d01c603c41fb800316f6229c2ac85f3083236fc0338ecf0c8600c4345844906123b6c77180610ec6173c30c869d11e23c5c5518317010600042ac841916de01042cc842d06a60282041c0711fee08947ab84ac80c30c245be88a70eea2dbc02c818d02aa1f3436d86b302de01bc47b816b0e96166c148864b062e0a6c1e282cd06e2020c0ab86c30f8e0182038c3a50c51005e042801716e2205c39a857703921a2200bcb7d0aa62df45b7808516f201045bd80590eea229c00b868b01fe24bc2e782f9074212fc05c86b30992287c343807105221c5c54d83c5062e0b3417d824f06e103fe3458b7d010a2de45bd868916de3b1c78b8d2303d634dc2df836f0d321dcc3ba83751c7214b41468135002e1564453804101fe3cb45be8f5716de05fc16882bb114e38e42df804103d6348c08087350e76062c0c68dbf1b5603cc000861900ce235c47a88ed1d9e0b547788edb138202e47718f3909921d8c24784c10d2208d4086873703b6139c1b281e683b73f2c7d58f99042103fe35980b901fe0c240fa84e70312136c1b286bd03fa0d3c283807102aa186447689c10992079a038c36516fa11940c4855902de1a1c3a585fd0492076c03884de83eb03fc1848f2d16fa3d5c5b7808502fe3b1c16882bb114e3eac71c85bf03d62dec6918fcb08920b1c38b8edb11c223dc1388dbf1b563bc479c8067091e3b3c17984c10d2208d40fa893b1fee12b20facdab1b7e2df42ac8f571f562dbc71c85bf16f201047638d231382132408687371f320842086c1eb0f76383404b809d047e01f200bcb6f010a2de45bd8b7d00822c742168353056e132c2ac83b50d16005c5b780b7085a2df4188824b03e9005e07f89b3134e0c241a6818d07e6217431782c505e2043403f8016869b229c38b834d16de10b454d8317014109e6125827903e90dd63ad8dbf06e9112645388fd11ea1f343e78618888f) (ReplayFast.packedGroup 6 0xb45b8800716fe2dbc024805500da2dea02acb7d0ab20ed402a80ca80db2de4557886700e2272c2f182c680932df435185590652140c1b9844d00ae0a54006838f09ca092436f840c805b01a45be808101de01240038b7f0cda059c1da855d005a0ba404b8445040201b204acb7116fe062c0c3832d09ca0c5c3ec837081032dbc0038b7f009203bc3448b7d02ce0ed45b8855d0db207e41748097088a01440f1860d0bda13cc04e80950102028c20f80df01c202640c581b481df1a2433d8e391b56182469b80fd0a5a2dc40f58dbf0f261d6c14681350cb62dbc69185bf00ce11dc0f58b6f1b7e01245be8167012e0ba44538f57000e2dfc2ae8ff71f963c5c15d80ef08761aa42c68727037e01441008649013a139418e40ef9d8e3c5c5bd86091a6e03f429686ef0eb60a3409a8b6f0b7e348c7d58b7d012e157476d80671d9e01d477184ad0ec605dc0bf820105cd032604b8445019100b601680b881b71a3434d40ad9c1a2dd476d810b0ec619943dd4049809201a631b879f03ed012633d804916f236ac6918b7103d6225403487711b7e2abc1968a1f143a2b245688b6f000e3fdc7e585bf1e5a2de41c38edb1c1a2dd41cf860908661184109852d0c063b1423a847f05b21d6c70b87db0dd61f0c78b878b1e7212345bd87751c72072c3bd865f1a6e3b3c21c87bb0656195479084b51e6a03bc080831280932dc4024800716fe2df42ac8353014101a60568b79155e22545bd873d0e7603cc21d80ab00d2235411440ad96e201240038b7f16fa15641a980a196de02dc020842d16fe08b426e824b09ca107203acedb0f56036a038cb79155e1cf439d88a701e612fc34d80ab143a234c28640499b5618240cf852d0c0636fc7ab8e0d16ea0e7c219846116e207ac7d58b7d1db6001c7fb8fcb16f63c5c3448d370cf61e4c5b78d230eb616fc37284390fb6171411084770f56036c15d84ad1b56067c5b881eb1b7e1a2469b87930eb619ec6918b6f0dca16fc21c85c51db6042c21e8e38800f0b0433d868916f624ec5b780a116f61e045878a1b03722dc45be8563078e01243d880070316072c1e280ad00e20b3418b828306e2002c0a881f88093028404b82e916fa158c0b382648017229c2cc4007878e028404b82e916de1e045878a1b03722dc45be856302ce001c16786d9088a02dc0fc860d00a214fc2f681e309e6027404a8081014605940b687a900d20262003c781161e286c0dc8b2b01422c8c1e38b7d0ac6059c09088a70d1604042a285991716001c0e580b9031a01a4000885d01da01d400580490c5d01d604b82e916de2dc45be810f0a6a11bc29b807503bd043e1748b6f012e043c5b8812116f2229c50d8b7d0ac6059c13a82df082e2a8c280831705922dbc5b880410c4e0fc421b84a28133038406f8371036a070404c40a1858219ec5bd8b7502760b3c5b88b6f0142015450d878116fa2c2c24281a301961a220d1ca1b0f020a2a065cb7d0652071c05b80570882140c1b981a309ca08e41ac8127019616041c7861b07360e7416e82a3085104ee5b78b7116f602842268a1b114e15143c08b7d16161214194850316ea04ec3888101037224ec5bc83730c022cac2cc800d0b0a0a9c2728249106a0a920deca3514661a1209dc93b114e1c64345868d11de23e40de85a30d2d0286050867a825b0ed41dc84948143028434440eb8e2a116a034c73b0cc5016e02d806901d502865bd80a116f222541bd8aaf0e761cf42f8859516f2219c58789cb0b3d0486345868d037a1a7c33483b111d60fca085ced11dc604ea050cb7b01422c3c71c8b750f020b0450d8b710372062c5918b2b039602b45568aa706260ea45b7810b016e11141b18781085a0b045b8818b0242033c76d8d370b7e348c1b786990e6236ac1c5865f06f63b1c7678ee30ec63cb42968603026a1eac34e8f39098213f423b87c3091207ac7d58b751c1a3f2c6df87bb0e6e0f6c11982351f32191c7d984a51f860d5c15f81fb0ea20ce47df8faf1f3a088c78b84b482432dbc30d8119024102865b7810b016e11141b1868b0f021c4445382c116e20d4c5b78041161e2df450d848516ea0b3c21680a116de10b4164802a814304b4057858d0a0a1a5c18b8001014104b65b8844516fa008c115831f025a16043b683e8839f1ef435b410b9436042a0e5c81109c5042e5ba8b7b0f022c3c0dc8b2b1646229c49d85990a8a04045c58811106a1a2c1e283f303963cb478b8d2306de2dbc34c8d370e6214b43018e39026a13f42df8dbf0cea0e1432f847705763b6c3d580db1e7212345ba8e0d05822dc40f58dab0f763b442ab84c11eae1a4411a88a716f61e040808b0f03722cac591893b0b3215145c58835017220441e28f990c8e3eac7d984a50d160fcc076818d10ba01045be85a71f963b1c0858ec71e5a3c5c691836f16de1a6469b87310a5a180c71c813509fa16fc6df8675070a197c23b82bb1db61eac06d8f39091a2dd470682c116e207ac6d587bb1da2155c2608f570d2208d45bd81010f022c3c0dc8b2b1646229c49d85990a8a2e2c41a8811078a1a2c1f980ed031a2174020828b16fa169c7d58fcb0a6a14bc16f8f9904221cdc0bb80e302660b2431341cb8e3223ac1d8410b8c5e0b245bd8edb03b217044cd87250bee042a0e4ce2504f6388a0bfc0230042)) (q (ReplayFast.packedGroup 6 0xc45ba82e90162156c0b3805902ae08040af404b96e21c5c50e8a1f097d00c6018873b000e18ec5bd403196fa19ec4538d2300ba00c45bd8f1700661acc025805716f21dc4003868b00821dd40e58067059a0404345892f163a16642e78ac915a202e4346862b097e06ec5c5830903b22c9c0bc8a3d00dd012e01987710b7e0404003892f00ba07ac6df836f1b8e1dcc5bc877506863fdc7e58ec705563d5c76d804b0b32173c5648ad10d1236ac1c484bf1a6e19d41c5833d0db61c0c1c0847902d61bac15d861703c60cd43c58775073e38e40e586e117163b3c3378ee30ec63e642e3403180661dd402e803100ae140c5bd868b00be019c16680070d1624bc02e8183030e2de402080330eea0d0c05880c104920e8405c868d09920c24275809480cf001c1e2868d05221b6c2e7815480bf205c31b83c506120a4403986e880633b1c5bc82ab00ba38e4691836f03d636fc6e387730a5a00cc3ba87470cea1d6c146813505a216fc69b81cb000e0d0c7fb80b11f963d5c76d89f1114e0b1c03486eb0d662b245688dab00ce3b3c0188ee316f624bc08082810b9e06ec3378b270f9612fc23186db14fa05ac1ee80ed1f3226043d980ad0d3a171a02ec03316f62dc4003804b8da618ea019c00701622de41b28b7d09f6119404281890066015c02e800700961cec39e865316f61a2c17c405d96ea059c2ad82e9035e0c8c27981e080b32dd402f8676809702140c48b7909ce00cc27b8349000e023403f4033810a001c4f888a7011615ec2b8803301160214003868b13e2024426b8a95031a1cec39e83ad128a102404c403396fa13ec2328b7502ce156c054828f01da0ba45bc84e703120d9402e85150b6a1c7c10d821909e601640f4804b00be098404d890700660e9c10240998a9a150a048c08b16f202140c484e7000e13dc26b807f011b001c1668b7b125e0e8405c84c9102e14f203fc77516f201041e28b7b125e173c25f847b074201fc264807c8117001c045816f0c762dea045cb7916fa119404284e70b420d3c3258365029e001c27b8b7900822dec49781cd09d502160428b7516e2205c0038637011600045bd8b1d125e1a2c0aa852505b61ad4558830908f60e841e989630a45022e0458b790cf615c42bd8b7d08ca0d9405c875f011a058c2348245049e06a408d865c811b19240a7408b800e02145ba8b7d08ca2de41b28b7b0eea0d0c2e784bf02de1482042cb7d09f611942ad816701520ac4045800716fa119427d828f05622de40cc8689010a15ec2b884d50172023404883d9022102361bc809f013613e2045c08b04020ba45be855b02ce0aa433b408b8c2602240ab408596fa11941b2846704920abc12881ff0a1501c604c8b7a80930134373402f889a015c0464007800e02143c0804916fa00bc038847108ca108414c830b0f6a0202038cb7b010a24ec0458049000e119c038819903420de41e3824900f6107a045c0b90116021449d80490de6025c5be8167000e13ec2b180a90c7a00bc174846700e20364044825f01ae0144070818481172dec06f80850cae00be01780d916f500be0778b7916e22df4038800706ca0124174818908ce059c27d846509e6158c045802e81df03bc5bd808500922df40b380070ac607c40768517155e219c25f8a250e1903be0428b7b0f0224ec12d83e7144a12fa024c04916f502f67628b791db60e1c3c7404980922dd404280bd1276037c070cb0f0f021cd45588a1b0016229c2de810103960bbc55240df810a01c4003893b0f021b7426840c18efa156437c40bd8092195c042404980922dec042878114360a2a024c07100922dc400380df16fa0d940848649020501265bd804916f2021449d89cb10ce229c4e0868b0d1a1334557870d015612fc4698516809301245bd405b82ae0c7c23e4049810a2de40708049037a219c55780ef16f22abc4338085161e1e045be80e116ea1a040de8485025a0124276883b16e2001c27d8071127615942ca85e50e1a03041ae815501da000420b83e902d6058c07f80bd00b6152a077c70d0a5103860428b0f16e2001c5be84fb0f0201c422280b706c6286c24284ef0e222de42b289cb03e603d448a876081bf2dec0428781000e00543884099876a24fc382408580e2001c5bf8085012e0ba45be84650ab20804324809d04ee03a2042c08501be001c5bf8b7d08ca156403883650a421c6c20d825108d102165bf809916f203841da8b7b139619ac3648c490c9a0212070c00716fa037c5bf855908ca064a06fc00716fe2df4232855909f601c42bd857109d2038406f83650492058c20b865d079e0f5408880b881bf037c5bd40e18132001c5bf8b7516fa038403883650eea11942ac84fb0c921f6407780010b3605ac39a810c81df1d7c234814e81c32dec06fcb7901322afc3878b750c6e205c4e58b1d10ce291415688930bba04f42b7862d061103566918674819716fc69b86750e5102665be8099000e2dfc232855916e2062403883650195034e19381ad0461032e5b884e716fe188c20982490fb1028e48a89130ec204ca04ccb7911261a34042cb7908762dec4338b1d13962abc18482b30ad502063f0825280e32dbc33d4007800e1cd431b868b114e0df2036c5af0d9a021202aca1d05c5001e00386888093034c06a8764805b2abc05540078cf6) (q (ReplayFast.packedGroup 6 0x51c0b8c1710301060e02c83b708aa1a4424c86f100e604f40c0c06703f503c62d88f2d01e1056e0038b72824b1d3c08d87390e9903c60ad80f1009d01fe7ab8059076e1154092404f9e5a3c5c5bd858300fe013c3aa417f8bba1ee20adcf1705aa16c404fcf1716f6160c03f809f05c9029e3c9815881170edc053808a81df3c5c0778b7a81a33c5c0708f3501a103be2c1807f01e61912071c67d026e03bc07140238046006c10082e90aba025c0ad4159866e050e0a1815882f338e415a81598dfe1762094cf1701c23cd404580d10d2204a2068cf1701a103262d4869107fa11540644129846a02c208bc7bd0b61043676d874f021900c61b780170a5a045c2bc8030824b126434886f100e604f403381fa82371da41f740f782361b5409240d1825203dc06840e19db60382094cf1716f619f439980d19db60342087c159020f08c408384b481933efc06440d39f562df42d480c91f7e034c04a40c9893e0324094410d86ee1ef4087410b82161ef40864133802e103a094c133025207ea0b8cfbf02bd05b65b98dbf02d902c61fe849f00e607ec03380b1019105b60f5878481433cd40b6808b0036007c34880cf0de202340a3813d014105b679a808b0d221bc424f807303f6019c09e80c90b5a1d9c2d4404786060754768804681570bb42af80aa81470dbc0518b7282cb2dcc36883aa80d33f1403440c99f8a03220afcfc50705051e7e18068827b3f0c064413b9f3e3eba099cfcb0ea501ce7e5807282533f2c22140858f860212092c4870109048e15d808482431f0c244411b890e122a018c0310519045e3ad828c821f115c34e410d88ae3c8a085c7631e45041e25880d8820b100c0474101820a0402008c68916ed003e007801080bb140402e4105802e199a04dc13508ba026a00bc01716e502265b98b7d02ba022414d40df82de037c234400993fa0022081c6df00b5040608b81eb0095012600e8048813b025c2b1809c81ff07ac5b8406f943e01ba07ec73d11422a6a047cb6f16ee19ea036c5eb00d9008600c8020800b37e46d48e0d08462dd45b880050f0900865ba8021011e2f3c13740fb8e6a2ad4196404980320122072c0e5029d012e6fc8da9042638045b8804b043e1b842f58df90e8a1b84036c56900d9013e79a81770e9900fe1cb803f009d03e66fc873702fe05dc18a828902460852077c0ef16f503ce6fc85ab0e5a1d24077c1c90ce61892076c7db0e7e164a071c0d9096903860858f2081bf044c2d940919f3e024206ccedb039e085206bc49f1f55034633e81370b5612cc25a40bd9e2e02f2066c44506c5001e0038b768147028c10940c99f960d5a060ca1d08b102c67cc85a8815b10b42f3842481532df40b3855b056202a437d40ab889e1622004c83d0011028e2bc86a68143019c0fd409f9e6a038c3a6401781fa15e400b409b9db611fc3de82d081333d2c1114095897a3f02048c2b91f690236323849a81173cec7a840859e72123203fcf391ea101ce7fb84ae80d33fdc22940679fee112a02dc05b16f9017e584870a80230044064405d8afa0cfa025c031085d00ce0d280748063084c1c54017840e1dca003c67b000e2dec2e780170e7612fa00bc00716f600c45bc8017112a2abc2e78a9b143e12fa018c007016200cc018804b00ba2df42ad8167016e08043c8823f04d10176019804b00620d4c00380b116fa156c5bd83110141012e00b8b7b000e01740258b7880bb00c40198353008210b405b8b7b000e2dd41888b7d016201742b98c010afa042416487910cfe13740508491029e00ac1d9824f047e13942f3854f02360394357818102ad0176018803306a6010421680b716f6001c5ba831116fa02c4084822d04f1012e2e784bf0d16287c02540598576122a025c8a7155e01bc025832c809b22741aa4033802e2dc4019847103ed00ce019804d16e2005c369800716f6173c58e80330e6a1ad438788170eea0f1409487a50f3901365be816716e2005c1608241006100ce5b88817002e1cd45ba86d303ee28745bd8b1d0d6a2ac43878125000e04a407d856f10ca261420540178062005c00385870161005e00380b1002e11945be4017809a2dec0188059163a00cc0038b7d09f60a3c15880ed002e08bc44a89f103ae0a844838a8d0146179200bc67b002d0136018805916f201345be405980b202c4003405996e2016455f8b7b10ce1c3c58e805d08e2291202ecb710e1e205c02c8abf16f6219c58e80330062001c5be84fb09861cd409283d10086017449b83c30782105406685c30c66051a02ecb71157e205c387812501a2001c100870f163a2df427d84c3157e219c1428107099a150407c405980b22dec0038b7f12661e04268405996f21b74018404d800e0adc05840338062001c0198587016100ce0038b7516f600cc5bf8b31075d00ce0188b7b16fa013411782b716f222545578b79163a2dd43ba8007125e272c3458105079a02ac2cf868d12220cbc1e58713006501365ba8b7b00b22dc4387881701a2001c34586310099016601886dd16f101365be846502e200c2025c73d006500c601880070a262dea019c6530aea0552018c00700621cec31d8b7a8063229c5be803116ea001c01980b10ab6059c3b8858d16f20ba40258041037e0134345868d06120cb418b8b7b125e0e842648549000e) (ReplayFast.packedGroup 6 0x1b40124115824a0382039c49900e604f4033c06703f5040e6df806d0aa103fe6df806d1bf2074a033c00700cd02fe00380be81f7001c0a340f9800e060a079c007030101fe003807e81db001c0944069800e01a2039c00700e5028600380a081d7001c12b40e789a62dfa071c0070a41037e003871a81bb001c20d40d38be22dfa068c0070a7503360038192819324ec5bf40c794362dfa003cb7b1276031c0038b76818f2dcc0408b7c803b19f41c9801c818b056c04740bf899e2df205ec1190c3d02b625b826680fb010421689a70ba601f2049c2c903120bfc06240079612001c049401595620052055cb79070e3b6c7628f2d0dd602f4042402196fe0efc10582030efa001c01040618cfa0e4c030409b808601042ea40938f1a16f2012cdf90049021e5bf8007063501ee3c586cb0dee045a03cc5a5013501b60ad808e80cb021c1704025804a03fc0764007800e1aec5bd40619bf23cb4071405b8d56023a01dc1c90ad20772017cabf122605fa014c7c1026d00966fc87db00da03b200acb710592005200dc41304c1005618b828306e10046216802a800f229c047801516e62ddc012801b15c62df400880cd000e04240fb8b70800f001c5bc801515ba2cc4571812d004a023c324844500522ddc00d8ae70efa00bc0478b7d059201041a9814f03862dec192858b0a9a06c431381d91336152a017c1f716e100a60478b7d0a5611bc0564025811e02dc00a401b802a001c5bc86dd011d005600a868916ed0056012800715ce2cc43be801b002a00a45bb867b0172023c5bc8b7116fa1194324802f041a17f45b9402f811e2dc4164867f03222df42328649052e0e8c017824d0c722dca017cb7109ce023c0208b7d0bfe06a4073811d0802016c0938079064a0652014cb7316ee1cd45be801b08ca023c0038649004a2de45718ae716562c8c3be84fb06ca2ac42838ac9005200042cd816b058612fa014cb7d16ee1194047814f06f21d7c5bd810902c60fec14b85990cba044c121824d0d8e1a3c30a815280372b8c00d81f716ed006e01d8ae316e6023c0038b7916e201041648b770052009456e8ae716fa1df441a801b005e141405c84f50d7e2dec42e85ef03b206741fc80ae80772b8c2a28b7715ce2cac591803b15ba2b9c5958b230fde2dec2cc827f054e0e940bd403b96f60cb42cc85f8805f023c0038b7916e201041648b77004a2b745718ae716621df42dc82fd01721a2c27a86bf16f60fcc0ab885d0c5e0fe40ec401b9a6e2b8c00d8b311b7e36ac3c98165011e056c6fc8b7316e207ac19b81791c723b6c76386d102fa169407686eb16f20aac23c8f9905922ddc7ab8f2d1f560cb412c85b905fa13d40db872f019e0c5408680d10242160c064402995c62dcc04780070c922de45be8c370efa00a457183070dd100a65b88b770592010430386f500020c942368597065a105c18b816b06e2037425f40278ac22dda012cae315ce2cac5918c37077614e41de8b7b0b322ddc012802916e6181c5b886ad01f60c1c564856104f900965b9801b011e001c0ad8df915ce2ddc3448d370da205f4598867b1a4616fc00b8e390b4a026c09a868d0d1602e45bd85991e2e14d428e852f077a14e41dd8f571d8e2de476d8f2d1f562df4055802516f614e41b2824902122dc455880de804b36fc33a810100ea03c40918691046a00bc16e82e91c1a009c5718b2b16461ab4012812e804f2dc46d582c903d6009a017c08f0c36001c5bb808f15c630dc3be802f059a0b245b886ad01f60a74564883504f900be5be80ab011e056c5bc84f505822dc438e810905a6055c08a80c680530de45b9402785a605b47cc871d01a203e437884b501a5009656486c6800f02e45578b7715ce2dec59880bf011e2b7428783c90262272c433800716e20b24571877d0dc61d74012813906e22dca012c08f16e2219c4e5875d0d122df4334823716e6062c1b185ef01d602bc0f1831f07f207cc29a83ec800f2dec4338ae3157e2b74573850f0792272c2b580110262272c5bb835f15c607dc55f808f000e2b9c5958b230dba166433d868b03a218fc1a0802510ce2b8c55f8add0bba04fa012c7b91222244c15e8145050e1b1c08f88350ed6104200ecf2d0cfa04dc079806080372df400d850316e5006e226877d16fa0ca4047815b00ca006c012801d0c9200a40478b7100760b2417a802680532de414a837316e5007600d806516e200bc5be8b3106522b74571877d005211bc29a83e3003a2de404982948053055c047815b05922df419483e900b612ac29c83bd0a3a00a45bc829506e62dca013c61516ed00960478b7105922df4093815100f6146c29b82e109ca009c0438025036900a635882f504a90076017815716fa0ca456e8ae70a6a16ec1fc83c8803711345be8329020600a400e801b00ca00bc5b987df16f20bd45bb808f16e20b2430a410396e601945b8802f16621df4081407b841e023c03d81270a36182a081c373011e2df4324803509ca0924081406596ee0b045bb8b7300262dea003c00716e500be5be8b310652023c3be815b00ca05c40478c37059a0a7405c8b73032e00ba032cb710592061429c8064830b0ca4226857e82e3023c0ad8b7d16620ca43be81710a7201920b8c44d0afd019628e80650d0611341f241478de2051c2d481708303)))) (q (q (ReplayFast.packedGroup 6 0x2e6df816516e236ac005400d96ee02fc003400b96e636fc0f580a68013127c0334001861e2ddc005854d08e6000405f800880172dc42848639059205440ab84f4801324bc5bb8ab1114e151c39a84bf0d1a02543458641139a1e2450f870700122b240a080270501001e0038b79113a2abc0378b7b005a1a3434584bf06121aa446a846a800f01ec04786490d1a1a2c18481f716e201ec5b98b7d021200441ff8b7b16e61a2469b867b1a46023c2df8dbf0cea00c40078e0d00da0094081822100f60314346868b061207dc0f7847716e23c5c005868d0d160c240fb8b7100f62dcc5be8109018a3c5c3448d370cf6348c04785bf1b7e19d4018800f1c1a01b40128103044207bc23b8f9903d636ac4538b7b0002173c0a78f2d006a0d4c1a58f57000d002e35f804d1d8e0b541f58021065a00540a8831500b212fc006811307ae05ac55683170f9a2b445be88a70d66004449f8fab1f3207ac1648dab0a8a02e400b8df91eae002c01c83910c1e00f4213803f13a203b42a38f2c80231a34345830903ee2dc403d8b7316fa04240628f170d1234dc33d8d23011e16fc6df86750062003c706806d004a040c11081ef08ee3e640f58dab114e2dec0158f57002200042e7814f1e5a00d41a5800680231a2c5be802b00f60314346830903ee2dc478b8b730d1234dc33d8d23011e16fc6df86750062003c706806d004a040c11081ef08ee3e64164800d0172229c01086bf097e1acc026832d062e0054089815107ae05ac01c860f007a1d842dc819b06ce181c23684f8800f3b6c03a8e390f5606dc0118f171f562df401080cf16e62dec09180070a061acc070801101163cd439780c8800f2df42ac808f0c922dcc003872d0e5e02bc0ae8032800f2dcc5be81091f56023c3248583042e01cc37886911eae10b41da82cb016e017422283530bce13940034039862a3b1c7ab8fab16fa033c0ab872d063e156406884170952029476d803909c900ae346868b061207dc5b88b7306a6023c03d82c9085a19ec01580210212179c0a780470002055c35f8151002a0cb2023c4e501c900ce303846d0b35001e07f8df91b7e348c05185a5026a11742b68b7d0ab23eac5b9808f1a6e032c2df86490bb211dc019831f064a07b40ab817302ba02241f08607022236a41ef8f2d1e2e0ca42c88289036e011c06c807501c212dc25a809f0f5a026410b800680672df420b812705be058c0ab805b016a0c343088174804713840628df91a6e05942b6879302863b6c0bb8b7b036e3c5c086811500b211540508faa801f003c5b881f70da6287425f400f80f62df47cc8fab018a080407f8dbf16e637e4010808f017219ec344868d0d16348c69b859d06123c5c05185bf05d2008c324809d1db607dc2d2861b0e5e38e46d581ef026a033c0b680790066045403f8791001e08f4075401796e602045be4011811e1cd40548b710dea025a006ce39018a37e433d8d2306de05f404786890b7e34dc00b85a5026a11743fd868d0d16013476382d116f20c240108b7b1f320044006868d0d160c240fb400d80aa080c3fd868d0d160c24006832c80ab36ac5b882030ff601ac7ab8f990d1a0e640328055155e04aa032c0c51e2e023c0208e391bf219ec691836f02fa1a242df8d37002e169409a845d0dde02c423b82c90d1a1a2c18487fb16f63b1c1f582d5114e2a6c02c80651f562dec045869108aa01f43788a3d1f7a01ca03ecb7b01161a44378867b0172008422a8073019e02843078f2d125e0822008cedb03ee0cb43758b711b563eac5b981ef02da0b2400a85b1021a3c5c0a880f7022a0c540458737042e02b4378800700e61a9406780111ead0196062816d0235016602c86d501090036047807b018a0c1418b8aaf05062de4032800d06960d14324814f0e422dca006cb790042091c5b8808f00f60cc45b9800d0e421d840ab830f0c92053a032cb710592054403281aa80d71a3434583090cf602e40628021011e26d44d9871715360d545b8831705062de4164842d007a0d1c1c6806b06fe055c2a6815100fa19840d5407b96f6039c38840438086177c05d402180422dc439a868d0d16229c1be402180422de404782c909e90086557889d00de008450e84be8043023c44e802105922abc0378b7b00f61a2c5be867b01fa2dcc0aa81090002192c05d4021955e031c07e8b7b0d2a01bc5b980d300410376796872f0b05027e796809e81a316c43a6803301f1030e09186d500b100b65bc889d005a2dea04dc0b90cf6174204bcb7102a206ca03dc89d013500a6796865502163cd4014405184020ba406880510c92025c17b807a80933e6407d8faa808b025c2ad820102ce027401182e9009207941398157063e127402280c3087e1312064c2170191034622889f9085503261fa8072810f2dcc5bd8b7d018e032404340bd96e20b240a6818e810f021c04040a98e6a0b245b84095914e2dd45be81670ab6080432c83a10d7e132405c86b3017a09ac054826880f7157406e80d1049206640b081c507f5019e09d80671f3202540af401d9e2e2dec7628edb1bf2056407785b10d221d3407d8f35003901a61bb807b0b623c640098eda804f052c0a4802680cf019c034409381262dc200dcbfb0035020e0848082817b02f45b740b182022dca003c007016101b60998b72804b) (ReplayFast.packedGroup 5 0x2dc4164800716e600540b7814d01b6237c0824005811e002c5bb8649000e2dcc0018b7103120b2460384e7017a006c1b286c10492018c00b84f48007229c005801d001a2ddc003857116fa15642bd8c0716e6000c277805b1f56023c06282c91b7e37e40118e0d004a348c06580131db6008471c80ff1a6e05942d281350f5601e47cc8f57017200145b9810916ee001c27d8189011e0b24324804106ca13d4360826101360924023865106da1d84057400596f23b1400789cb10ce2afc1c385b100d2115401780370862013c01d8043122a1a4421e87610de200a406780d70b5203ca001cfab004636fc00e8d37001a03145bb80071c72023c2df80251a4600146d48e0d1bf203fc0b285a5026a2dcc00980791db600847968f991eae3c5c03a80c308aa000c00c801f0b5617ac06e86910de2035c0708f350cfa002408780fa80073c5c7d580031a46172a001cf99001a3d5c07f80c51bf22ddc0038e3916e6004c6df801d1a6e059403c85a5026a008403a80c308aa36a40118e0d011e16fc796800501c2004479a869100061bc401380cf01ae131c0308048804f3e640068f5701fe03146fc8b77000e38e45b980131b7e007469b816500f2169409a802100ea030c22a86f101ae36a4011808f0b7e3cb400280e11e6a000c39780cf0cfa0122012cb770cf5000e7cc800d1eae03fc0628df916ee001c71c8b73002636fc00e8d3702ca01e42d28135004201d406184550de2035c0118e0d011e16fc76d8f2d00061384030800901f616b42ed82e50ad2041a011c08f001619245bb8b73000e301c1008b7d0ab6059c04e82e903ca03a2010c08f0b7e008c6df80210146348c2e5402196ee2dcc0f58e391b7e03146fc81590b961a24010402396ee38e4062801d1a6e012c33d8d22803b2ddc344400b803a2de44e58b7716e6001c005801316e200541b9401d96ee2dcc003800b0026023c5b88319034e02f41a4847300a5002e5be8b7316ee001c2328559019a229c335800b003a00345b9808f16ee001c0b4836516f2272c43386c90a3e236c3458640803b092406f805f02de11a40898ab1018212fa005c0231db638e40478f2d001a2ddc0038f9901fe36fc5b980c51bf23d5c5b88dab033e07ac2d28079026a2df423280830ab204244538b791d8a02ac0668aaf01c6272c43383870dd611543358071080a1b2478b8d37122a1144028878b0166002c3c987611c1a03c41b180cf0d2202347d5801c804719240474009812200247d5402181aa2dba00bcb7109be024a00acb7909fe023c3248057089a0d841ad80770f4e0c842a683948023022c5bd400f96f2001c00985130155)) (q (ReplayFast.packedGroup 2 0x3b6c0028ec516ee001c0058e39018a37e407f8003033e169409a83eb16f20e1c2d8837701e21a445b98b7103d636fc6d586891a6e1e4c2bd8c07011e15c45be80451c1a1d5c0408f9908ba11dc05584551226243448a864f0ec210f43a18029011a03ec7d54009800a2de4433800d1396229c5bb808f0006) (q (ReplayFast.packedGroup 1 0x12fc0b786c080032ddc00185cf097e2df40b7800d00062ddc2898b79000e023c5b983650d8209240008650800700145bc89cb01ea00347ab80210012) (ReplayFast.packedGroup 0 0xb77010e2dec0068b77000e000c2898b7900020d3c0478b730b9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008008000000040000800000000000010009000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008008000000040000800000000000010009000000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008008000000040000800000000000010009000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 84, 87, 100, 155, 174, 207, 219, 229, 230, 235, 250] 0x400086008008000000040000800000000000010009000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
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
