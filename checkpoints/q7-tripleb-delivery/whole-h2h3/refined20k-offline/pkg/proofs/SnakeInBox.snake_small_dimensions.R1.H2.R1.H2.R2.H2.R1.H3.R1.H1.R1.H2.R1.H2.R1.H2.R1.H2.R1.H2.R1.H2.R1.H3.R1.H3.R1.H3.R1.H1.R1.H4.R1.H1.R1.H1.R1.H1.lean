import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c63867)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d44e83d) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5b036)) (.fork (leaf 0x1822c4568a9) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x1822c4578a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2e45b897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644a889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239464869)) (.fork (leaf 0x1be27c4d897) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18628c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a453889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c718a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023e470881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45a899) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2944682d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x73066)) (.fork (leaf 0x1622b448831) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346288d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x4e01c)) (.fork (leaf 0x1822c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x10d1e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x10ea1b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb5563234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa33462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023fc70881)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xde19c2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19626c45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x15222414809)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45288d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x6a054)) (.fork (leaf 0x1822c456891) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822f45d8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1da3446688d)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc738e3)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0x12c828))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7)) (.fork (leaf 0x1622bc54831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd219c32863)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44888d) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2e45b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e63ac71863)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822f45a8ad) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3446784f)) (.fork (leaf 0x10616f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1da2f45682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1be35c678c7)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2844f897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14624c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2102202402803004)) (.fork (leaf 0x1101b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1822844e821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023c440871)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1d239c728e3)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61b43582b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xe618c29833) (leaf 0x12781e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d45683d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce38c63867)) (.fork (leaf 0x17626c4581b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb6565234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c53867)) (.fork (leaf 0x10f19b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1322240c809)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232462889)) (.fork (leaf 0xe21a432849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2444788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc588af) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1de3ac738e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x102a03) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x85)) (.fork (leaf 0x1e22c4578a9) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a626c49883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5783f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee35c63897)) (.fork (leaf 0x13224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x138840))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc56891) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a839) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1d639c71863)) (.fork (leaf 0x1722644b889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c69897)) (.fork (leaf 0x18622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x79072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1101a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227448821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21c434867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1e22c457891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf61cc35863)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc53837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x10f1e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224447889) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a899) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215429845) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5d64234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744d88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x14227c4d88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x6b056)) (.fork (leaf 0x1e22c456891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744c895) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc35867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x16e29c4b837) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62744d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x87)) (.fork (leaf 0x1822c457891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc53897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de3ac678cb)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822f45a89d) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3ac738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43b869) (leaf 0x12a824))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb4d62234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a26c4681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20238460881)) (.fork (leaf 0x1622bc56831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c4784f)) (.fork (leaf 0x10a16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778d1)) (.fork (leaf 0x10e1a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1111f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc29833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e29c4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232463889)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235464859)) (.fork (leaf 0x11218d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac728e3)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xda19426845)) (.fork (leaf 0x1722dc5a839) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6d66234)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11dc0d54381914e2f4c452437f8f3e2c8a185c30b16490df652e837794fa0dce4198a4286e3093c282409981322c842e28b2686df1314595436d846e0c7c40588ac86cf16bc592435787ce0fbc037841104690d5623b84790df50d3e58e85550e161b621a6c2410cfe19da1a0c15707fd0cde595832f957a2a9a196c7210e4a0c22195c69f0df50ca6120867f0ced0c9e49e8bd112750c965928987158e2bfc42c890717b22422191c787063d0c864548bcf11590c7e45c88b3046d0c764258a7511490c6e2aa88b910f90c661db831789d6130218ac99313362cda189c4ef15de2c82184c94506110c464bc8973166d0c3e1ba835b061b0bd417b822e861707344868309929208da045c08b0e850c1e59084eb060b025c0fd430389d613b43b74301821e044411a42ff95962af426442fd91aa236411841cd964a24240e6890c85a70b4c16a823485f73f2c7ed427384e63832179c2731c150bc61398e0885df09cc70342ed84e6381206cc0d91a410bae06c8d1e85d3036468e42e781b2346a172c0d91a3109961328d1285c7099468842e184ca343a16fc2651a190b761328d0a84cf099c67a42db84ce33ca168c26719e10b161338cee8583099c67642bb850e323215bc28719150ace1438c8885630a1c64342ad84e231aa13bc27718b50aae13b8c5884f309e4626429984f2312a136cc3d053209b461742a7853230aa152cb170d510a8e589868c84c32c541304061962a0182150c81714090a7e3818baf0e010a7634c870085371c1c34286d684fb08f42d088e10b2909d60828b1a84e738040008e0284df33dc3458cf884d71ddc3bc877b0efa08dc46488cd166d00a658d81010052041a134c9d113a608c2133cce9048233aa132cd071a12056635286a71642056459440fb99ee2dac67c40d99a2a091c68b400b8016333c65f400b853603641438c8f04fe320413e8c7104ee318407d826704d209ac137826500163f647eb8bf08017002c5ff426584ca3032137c273182d09ae1378c2484d309ac61a426784ce311207dc27518a50366143827f04e209dc13c8ca3194a32446498c8d18fa31fc6398c6d18b6313407d826d04d230b46178c29183a036460d40fb987a30dc07d8b1a853732e465442998532306411c8c1a853309a460e428799060914642427f84e209f4637427184fe0a1c138826d04d230fc6208c39185a30bc6148c1d01ae306a143c279189d09fe13b8c5c84fb09f413c827518a109f613b8c5e84f3311c0018c4884ef315411e8c5684eb099c1388c4284cf09ac1338c3284d709bc1358c2284df09cc1378c1484e709cc13a8fd71faa2fba13ac00b17f909ce1328c0a84e3099c1368c3084cf09ac1338c2084d709bc1358c1284df09bc1388fd51fa62fb2138c00b17f509be1328c0884db099c1348c1e84cf09ac1338c1084d709ac1368fd31fa22faa136c00b17f109ae1328c0684d3099c607826904d63f3c7e68be684d7002c5fa426984ca300a133c26704d23f447e78be884d3002c5fb4267980a099658a8c0080172c445f9400980122e8c005425180122e84005424f80122e7c005424d80122e74005424980122e4c005400780122df40054005800a2d1c0034247800a2d140034245800a2d0c0034003800a2d04003400180022cfc001424180022cf4001423d80022cec001423980022ce40014237962e2c4c5994235962a2c44598423196262c5c597422f96222c54596422d80162c3c004422b80162c34004422580162c2c004421d80162c24004420580162c1c00441f780162c1400441eb95fa002a0f3ca8d00150756414800683a7209c00341cd9046001a0dbc821000d068e40f8006833f206c003418b8fe2000a0c4c7ed0005061e3f38002830b1f84005417f8d7e001a0bdc6bd000d05e635d800682ef1ae400341658d6e001a0b1c6b5000d0586359800682bf1ac4003415d8d5e001a0adc6ad000d04fe33a8002827b19cc001413b8ce2000a09cc5d9000d04de2e98006826b174400341338b9a001a091c5cb000d04862e48006823f164c001411b8b22000a086c58d000503fe2c5800281fb161c00340f98b06001a07ac581000d03ce2bf800681df15ec00340e18af2001a06fc577000d03762ba800681b7150c00140d98a82000a06bc53f00050356003853d0009034e003853b0009033e00385390009032e00385370009031e0038535000902de0038533000902b60018531000102ae001852d000102a6001852b0001029e00185290001029600185270001028e00485250015028628e8008813f146c004409d89fe002204dc4fb0011024627b8008811f1244004408d84ea0012044c26f0009021e1368004810309ac002407f84ca001203ec235000101e6118800880ef08bc0044075845a0022039c22b001101c60b2800480df0584002406d82720002035c137000101a6056800480cf0294002405181460012027c0a10009011e04e80048077026c00240398102000201bc07f000100c603e8000805f01e4002402d80ee0012015c06d000900a60348004804f00bc0004025805a0002011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17de3a58b1e8beb1dbc59045f3800e1f8a2f8c6d9163917be00087f28bdb093454b45eb940e2ca22f4ca0f1651179e1278af68bcb001441645e3940a2ca22f0ca0d16511466128851881d303a458c45df8f322c8a2edc2450bb517764878b248bb324f459345d7926e2c9a2eac93f164d174e4858b248477000411d45d1921a2c922e7c249136117361208140874309241d045cb848e1b022e4c23d010503b60768b1881cb039458c40e781ce2c62075c0eb163100ce11c803288031004594440988122ca2203c407165110162028b28832f065c58e419183222c7203dc00300f506360c68b1c8327064c58e4195832a2c722e3c2410ced07fe0ff8b208403080459041fd83fa2c82119c0070465080e1018b208b8b1b5458e45c38d9e2c722e0c6d7163916f63688b1c8b77094457f45b792762c9a2dac935164d16c65548b2a8b5f2ab459545ad80122c0a2d5c79f1645169e3a18b1e8b2b2aac595455b954e2caa081c103163504060808b1a8987130c5954327864e2c9a291c23d0b2910763cb8b2285470024291413b963a05240ad813b05450b4620b841d16690ace58e8a5d0da9012e025855b163909e616882b319ba337c66a8cd319522c6408b8cbd198632b413c8c91017a324a159c2b3197d16963cc8b22831f063c58e428d851a0a4c11740bf818202fc11745a386f625dc1ae43af9aaa1c3c6ab4387875e08ba017c02f00560e1a083c1071635151e11c88350ade151a2cfcb19016a0454073429d8e0e0a722ceca770b33291c5ea8a3e8ac7158c61d42b38566331a26bc4d71f3d165e26b8f9c8aa7154c63345498a9231da2c9cb251006262c4844591963e16a42c6458f947e290c25e88650a8d163658f877b0e8d162e240846d16691626592837b1006244216bce7305ae39d22c3cda70efe36a22c2cec712963b222c1c71d038208dc2c0c005046915fe6f382871bc915f66da8db71b4e36a46cd8b7b1b2515ee73988bb1ce915e63b58b208aef0d645ae83628aeb2cac51d8aa681c72c640728b5b01c515c63d4879888f32a1423c8b288adb055c203456b8b52262c2b3c31f0a8208da2b2c35f170a0d62201c94712862cda195c8d711b60c5e18b8b2a856f092c20883ea855b11fc0b68452850f1f4c591427f8d461bea138ca770655099e2018b2884cb08e42a340fb9066295444040f1963e1d2c5e0874681b32c8434d87790ed9030e47088dd0461002e07d856501b2099413b8d0504ce0adc156800b04e209fc1438ce519ce32a40788c9119a6318c0618b1881e331ac63f85671922334c63980f11635159e6468c7b1916328465a8cbf19950ab61568c9b195232c215bcca9056e32d4666800b19cd15966918d2c81f7350469f85651a5e03ec698456584ee340417182eb05b7348c695427785b615941598ccd04ee0adc65b456599c60acc6638cbe856709dc6588ca884f309b464b427784da0ab464e426d856615942b3827704f2158c13645678aa631a22b2c54918f1158e61b8573187115866f980071be9157e71780051c61157671e88371c7d156658d8f0107223c0a26ccf7114be3dca26bc4d71f3613647cc44d789ae2caa2abcfbb04a23ef215dcfc300123f1215bc2ad19420aec2a4827f18f90ab615b85570aa60ab22abc54918f5154e6318b1f18ca0d9a2a8cb271c42206471141fb83f62c822a6c6890e85152e59086a30f921dc22a4cc73013231d22a2ce6d1d023a0c7398e751cce2e2c72f4543848a08d22a0c7ff110114fe4c38981166d14f626c8a99099514ee3bd8779063d14e63a48b1e884f3d442138f528a6f20cc52a8a448a6b0cac1184533963e2af43a24531963e057c0ad87448a5f1bf429380fd046d14b62928789073914ae4838b248a53070c59a45278df6057437e45258f1a1e4418f42a58df61bf40ac815d0549131e2638b2a8a432cac56f89c51549147e4de89bf046114763698b1c8a371ea43d78b19163a01240734517902e24fa28ac843109208c2284c0b516351416208841304690f061e183c1045d140e46388d1046d1406592890d1796243a27fc909164913f67a88a1b1ea513ee4af8963046d13e638b8b3689ef104c0a383ea89db104c0a383ec89cb10245b7840289bf091c20981470372059a108cda7042236a226ec7270e4a2cda01ac0351631136e5128a1f166d135e7cc8f9b157e2c9226aca1d14462cda268c939164d12f64e489c7046112de6ad8d6e896b1fe4487410982122c6a259c7a1164512be33f8b1e895b244459244a9902e2a0c1c044a7927e2edc49e442d885a2cd224dca09179e2832249c6810ced124634f8a0488a33e0c1268f84889f3d447a98a29145608da226cb1b0217088c085444b82162c6a223c2370ffe2442082cb1b16ae041204cc099163510e674b8eac886729f44198a4288573c3c1248f10884b29f452543fd9f4a0ff2210c7731641106e47488f106b10ee61dc8fae87fb0ee47d643fb94162ca21ccc18b07310fc658e86df0da50ec657583b087c729f452143db8f8a1c2438043d98e121c3459b43d59ea210547a943d3963a1b8436943cb915e2ebc45643c590f22f4c43b43b99f52093c7d543b18d461daa1cfc81104610e7645a88b7166d0e6e3688b1c873304f4118439795a62b7459b438d902222921c4cb27127a2f6c49b420b9b4e082c6d4438782ae) (ReplayFast.packedGroup 6 0x1c8652e871790f62f2443e47058ad229f445446f78b42148a379c5a912251bc6206846f080d1bb63bd85b90be91bae5938309046e202c2ea46e38aaa21ec370c0fd0a391b7e59086970ef2182236dc17f02c2182236cc87901ea2202223cb2506160c242d484468daf0c2411b87ff0bb90ab622d82ac88d311a422946d58b4217f2369c77906111b465928237061216a42ee46cf95962c92366c5a7026a14e2365cb251592164a259c7a909651b1e05c80bb045d1b060e381c50d491afe34d86088d7b29e42d64197963a06445b481968d7705bc117449b89362ca235cc8a51152067c29743a787520e9c11743bf93aa2cac1df89cb16511ade53e8a3e8d1b2c942d08ac9164a200c34646b5846e0c7c40688ae8d671a1c2fe46b1936e26e411843ad942e286411b4387875a0e1a357c03d017605ac01946ad89821aae0e381c5045d1aa60a885cc835b06b40d8823489cb1394594403f807e05d401946a793162c92352c295052e08ba347c8110bdd1a36592897709fd1a0659187a90b5519e659185fb0839154e7aa85528cef3cbc7a346759e5e3d0a178cf231dee0bc2339cecd1dc1157e2af8ebc8ce33a8475e466f9d423ada317ce791d1d18b61708e628c57393c731455d9c9e39a2158c2b10ab915862b0855c8c5336b46e146279b5a3722312c5711b2d188e6c08d968c4336046ce45578aae35ba160c2c11a99187e69a8d4c8c3b0b046a3461b9a6a351a2acc5590c3618bc79245598ab23cc230dc61b05e218b477c461b8c3218ac77146198afe18a4767457f8abe189c75c455f8abe1894751455f8aa2188c748455185da15fc73d42ed85c2157c73242e18aa20ac417082ed1c2d15462a88e508563185c15886211bb5185e30a861f1b8918562c1861d1b5d160e2b8861b1b3115c62b886191b0515c62ab86171ae1155e17286151ab90b9616082e51a910b0616e82c11a6d144e591816d0ae22c7227ac7150372160a26cc9b904821a7c341867684a31eec128898714ce2b1c57f44d795f61cb21cacafb0d550a9e57c868e80cb0e5403241cb89ea072a12ac51304a90856289821484db09b466182a70aae336a16ec26d05ba1364662445188a2135a31ac63509ad18e622886388cdb18d431c466b9e9e3d82334cf4d1ec1199e7a78f5e8ccb3d347af46639e563cf2330cf2b1e75197e77685488cbb3b1476d465b9d863b6a32ccec51db1195e7618ed88cab3a5c75746539d323ab2328ce6f1d09193e7388e848c9b39c4743464b85de396a139cdcf04e519266e882728c8f36946dc46459b4636e2321cda51b7519066bb8d8c8c7f35e46c7400b801635a231ec00b1acd09b631e826d193118f664a8cae85773ecc15d42eb9f620aea171cfb31f6d0b6e7d88fb684ef09dc6a842ab84ee353a005c2770016354a13cc2ab1a7109de31e82db05d60b8c13c82771a0518f61558d3c8c770aac69d42bb9f6a0aea1dccfa70771135e7cb84d68c733e5426b45979f26165a31bcf910b2d11467b784508c6b3db422845639ed6158a319cf690ac5154e7b385528c633d942a945598c5e3c822a4ceff0a910bce77e82f288573bec21585591e1110ae2158f168c5f18b43178ef50ab23c12317c42b1e2518b676f862b9d9618a675a86279d3e189674686239cee15fe730855f8aa23932177ce1f05dd0ba670e82e885cf3864173455d9c2a0b822a8c2ed0aba157c70985511c49157e2af8e328abb157472042739bc609ca16fcde105bd0b166ee82c48ac3376415842ed8c420bb42b08dd70afe37a22b0c5611bed18866e0861f9b5618766ca861b9afe18666b686179ab218566a282e5858234ca16eccd9054d0b062ab861505ca0b7467d8cd7058118566918d248aaf330426ccc9519550a66614829885f7309c14c42bb85f60aec2ab8fc085770aec7e442fb85f613642ab8fbe89b30aec7e3445188a23e0426c8f7888a311447c545638ac63dfc26c8f768ac711447c445538aa63df426c8f748aa711447c345498a921564786454988563c6a179c2f30ab23c2a179c42b1e310bc617885591e0d0bc62158f1485df0bbc17885511c590bc62af8e3a85df157472442e985d20bbc2a88e2a85df157c71c42e98aba391a173c2e705d2154471442e98abe38da173c55d1c890b8617082e70aa2389a173c55f1c690b862ae8e4284e709cc170857f1be10b862b08dfe85bf0bcc16f857f1bdd0b7e2b08dfc858b0bc4162857f1bd90b162b08dfa85630bbc158857f1bd50ac62b08df885570aac174827919fe0b82155cd231a510a9e15382e705be0b1467e42a79a46349a14cc2b10a92154c1558299054e158a2a0c9a7164d145e3bb877b0efa1de411b853f0a8113e64a3894309f20c22192c251064913be27584ef0a2e2ca20a0c24102e605440a0461384a22bfa308ca5d06e50e463088391163518464b2835e8c1f09041d481450281020e11e80b1012e020a249c241092518364cc89a70a120d82004c0091605125656f8b2915c62b941a08b20882f1444521429b85362c7218cc31916550b66236824d082e0b6424a427d8bf209f2264cb1f0e962ecc3a44167848e104c0a681ad028e059a262cb2b09922e442624105820a0422057c245015d182e2648b2a8983130459544cb89962caa1ffc3ff165118263b88b208c0f1db459046058e8e2c7a2fec745163d))) (q (ReplayFast.packedGroup 6 0x246e2fd85f90461040e0808b5b0205246604c85b492232c8c2fd8910922f2b8c557491192222c8a48ac055020924463d485de921f2af4557490d80aa042225acb2512ee12d240ac15f0dfd1f0640a85ee8407266425441ff9642080c5ab81fe8bff17fc3e088128b4b2c8c3d485a4900f29dc41e8806921729745254905920a2c8a484c5ff0f821eba483c80f09a123465718adf11a11f063e08b18920b1f2434048d19652234459047af96321ea43d78b1d0086039a481cb1d0292064a023c275008e040247cc57b1cf91b6658d8107020a025402a850483a7220436c81d3046d220e5958799164e23a42ca405181ca0144073487788aa11a20e0cd551aae06e40e0823490df056435182668fd7044c08a8b348f373d04332866d07723d247ad86330c6e0ff443742dd84da0b744168cbc8c3b29c445b879e8aaf21dc3f5429984de350c58c82991952187425b88550aad1e5e43b879a8e7f21dc39f463590ee18d232fc7970cbd0bc6441879705e1154e43b85528c6321dc318455984de220c3cb88750f2215647a3442b8f2e10aa31dc26f0c7515863c8856085c309bc3c8887505c239a2173c79105cd185613788750c2a3722174c79105d1192e3c8864a855709bc155427984de09e2160c87504de0b0213bc26f04ed0bb6137879110ea0bb2158c8750f2209bc158462d90ea09bc3c8862c8c4b09bc43a86248b0709bc43a85828aff21d43c8826f0afd154643a826f0f22154474748f590ea09bc30e461784de21d430b48f390ea09bc30a8dc291df09bc43a855685cb09bc43a82e485bb09bc43a82dc84db09bc43a826c8ae309bc43a85711b39190600586408c7f002c31f455f84de1e4443a855e8cdb21dc336445190ee114231cc8770c71158e43b85628c6721dc31946639106198a330c8830cc10bce3cb82f28a931e5c777854891cb220c793480591063ca2287c805164913c62788473071e089c28782a291bb2c64088804301d923460aa85cc8f331e6459348cd8afa35ec6c2478f8f261e3c11b481381d62d2407447b590261ed2464c5d3179217423f9cab90fe5231e58d80b5020d22fe53b8b2886cf0d9c58f48a785020a1411748a38b72134244ecf5110963d4a44bc87504de0b941d784b6911b26644b8488b85ae399c7258e52911321dc7a587e90cd618e43198869877218dc1fe886e906b20bc41a82308c7b20cc522400b84de18f44448d43110e21a400548898556002a443c1b51a5d220e78e83bf1e3d09be67b8cf9110609bc58f488382922c7243bca7d1ef521d614c8b188f231e44592486f9f720aea434c27904ed1b5e36b8b2490cb011c01d80e890b711d42294855875e34c2429c47507fd214634b87150e01212e5198a31046d121e243847714851c9645c8724909322ac293831e905b335408b8cd28347068c2f0419f83a6067c2eb482b963a1c2c1594829846212f435083288ddb1bb4590482780b6208a12fc23b0ff6097c412ca7d1149208e01e8032904319fc2de481f96562b8c2ca481d918a293c440481b88ee114a359cb1f0ef21aca404cb1f0ef21a1c29c480794ba292a400cb1d14ca1a241cd41b790f606dc43c477384621a443b941658b4e059430247fb84ba08ea3fbc0410065068e0d185e28feb1dfc1eb47078e0e1a5c14f4785863e1e123f9c9b50b611e0e3c188808fe311e445447ef89d613322e4cb1d0e0e1a1414d8ba90be1024e04985c880132b7400447598e0e08da099c5b50eb2175409982368fdb14141f547eb9e9619ac39f87e99eb63d741ea8f3f1e891f9e7a28f568fcb2c7c3bd85a907af2c7c2fe8bbf0c0909b6654826c85f70f5c203429985f6012c14c47e39ca6399a0dacd55036a355a3f0cb1d046a06b402181968e0b22e4382477384d21dca3efc1590e411f763cc84eb0b291c8659482671706101a370c5550dc21c823edcf331e89094e59288051622094a3ebc74b0b891f5616d82ea8f0f09fc35187868fa7355438e8d568f9f35f46c247cb96421a5c380817908411f1e59086970c1205e438047c182222c6a3dfc9d10f6913ee76384fb1d9104e642c84fe826b04e409a85d0801329e400447b994ba29023dbc4ad026e13fa3dac7f90bdd1ec620184ac8f570a44145822e8f4300dc11740af812a02ba3cfc8a9179a22aa219ca5d08651e766aa87151aad1e6e5948f4107aa19947a48f5b0e7d1e6656f84f316511bae3758b268f2f3bc43538ef28f23383c4028e108e73103c39c478d8baa04cc2da478b900627b23c4cda70f1e36a23c3c0e10e011db63bb876c8f0b08dc2b387ff0f072ea443f46bf96421de435f40fb900603ea098c36701c904ae66a8cd3025604c411a47818b8e08c23b9c2310cf6171a3b8c51f0a6d1dbe40589408edb1df459b476b9d7e3b523b0c0fd01de1c0a2e4c0850b911d7e76a8ee88ebb08f4117405d80ba1aba3accb27101617540e988ae8dd71bac18485b68eaf023c59a4755863e08dc40588ae8dd72c9c5db85b90dd503ce2de80f30b810ace159874b977e14723a4ca7704fd1d1e79b87459e923d6a3a1c38b0aed1d0640b8a75115d1cfe3368633077218dc16d83fd05d51ce62068b348e6b20443fd89bd0bdd1cce3bd82368de31bc4594473194ba29dc521472d86be2e1c1ad47279b0a366a382c705179a1c92390c5550e411c962b48a7d1155) (q (ReplayFast.packedGroup 6 0x2b466d98d7d0c45189e31382c4959f056437d4acd96562aec2ad408d94aa26ec5204071811a01c411a4acb8aaa08da560c3bf097a0ffa49bc9371cbd2afe5938abf16523e845768fa2957f3e842798fa295732c947448b2711b63a2a31fcd6b1aea18fa55bcda108592ac60ac84f314061c82557c77f041e2c82354c1450d5123365908d931b3e2332547c0a70ade2a3a263cb2b098e1302556c375152902fe05f8b1a9557249c7a448479082211c1184311862212b2554ca5d14891aee0b886ba954f18a42b04aa58ade22aa406c80d11552a7e6d3820d1b512a6e1078d7b1b5236143b04a9986c22e241af4a97871602d41ae4a95871602d41b04a9395122c6c65f882d05c92a46118868b0bdd2a3e28a879e951b0be41ac4a6f94de2a2664880bd19252a1e6c38d9b14352a163de8e6a94ff20ec41f8230898f2e5c2634a6f84da32fa534cb2506ba0d644c588f10959298e592897709590fee1fd8bd10bc129860b9817506190e0e1c1836b06b9294e0b8816f061928461628db11b8d26b63518a108b1b16344d64a4d828a0f9a307c57300b622aa0aac1550c1d0b1640282c48ac320142b042df900a0b7a324c8050c9109ce402827285db2014176462d900a18b22a8c8050aa11fc623a87f08b8713742e144fd9e7e2ca42158f490aae19ac799873f1e5a13f47ad40c181820164019474794fa28fa2d8cb2b157a235c2d846539ca639b42a2864d1d2a194c75486571d7e255476a866513061d1c39f48df8cfe240a197cb2b11be0cba4b5c9bf12d51f3e6da842d0b0e1f3a524c31f0ace155438b4137826e240447e81d293c3297c4f083bf07cd1c0e2b487028f1f1e3c58f4a47964e2bac2df85d694731a6438887008f972c843e58bb70f8d28ce59087c904621a7421047299aaa1ca46ab4a31964e202c4a284a6943f1e2458f48c19ce6230473a4a1b9b6635ec311493b81e624ec2e04a178ade229250acb290bc62f742f543f99e7e0fe47a04a139eae3d6427e8f2d0ce9283e2f88ba90b8128361f3814982922c7a505c0cb01a61b5a3d3c7a70f662cda504c5690e161bf2503c3670bf9281620185ce881711d42054a01964e0c2446785b9064d01be03783ee93ff086c2d3485390a62ca24fec095129527ee10d85aa93f31e943e285aa93d7293c5368a4a8a0739cc2818e7493d31a842e349e5965212141a0460796422b5c3be8606900b375410d8dd284ef201413b89e31a9509de13b8d6293c735546ab8b771a85275653a8b28939f096411d49cd903209744524341965213ac1a049cb907a26cc53b8a551495270e0b88826836706cc0d78b3493832cdc3be8ac30c09175e59385b517b2175a4dacd5f075e26ba4d8cebf1e923b544c18926935f34c430f8b1d1abe35840da8d430c3526b60b2823681871fe406185ee93573b4476985851d6619ba4d4ca7d1495206640c8b26934f2ca43518a770bc5269640b8b2691e323c459348cf964e0c2411b880f0ba9191e7ab85628c87191c3218da71b52367c6c98b7b1b2120865648b1e8cc739cc4678e748cc3208c58e8239006608c402588208cbf197c33145498a92198a173c5490cc10b1616282e685570aac6b1480584ee3592331c8050cc510ae4028f3885df10ac7668ee685d30ba43c882ef1cb923961748e588f7b0ba472b442b88562392179ceeb05e513ce5938aef09e62c8210dc7bd04362c623decb1d0f7a2c7a4bdc51f12f504be055812e815f007c05749a19632044449880ea922f235c48b42a185422ca2441c4eb1105209e05988268f6b20bc3da47bf90761efa39ac83b0e6912ce2598b22807f0a2401f456d965213ac2b64829815a20a24a9c05912a523264648b248013268c004499f8cfe171a30fc63b0c3d267658d8095020d265e55e859493232b8c2ca498f847608ba1e0c3c10475263633f85a693130edc59444a7894e2c9a3f9cb2b11ae2b7c3f94985847208c24c1cee905e50cde59589d3066d25fe53b852692f708c434e896a92eb118420683ee903f207c59546b98f921ae240fc8d7157a207a4b2c8d712c925ce46b8b2a92d71a0c2e347038e161bfa07ccac70b75037e07c80df0e0525961348917957a245a4b1c82904610ece1d983b5045d148e2d0852292bf0e2c1b248298156029c41440bd817a2c624abcb1b020e2d3408449558cbe19824a9c0b302d6208a4a8c4fd1651253e17288ef096e06d46a1494d964e1614592494b9636041c5a7844a927f3b4449ec8e51dca10aa3acc70b0eb124ee0bd8236823b3354669811d16351d7e75f875f05e524e61ea844f165124de7398b8b1ce919ce33982f0926b2c8c3e485aa926717ec2fc84bc91d7272451f431d902e0c722fac5f51786181a367c6cf163d204e5948413029e1c82150ca7505411bde4098b18825f0bf437b41298e7204a4097850491cf2c846c885870ec3366c6d842dd963232a416e4747900a1d1a108c0470359082e108820b166902be18080ae81030ffc040840687630ec4590468b91ce23ac118452391d616fc291457d964608c42fc841c85a3044c08a82d1060110b66db857d1b22366a0dbc87b036e1d8411b44279ea23d4c213842c837f369c3c78da8837706ec0df8b34829305243458b1c926302c4059822e925f2af45924927900a3cda492c7ad14c616ea491c1550e41247e5948477080d) (ReplayFast.packedGroup 6 0x12dc31085c9197e160c6d98dc7058a239427780b5152e0e2c271835889df397c40b88330af639ac39286511d0210e457e86571d523afc76a89830a921a043e48d9311e6158472a8e6711f22c0c7528ebb1da224f42158f490cd61f54339866f0c5e18ac3168e4b1b4e36a41ba879309de0d7250bcac715862cda4d3cb29164e205c419872508863a6c7c78edd087e11142208a8b0952269c2b98d931046188c543830d061e371c1ad8af31c960b141bd86cf0f7a2b8422348278f4a03c238ec0b50716209c2b3c30d06b113be2a0875489c72d1418642c3858608ea234cb2716462ca458c8a8b16421f24351878715d61c0458d80b5142e0dec1ba881710662c3c45185eb146e05ec2b342b18f96111a050cb2705ba18ec13b863f1602350c6a589b515fe362c3218dbd04e63b745918b4b16522c6421f8437088611045458b5f1d362c6c4168cbf0532361c55b8dcb05be0ba458f8b591f1e0ac43e48d93150e371c16288e501422ca45938b5908862c6421f8437088a110440284688143397c40b88330af635ec38286510c4610e457084ef0a820d742d1836b06f20282158cb29164e36f45af8b1b163220b465f829905ba18ec6a18d4b136a2bfc6c382771602362c55b8dcb05be18fc321827305d22c7c5ac8f8f08862d2c74d8edd1e7e32a421f8437088a11045458afb1a620ac421b8445087e11042218b5f16322c6c5948b27163e2d6440284688563397c40b88330af61c1432884391af6138c2a089a709de364c0678a1f0f3a1a6454386150562113c38082c502f623941fd8b630e39138e1ae85a306d60de405080cf01aa1a6429387010ae61c54271810495c32c9c79f8b29019e287c22786290ac21c745708f2c96c726cc79644e381a203340c840a1964e0c2422386cf05fe2b241f780a109c60c4c04787eb166a134410f8099020d04de1ba8a5515921b2c2c485a114fe04da57dcb29164e2d7c58d8b19163e2d642218b4b087e10dc222844115160a74402846910661c142778541132a268c1ae85a306f2111c36782ff15922b1c56183ef01420f6404786fd0fd62bea234c46908f62a5c1c583790fd60b3c08244ef861213ba5b0c83b0f812d7e58c80b516350b5e31682ed0c5e0b5c7254b5d8dae2d6e5d98446942f2c9c594844308822a2c1ae8a970a82285a277c75509de16a417f88c896b3271456f890e96af1a1c4f64b558c5618ba3e0c7f90f812d4e0a484c8969f08c42a785bc969b25244644b4b96562ca44e28b43163d2d1e0818b1a968b016c08280cd00652d0e5958abd0ab52d0641e8a4a967f0c040824b3d8a822bea2a6cb1f1592153259dcda7155e36a2194c69f06512ce60538a0c94271f442d6471d964e3ac42c2871c8fab3cfc79a8a131e8a1f52599c1490b79242e419890a966305242e047d59eba1f52597c8030a55228e593894911452a266a18a8886d30e141b4835c961f2c3c594496b8d3a25aa56bc81715ad2a2647a8a888ffb15bc4bd468f8ffa1a3a323c665124e191a596c56310d11c7632b871d162f25543324b15955e08d2589ca551066292a544c4b710aa0bc238ece5f1caa15147338afd11f23aa454446479e923ccc7ad8f450c8e21a238ac7150e3a08da40ac17910292a2675f8b031daa3a945444b119b4e36c2570c9b315c12c3e57582a095eb28f42ad41cd8ae61bf209ac1cd026a08da01ac03515e9289e316862e944328845138b36941b2ca45068230961b05240ca4b0b8ef61de436b4b098d9e0bfc1f983ee960f28a411b4abf917a08da50bc817134f2ca45938a4715d6269c51e8a1709792ae659584cf09c2132a3eac5630c7218dc1dc83fd0fa9284e5948f3f1e8a284a544cebb13063b44493893d1e923ccc7ad8f45129f18e47ab83b90ac61f5443ac63707f9201659584cf09c6182a3cbc4cf09a62cd23c8c6cf15920f9a030c57300c10b7654482dc8ca72ae455f865289fb2afc27e4619957e10ac3cb42f19ad62a244a7426f95722a246b5880505e21e4443a826f0c323b823cdcabf0f35155e55f855691132afc4444299951235ac14c48979ad62a2444b4b05957e1e5a39fcabf0e7d156655c8d6b151220142ac462f957218ba170cd6b151220141704615951235ac30a46559572195221ccab908710b0654482c0856335ac54482b08c5b2a246b5862c8c4b2a246b586248b072a246b585828aff2ae46b58a89100a15fa47aca8911e9185e5448d6b0c2d23ce5448d6b11e523be5448d6b11dd0b9654482e484db2a2413644b79ad612da2b8cd6b151215c2320cd6b0c81002e6b5800b1aee363a2afcab91ad62a24402855e87732afc1dc43fd957e0ff2581cab91d252c066b58d7495ff35ac6b94afd95723a5257dc57302092be638685ec884b29544dd88330849283625e86a10bc5237e18f879e80ef19fc0a488df00ee063a078c0f114192bde120830c91270fbc1f984ca912315a444888930612129a191c52d06460e7257ac04d00652bce59584cb16f2130a578caed0bad2bbe0b2830a95cb0ad4082436386b62d841b14ae196521a6450c83fa8e671de43994adb828a173256bcaeb134d283630284c90d9e2832020c0410181046610f81191339052e0a585cc8eaf0fac3ab809b87ce026c1f545519656133c265809107dd0bb66b58ab915120bb431789370aa121a655f863910d1)))) (q (q (ReplayFast.packedGroup 6 0x3aea30ac61505892ed63678518975b26643a0412594de26bc57f8d31163a2a1c6d882f1041633540928cd296b70dac1ba83791c962eb2458c8b90ad222c2505cb5b1415241e57587330612241a307c6650c1d2ec653f87c104612ebe25b862089fb3aec76a84fc975b109c32948dd9af623ca3f6c5bf16f5165e319859683071a8c2bc417d86ce1bdc087813111ba05f40c187ec97570134117413990be04e21e4cb1d07920f3c5a4c1951692064a5d3c9af15fd2e9673f8b02974724f417982e717433ccc2158888973f0a1c4634b9d8a3616aa5cdc2870b552e5e595826916852c164938b04972b0d9c37b4b698e722da25c9c3bf074a2d0a5c7c115074a1e5c1ab4b8d96e636c25c5c37505510b4e2328375009209ec27b82d305511e6e32b8ebf0f352e261ba804910d621c409884fe970f053c11a4b698f2e146254dc4b7000a2a6c0e0459788a218c41dc859705c60ff415d451987de2da41f444638d9e13fa10cc46309a60de410c8518970b0ed41d987ab0d5d2e06024846506ea229c1544b63822604545b1830090ff1ffc459887e96ff15ec73e4b7d897a16625bdc23101b61bea5bbcabd165527064e08b1e96e7161c6c945438ade12f2218cf511ea6113c218842f0a852db66d38da9162b083458a452582d214925b2c22302011cf66c98db114362d940df473b9b4e36a40df820f041a16020d7c73b0e7a17420c8c1af03212dae2158f4896cf051411743e587d62e5c1f24abf9ce639d44608abe96cb1f4c25b4b63828e1d5a47cc8f916052d867338afa96bf02d458d4b57807a08ba096c12d02511e6e76a89551306249c3cd4b4b9b960b7a5a2cd5f15fd2c3e5218bdf147d2c3627a8d5695f739f45814ae18c3612da568c04b009221e24e5ca55136629122a8c5511ea513f64c18ed109f9172e34d8a190d0e1de42e546798cba3b544aa89830cf126d625b8d86934f16644f08a4289fb24f427e48cb896e188a331ce731cea198c4658b3692ff297c52149718c6221ee2cb83fc9093395473348279cfa2c0c75247459aaa355c0e082450e291cfe6c3873e8d2b249c7c786948e7f36444738d9b15a11c967a2871d9d4a3ccc383cebb127d1b466e382c48d5312dc6c38d9a8d2b3d247ad863310d1185e30b85608cf31994493860f8e8a1cfa2a8c42f086208d2296c9b314ea14da0e6c3090eaa08dc18f8bcd0ffe1792060c7c90e0d01d626787970fd606f403a81cd04e9028659480a108fe11f40608977108a2c8c5458b2713321d041ac88b3117224cc48d8a4b10b22c7c1fd86d08323085c0c8403f80b202cc01f447d938e1ed2235c6050bfa086c5864271900629545ab40c1814211fc419847d08d62c8c5a58b29163210fc21b844308822a2c5938817163e09c4050847f08821114221843f16322d2c5948b2701822c7472f857b1b7a0b7431d82770c7e2c044d78aff1b16190c1398d7b1b0a2adc6e582df05d219446988b1f16b232a458d8cbf105a02d41788e9b087214b42a08525134d14b658d89530aee1494186427196422bac58d88a3016a19e43078b1b016a2ca4575881715161504296835d0aa21a6c1388a15028a0faa2a8c37906d6090458d80b510662a2c18f8137115615cc2a8460f87021d042eb8573063e026434d82710d7e28541f7828709a6133c307467990662c7452e87a90cf22c7459480d50d0a1a6c49d85ea8cf30c7c45785410b460d741ba8a488c1f1fac2254551828a026c3ab87eb0443088413a452d8a8215dc58d846992a60c321fdc67b0d2a171a060cb2916462c9c58f8b59014211fc40b883308fa11ac5a58b19087e10dc221844508822a2c52e87a9163602d4111860f136609442348b1b016a1ea459388170a82268c1ae857706f20dd406083fb09de254c292830c88d30e043a0857308d213bc4a98525061a15dc1ad8551070a0de40d987eb166a112c10b823303a20774260446991722c9c40b83090a5a11a2307ca8b121514b657385d48a4b071435444ef8d0a1ea42e08179099111a618f85a90a5a03c21fdc8b9063e15ac29680f081832c6c05a85a3115621ec2b9804b020a03043f5830d038a2012191c525064509c6594869b145617aa050cb1916362c9c59180a1165210fc21b8a8b016a25dc41e89cb163e09c414387c50fa213bc4b4893316c2292c4f5891b14b2100c34f85c7064e0fec0a4867b01321e441f58447085e10c4234870489df20f44bb899912e109c65938b29151609c2234c301129509c64bb841d0cf216ac2fc893316c208c434f82710b8e1c040b1873d01c2111a1acc977107a25c2050c2dd0c7609dc31f8b011a86352c4da8aff1b16190c6de82731dba2c8c5a58b2919522c6421f8437088611142208a8b164e11a405081c5163e35ec5ac8d851f1e2adc6e582df05d22c6c41680b51d3613bc38e8e5f102e20cc2bd8cbf0e4a194414c8439134e15044ca89a306ba0d642d1860f06ea0c343e487c51c96208c6c987bd0ae6188c543861d1b8e0b145708a17088d183e05a871d102e20cc3928b1f06b2168c18688230ae6183c4bf84a90c3a212445a8447134616a45638ac30a5a209c59b44ef888602d474d882d0c7609dc31f8b011a86352c4da8aff1b16190c6de82731b0a2adc6e582df05d22ca45938b591f1e16147588edd1e7e11142208a8b163a34bc1d787a90c36) (q (ReplayFast.packedGroup 6 0x28e40c826080e301a4038409b897a08c44bd83e5029227a2048c043022206c4029807a80732c9c04d8a8b02060ff406d8b29102e0e044d18541107e1e7c45988b90af6397c01c8d3104f209dc31f8b0116460b744d78aff1b16190c65f8b1d19522c6458d882d05e2361c55b864913963cb405280a717d23b7479f85851b7a2f7c2cc8dcb10ce271416f8e4b1f1e0ba43de8b1f1af6194473581bf0c423a046d88afd1b8e19541628091044606a42c74091916622e405280a717be20fc4e58599163e06fc4e28f8f10b2217c52c88b70af616146a18be71b2602446aa8d570f3a1c5438c84f90b52244a04dcb1f1a6209e413b863f1602040c59183fd05ba26bc57f8d8b0c8632fc58e8ca916322c6c41682f11b0e2adc3248a8b164e2ca45f4812f155a392c32580bd00720e2c48a883f139608e405480a5014e3b7479f858516b23e3c04d8b1b07162a2c4e580bd013e141c5c88bdf0b32297c1df8257057e0b24167823b06c204141b5811301922d9a04dc72d1d363ac41618dbd1b960b7c3de8d871e5a2c6c7b185991af618845c68dc7058a194c7a9855113e202540878b9f16f500e60818b2307fa2a2c593809b163e2c645458b2716522c8c0818be9017a04bc2c283fd00722c7441f89cb043234c413c827716020b744d78aff1b1632fc6548b1b105a0bc46c38ab70e7e373416f8aad1c961ef431f86430c920ba479680a9014e3cfc7b18b590fda3e3c6de8dc7058a028a04dcb1f01b62ca441f879f16422bac29d854a812318947968f631b7a2f7c31488670ac2392c72a855d0c562dfc6bd862f16063a9c7558ec10abe196476a8ed1174500e658e8b1b07162a2c41f89cb047202a405280a7017a027c2838b9117be166452f83bf138a1fb42388b51057e0b2411d836106d60884267809b0a3205140488429045e13145b180390211122646e856087fb2c7c2448e5f0af634c413c82770c7e2c04591810315162c9c5948a0d05ba26bc57f8d8b0c8632fc58e8b19163620b465482f11b0e2adc3248d7b0c422e346e682df05d2194408d8be91e7e36f46e382c511ca39ac7408afd0caa14b440b88330e0a16645ac8f8f1e5a3b742c28f631d62195c4aa89ef0cca19b41dc8bc507fa18dc3198f5b1e92249c4c18ed51d7e3aa474d49ef9ea6113c4f7894909a112265938b2916b23e3c69882dd135e2bfc65f8b1d16322c6c4168ca905e2361c6bd8621171a34c413c82770c7e2c04591810305ba26bc57f8d8b0c8632fc58e8b19163620b465482f11b0e2adc3248a8b164e2ca45f4812f155a392c325857b1b9a0b7c3de864f0a5a02f424482cd122a0b3c082810f0aa23cb476e8f3f0b0a3d8c6de8dc7058a3a6c72984390a8a2bf4754865912aa199433683b9178a0ff431b86331eb63d2449389831daa3ac475f475796360e2c5458837057a1eac5218105028a297c08981150ead283625e859889132ca45938b2115d62a2c40b847d141a2c9c59483b11645028e76e82bf059a0b3c244847107060d7474d8eb10442028c5ad4bb1897a2ec25f4c83d126617ec2fc88eb1761040e0818b1e97cf15bc3a4c7c90e9104be59589c50b31040e5458b2716462ca40818b19163602d4097491392260e722c7cb1b016a3b747b18105008e044475885510cae2554332866d07722f141fe86370c663d6c7a4892713063b5475f8ea91d3504be41988eb148604bc0528239151e15bc2c7412f949e2964419847d04621684097841d01320a1c3e287d117aa100c1ce885f10b2244e56189128207040c16782cd05920afc5938b2316522d647c78b2b0a5a3cb44198b191e7e1614698827904ee2c0431f8b1d1ec62f8476e8be910662f842ce83bf16b23e3c595852d0af6161458e8b9104762fac3578525045e1b1c0e3836116362f9c0824beb9b7a3b747968d3104f209dc580863f1ec62ef46c98b1b197e20b405a8aad04da24540828e4b135e35ec0878e9b05322bfc6c48551150e23343218dcd1b8e192416f82c50c961ef4729864f0a8a10e457e8ea90cb22554332866d07722f141fe86370c663d6c7a4892713063b547588ebe97d315dc75882f71d360b0c6bd8d890c862c6c65f882d016a2ab41368915020a392c4d7810f15fe154414c8d850c422adc5c686491b9a192c16f87bd0ca60b146de8dc697cf03240414be192ee2232081cb2115162c8c5938b29102e20cc5218a4f14b22bac16782cd1632107414387cd0f862c6c081840301321342110cb1b0fd6088459a4bdf94fe290a5eecb1b0fd6231a1d8cb210b7e1f241d849159636044448a4a398f8a28e25b3c75701062d9a163c097045d095e58d838b016a071c0e287ab045e08ec163825716c60412512ca250bcd1cb658d838b016a0bdc0e380830e5a15dc06482bd02090b0e5a88b850a4a1eac3578bbf045e0b0c2bb4bd195aa2f42510ca211ea52f6676a8eb11d7d2f5e12b823a97ab1e7c3a085730a820402020c28500812f4e0e281c7114d2f4659b89950bb105ae0b58169045d23ce4798560955b09ec1ba8aad179f2e4454b404182d601022a8c5511ea12f2e4228a3e978f36f43684bc59f720aea0c1cb2115d61f240c14bbf85ee2efa5e0cae714252efe18683b30a492b5e56b8b288fdb2c8457587c90d461fb42bc4bbd8f9210725ddcdb10c4d046608c8b1a971b2e345434bb99d62) (ReplayFast.packedGroup 6 0x190c1dc865108722e442838b270b0a3d8c04f83f5011e10441fc82d10b1e3b741a48353067e02144ab823b12a61bdc01d8031035a08bc0b483c880cb0f940a4809b08de1fac58c8b5f10662c7438281a9034e01d413a800506661ccc032409b87ca05140a48b5f10662e4428383a50b0a2a2c38287c9177a16ac10d809b1636027c1a48353067e25dc22387cb0ef2149c2fe857306ce05f4082882301062d8c4e7822e81373b742c78f4108fa2f9c04d810d11921b4c2fe42b18f3e037438b41cb92362f820e4c5330ef61de40e6407390321392032ca070ded00de01c82d3074a2e4458e851907e60dbc4ba8f8f16462c7c03888331e5a0aa47258b270b0a2a2c4d381451632104c2088507013e2c6c16880751b7a34c413c827715162c746bd8d89195229bc30f8b1915260ff42098411025632fc1788d871b4210b45a587bd0b0e18846d886d11ca6151404f850716360b445af83f907ea2e441d28f631a86122c3e4848f091a16ac03281cb04361cf476e873f0dee1ebc07380370a0a00f40e4809500c201ca0d2c53b073a2b0c56c85e680eb2c645af81a90f9206940d38275089616ac199821b10ca1f82039c1e3089501c658f850700720b4c1d28b27163a2c6403a8b2109d60e842508b590976146440983f70822103c58d81ff06020e2c05a81050db2245415a807300e20ac42c543a180ea00e458e82d316422c642368507013e2c6c1c580b50742133c3f582cf02090e8658d80b5071613ac5c18b910a0e0e9404f851906de104c16881c5038e04143ab805b131d0ac61b583a080eb2c74593803916460b4c58f8ca916322a2c2cc846d1b7a2e4428383d5074a3cb41548e4b0b0a3d8c04f858716be1f2416485ab043635ec4198a4314be01d42508b5913a2274c28c89e11e82246c58d8411081e051476e838b0c960ac4698827904ee12146a18d4b14de186c1fe8d8b1b0a36842168b4b0f7a002c32183b9163a2c6c4168cbf151218846d886d11ca639b4326854509260e2c1b58e9b0b1611ac32c89550cca1e847528503154e188c2c18d9102320702158ca9501d20af41e787aa80eb0b4c5918039090a2a2c4198a4314be35ec58f87c90b56086c58e8b2716322d7c2c38ca90b3211b45c18dbd1722141c1d282a91c9616147b1809f16360e2c32587fb092e02141588edd1b7a34c413c8277090a350c6a58a6f0c360ff46c58d851b4210b45a587bd0016190c1dc8b1d163620b465f8a890c4236c43688e531cda19342a28493071616ac10d846d1722141c04f83f90b1e01d41b582bf15290ac615883e510de1a9c0a286fb152a03a43d58573079d1fee698827904ee12146a18d4b195229bc30d83fd1b1636146d0842d16961ef458e8b19163620b465f8a890c4236c43688e530a8a3e3c5c18f2d0a3227841f983f9028a0dbc39e8edd04f209dc6a58a6f0c360ff46c58d851b4210b45a587bd0016190c1dc8e6d0c9a124c1ea8e9b08d619644aa86650cda0b8c15d88750c663d6c7a4892713063b547588ebe8f433b0476a8983124e3d247ad863308a20b8c15d887b0c623d5c7a28f33127a3b447588eba8e7f34c413c82771a9629bc30d83fd1b1636146d0842d16961ef40058643077239b4326849307aa2c741b58e9b0e7211ac32c89550cca19b417182bb10ea18cc7ad8f49124e260c76a8ec11d4a140c5538583037b35540de8d568a0715742bd8afa879f00c40844075879e34c413c8d431a9629bc30d83fd1b0a2c7458d882d197e2a243108db10da2394c39c80751aaa06342c18043154e14142ae824502322bec3e58502810b1f242d5821b05922c645af8b910a0e0e941a9833f12ee08ec48480e701d20ac4282803d06ce0214231822f0ff2090448d473d96320d4c19f823b01ce03a401e87a085632c6c28c86cf092e133c43787eb0df61c042b980e1020a0ac2329c5f917c10b4e5458833161d0aa65918b2700722c741548a8b14aa20cc52142a9951620cc5218a59149e219c154879f0ae60b4c58d8b19163e2d7c1ba8049074a119439e87c90ca616ac088821b06ae1b3c5c442d3964221ac4388b1906ea012458f84650a0e027c58d80b50e7e118c0988bb3043616ac169473f96322c6c05a83a512ea1464325840f01ce041410b873e8fdb2c84020822f0f7f071c31b473f870a2cd2169c7c50fa21ec2154cb1906ea01241d2809f05a61cf459082a88e7b2c645af87c900a2086c2d5472d8d9e0d5a154cb1b071609ec236846500920dd432580b515ca0aa2347c1190e71195657486bc8ca71f245ce464b821e044c0888b8e8c9325dc531863f9766177231bcb2104460c1a314cd9316421cf454d8a1a8c4b2c346aa458f87aa3cb4238858f0cb22c5a2ffcd550e2a355a2c7c3d51f1e19b417182bb10ea18cc7ad8f49124e260c76a8eb11d7d158617a87fa8a9708dc18485da818720e405680c287f727241fd42e98c920ba2139c27305d11496324864a877309cc32542e387720b8a16dc3b905b5124e57e865488e32bf4755446b95fa3aa2155c2ab160109de13b8b0085bf373416f43fd9ac22bfa1dac3d708d50b764bb854113160d7c58c80b516350b265de8b22858b235434740a5814a2a3a161c5ff163102be00e80ae84c30e8c0b6845b1035095e1df89d684430ed429242198a0e0862097c8e30f7d040e4dc86a10925))) (q (q (ReplayFast.packedGroup 6 0x12342cc847500e23b745938eb10886164c58e8a531d362c8c2c28d3104f2350c6a58b1f1af616846548a6f0c360ff46c28b1b197e20b405a82991b7a18845c686d1086e15cc2b78823061a090439a8230886f35ec58f8437084a3e3a21bce5f08f21b7c2bd8d3104f209dc6c48d431a9629bc30d83fd1b0a36842168b4b11ca39ac740846b1d7e3b54005864305d2194421c86571306152423c8b1d117222cc45d831f113a06fc2ff8583154e39547338afb1d4a3aec768893d0856199c21b85270f92364c316862f0cde19cc79a8f4b1eb618e416d82eb10ea158c7ab86d30ab11b7e419879e8db30d9c07646d39c9618de0248b8a8b27208459388030b2613fc4648947163a294c5918b1b016a0d742a08b27130e18dc2b98823061a07140aa46379066127c3cf85270bef1f443e2839c80e304ac246859908e6119c0188443163e17dc1b384250aee13ac58e84cb16360d8c1c28379100629544198ab90f2e085c03845f78d960d8c58d45998256028458c848d025600c458f8ac908ea2c8423c8b270b320bdc2478b230f920ccc18f85f7106e1a9424f879f048226544d1856f0ad2111c0e68309046e261c5168a2f11921db459b85a10f4a08c426489dd058917de5648b27091e2c843e48333063e17dc41986368b3311d423c8599164519f638d86fc8c6f127c3cf85410ad2168c2234599964e2b242478b210f922c9c1998ac9063e166441b82dc8b332c843e48b27066617dc2bb835b0a821b2c24f85a10b31123e2d48b4c85bb127c3cf82dd091d18a63db81d30959166e4a4859b119117de05a8b1a8b332c843e48b27106a1a7437d87cb1121163e76882f28b1702d44af455f91ca39aa2a2c1c7010514ce2b488aa891b04ac591847909190cce59086970ef20cca25dc9490de5127e18f87550ad21e7a210cbb70841123e2b48446891b20c452a8a4b137a26fc0e58b2689171a8c3c38701056a08da23ec733099111a63108b8c81c72024359821b06ce038a1fbc3f7046111063598308881f071418c43f9838e0c621fbc56f0f9209fa1fac7330e990fce0bc8308879f0b6c17543a18d3217aa047ced51da2260c047433f8c522c42038cb190fd602d403886f70d4e2b4219dc98506190cce2108bb70dbd0b4e47386d0856b1c443898b36855316a42dc85da84131abc18741ff937a0b120e4c26d197d06a608b851a834f15a437d41a584da186a0bece6b02d33a04235412f9d6219ba095ca8b10662c3a092c0b508d20d6a072c04906ea0392086c9bf0cfa1a4c2e3409f95f62e94460862b037e2a9a04dc2f30a91023e49e86188063110401840859c96140a038c0ed01ce0d9c36540398132060a01bcb2915d6205c50a4031813e2c7401c8a8b16460b4c1d28b1f106600c401b84a1157a12ec28c83f507ee0e9428c84131636141c58c82d1016a2c8427581ff081e25d45c88a43134e297c0a4814500e20cec199836b0476041459a821f04120c1c5d5835680e31bdc1b3806700e2169a03ac811025d01c63d7835680cb3b0476a403780622c841698b1d0552392c58f8071007200dc24f8075044211bc0da8b6f0af6397c6de8d3104f209dc0058d7b1b12190c1dc86511d3610e4267883315163e3c6c98b910a0e0e947968b270b0a3d8c04f8b1b197e088c31b826d1d62187c32b8b45119a36145a58d9b0f7a39ac740846b1d7e3b541738b19195202d43f581250da2394c7338afb1d4a3aec76882f3124e2224799893d1dba0d241a9899904ea254c0328573139a08ba03ac57b1cbe36f4698827904ee002c6bd8d890c860ee43288e9b08721b3c4198a8b14863e3c6c980391e5a2c9c2c28f63163a350c3828d4b163632fc136861b07fa23345a587bd1cd63a042358659163232a44168a89150e1b447298e6715f63a947608ed505ce02143ce87890abe15fc03a4085888e0c244bb885f11923b7405285a10b1e28347a040759da20bbc1798ba0806f00e41698071055200c458f8b23164e2a2c41989a702922c841d28b9109d60dbc58e851907f210441fa8a4314be13dc698827904ee35ec6c48d931b7a392c2c28cbf04da187c58c8ca902562a4c17883fd150e233416f86d10f7a394c2a2857b1cbe36f4698827904ee002c6bd8d890c860ee432884931cce2bec238865916362c642088b1d074a20cc5218a5f09ee0c0452c8f8f07aa3cb47b1807516362c6405a81c517220d2419f873d020a1bdc10d857306ce16ac01b85f680eb3b744aa86650cda0b8c15d88750c663d6c7a4892713063b547588ebe80cb254c4c740378fa20c8c3cf403180e22c7c01c82d3074a2c8c5458b27163a00c42508519082a12844198a43134e2964527814910661c143e48bbd0b5600243d28403034a02944b2810d039100c601c8b1d05a60e9403888331516290c52f84f716462c6458f80371d3615ec72f82a91c9636f4698827904ee002c6bd8d890c860ee43288439099e127c3678ca914de187c2c38507164e3d8c04f8b1b197e2a4c41682f107fa361c6d0842d0c422d2c6d887bd0da239ac7298e811cce2bec03280710af6397c1548e4b1b7a2c7c2c382d3006e35ec58e8b19163620b46988ca9197e0bc4537861f15260ff46c386211b621b447298e6715f609e413b8d891b4210b45a587bd1cd63a0401c83a510662a2c5218a5f09ee2c8c5af8e9b0016) (ReplayFast.packedGroup 6 0xcce288826285470bf45d8403380662c620a8c42308521faa037c06f07cd00ce58d805f00660eac23f8511071602d41568b1f0f52224c08b83331636144405a838b163e1ea4449811707560ab402f80330b56298428982a3050e25b44b78967168e297404c86e30fc20544593433388a6297c22c8977107a1b8c3f08757013209f419982f9164e111c31f8bb30ff21ffc330854b061a1cdc1208b4e86670eac28882ad08fe114c22c8a5f12ee1ea441e86e31636045c593897711a60546223863f02562ecc3ff8333164100ce58c847f0756144443c845314be0ab458d805f04c62a5c1c580b505ee0bd458f87a911260334019822f0b5624d45908151038a1b9459885cc91272c6c02f8b9b04e92246799874290f3144443c8b1a86270c4c593487994c2098c58c4033816600ca432c4390cad0a8e1ba8a610b1508a611482a290a305b40d681aa8f67270c11745bb8f6616ea41fc6c706b515362d0854c907316a41fa48218f86100a1c9c4e907260a8a2e2c70b0b89202647d88ff0f051fee55e844689bb251c26e44ef89de2c7a3f3cb2715d6228a3f0cb1f0d0a17040bc84c88fb31a1423e47cb848a14123d0c81908111e265958abd0d711e1e4c88b2a8ec32ca40ab891e860b088c18245bb930e16ea26ec9430612155426e45b7932e2caa12ac4030b6d094e12a82528b772ad42dd475797360402291c5f90a451d1e43487430ac50fce26485c101e60fca3a1cb291e820f543f3463f888e0c2431f473f879a10220b9c17502e51cf63d485aa8e471c8c20141fb9642088c0fd472d910e2d1238dc7c30b551c460a6891e89bb137428e4263851e1d0a12ac25504c507ee59084eb02ae07ea379c7a90bbd1b7e6c287610da11b6e30f83af16891b6658d810f13f91b4e594814d08261c820b9c173045d11a646b8b26839729544d98a4a818735ec6c28469163d02a641988d7039602a440889d101851ae62ca8be50ab519f658d810f133918be6d882de82cf059c11a417d8f7a05f2316ca55106629122fbc04906ea039a2f0cb1919522a4a2ccce810925023e75d808e8ac32a9c2c38b1e832f065c48189fe8a87200c43c453392da1072298c8450a861d1a0d1cb2116521a8c3c3857903461822297ce5f0af62d520d1c123034511e610b80e6888b1f2410d85aa885b0dd41b1435f8d3a0bf21aac36b070a0d7a1a8c36b0e710cf66c288e686672c2c2a5433186121c6c20143258ad219f420142eb93362ba43ec85ac85170a2c2b041a38bc2068c36d823685c71eb42d542bb85c60aea16ec83d148502862db8bcd09a101b60368477014101b60368b2283bf2c7c3bc867b0bf901b60368b1d00e22c9c16e81df05d60eac22d8b1f08f20d2c529833906a2028441e8b1908ea119c2398233061a2c6c01e88230c9603ac2b980e706ce1e7c293821b064a1f4419180f083bf0b7458e807100da2c9c17583ab08b62c7c23c883113320d2c529835101422c6423a846708e608cc58d864b093e0c340ef8245006a1cb216ecb1d006201c40368b2701422c641d5845b163e0bac09582dd08f220c458d899908e6119c3258219016a0cc4222835904660ccc143879502ca0d9c37b836b066a2da408288c7042e15cc04b86d904be2d5a199c5270ae6041419a86f706ce14c4380816302f217f2198c3ab163e04ac063883112ee0cf41a386f7020a0d9c2b98be115de14c43ca835485bb11d441883ab163e04ac23c82dc85d72c7c23c82eb08ea0282175c21f164220c44cc849f0b5225243bd85b906b212d413e85fb14650b6e18f8532846707140aa406d80da0282095c6cf157a2bca036cb1916462c6c05a8b2708ea2c7403883ab08b62c7c23c80310256294c17b883304661b3c5638ac316121e4428c806d0d4a0c3441180350ae614143cf8245116617dc297423382563a6c0188071163a116c23a8a53106611cc2338b1b0c9602d44168b270b0a3ac42bd8e5f07aa3b7469882791a86352c13b800b1af636243218b1f08f23cb465f826d0c360ff46c28da1085a077c3ce8789096e18845c682df05d2194421c865712aa087c6de86d111ca39ac740846b1d7e3b544c189270cce32a42c182db163e1f243bc88510a4e0ed42b9836704650b6e5538d931caa18b4733862f15f619bc75386731d763b4449e8f331e9619dc7ad8f570ac6114416d82eb10ea21ec7c786d30aa508ce08283310ded087e59087c90665077e247831f0f3e15a4184844711921a9c5ca412b906601c47968edd164e16147588031163602d423c8b1d0756116c58f8d7b08ea04ac65f85991d3615ec72f8d3104f209dc6c48d431a9609b430d83fd1b0a3684216800b0c8636f45a582e90ca210e432b8955091e11cc233864b04320f5416e879d143e12dc3108b8d0da223947358e8108d63afc76a8983124e199c221857706c615041c2837516d2392c10b821f1ca6399c57d8ea51d763b4449e8f331e963d6c36f87c910a21ae4119857303be112a36fcd930c462a9c315862f0cde19cc33b8f570ac6114416d82eb10ea21ec7c785530da719d45ac8f408b332c9c59087c910660ccc16ec48f063e0b72095c6cf157a224a038c12b00e211dc050443f807e0c3a038c12b087e2c6409580710141164e564848e891b117c31b44378c4e2dcc30a4071964e2084038848f163d01c6018812b08f2)) (q (ReplayFast.packedGroup 6 0x6d425b8d31163232a45494a1f9b2635ec6de86de867f0cfc368433d8d4a15da108c33d178d06660cc8210867b1aac19e49c79a962d12473cdbd1695126e4738bc68187030c6de86d082f72c6c168895682bb05740bd849a935b27142ce435186f20d420e1c1c30e1e2c724c6cb2511a612b204fc55d013d23466cf8db4915b397c2bd8b60813f271c04f471f9aaa355c38c871f166d1e8e3e187a2839729dc4d641b1907a072a0d5ca551681015e02b81b10355217e07788ae900308dc39985b90ee91c8e42286b68db735ec21b4627943e2caa2c0ca9f0b0206fa30acab315a61652305c86110be16f22a6c4f311a2182a11fc23f17ad0ca64e4832883830bc46bd862314de1b6c0618b1f0c4e185459d81bf000a0702196c98d163d052e19687228287050c0a5441f963a1ea44004419963e1ea42a642d185a2106420f87ea8d5b13cc56f86ad165513d66ab8d551b4e36a459d879309e901ce456832100e5291634485bc9457053c20349c7926e2bea421ce6715f6210c73a48c79676271a448c2ef112121067a48667118d1fde420838c851305c414487f6938f161c0df8b2100062a7c11a47d7963a2b2c3eb43a194560e82154c73306120aa411b4609938e18224a0c5b91292250219ecb1f1af60cf2517c23110222a42516cb210d3a1f243998420875305141d483ea943f26ec50f40a181422c9a3ebcb1d0eb21f5a49acb270612202c469893494431bb418f4a1b94fa286a50fcabb0ab5286e28f8b12932f0a5c14a89970d4928565358a790ed9265e0a9838688d30a0c2344953852e254a017c1b100a60444021802f00f50f0e1e1830c870f08bc1c38ada917b2ca427583a51025210e57d809f117a39ca166c2cf059a0402097c12f1da5094e2b784a881470a1c20e407d80fa094c05141ff908607fa05fc011001e15cc05f87f6903705b440d489794de265a178c89705e22c72279c4f316522bb459349c3905a2c6a4d2c31f06410aae1558d5504ee09e46988d2f16ea355a300c0bd0c010c461888b2489bb137458e4137826e2c92483c907164d257e419895e886f10dc58f48e3814e238a277c4ef163918fe31f8b24888b1114591465391b2194a30ac5710c2923be1c58541134a0e022b8c8ef0ae11f863f08b1c8dc71b8c58e42db818e0b6a23ec47d163d09c656482708923266424848bf87560efc1d288bf1551240e4818b1a8853234c21445f78bee2c62072c0e516310fe61fc8b2a891b0a0c246440f881e2caa2cdc59b1649123e2478b2485c70b8c59145938b262c923e0ca8117811d5e5de8b228c1323543e045af91ae2d622adcb2b0b5e2f6c2ad45f58bea2c82210cb21084218222ddc2870ead0a4653385ba80bb0a4402e42938526270a145c3bb05150e460ed83908db71b6c5d340178036005c0e0401d804200740e04a0d96520e942b647f586ce2af43fa4a0790ce392a4ffcf2d160927f653a8b128c93192459249f993f22c8a4f7c59d165114f64dd8acc86270c4c29e46f38de62c8a4f0c6f31645265e544899693bb1d6414f46b98d722caa1e2c50f0789275e53e890a8dd32ca42048b71080900263e88008855b0eac156406980ce00ec0fe404f80d2013c0fe44918a82142454c412d89222ca2094c6e90f01049e094812d024e1412023cb1b0716017c02348df94fa237a4eac56f14fa0e024d4c9a91651273653a89331795230e4618a4293970efc1d583a513aa18f24dccb2715d616e42eb49af8f3e035c38b43c1878208ba20bca75082d26a612d89e4934f2ee476b454d8a9a2c7a4cecb45075e2e9a4cbcd43163a34bc1d78ae09323119c23987ea931f112c13a8b270132150457188e90b6912464e48a770921248e59484eb12451b967a0842b1e921b9223fc30105a211fa289cb290a2608d24c2c23504960d5a4bac6750aa525b658c80450222039a4afc26914ba26a249acb271332129a388cb29046a141438849199232112a1c6c9990719244e08981289207088c36c420782ae088c10347b38ae62292146c28d0f6523fe22d8a4c91f71f143e884028623100c18848f384ce05643c048e38d3e1e021b7c36f1655238655780ae91872f8c520442390622922135c423118609aa3e7cd85119a36843e748dd9332211440b88a48d8b3aec4c18ed1124e24f47a48f331eb61d0c2b18868831f052410d804b0d8a063a2b8ca6f0c76352c5a28d870ae22e3458f419183222c72463cf5b0c6621a2462c835058910de2c184369183364c47948a394423d42449cb1b012e2d9243ccb4916391e661c7838503651e1e58d8cbf105a23d2346ce4b0a5d0dee59288e10d19076e1bd8b18838307041d78b1c83af076c0eb81008eaf02640804521965623a42904747964e205c578473791ae2c9a372cf411e6a3d147ae87468b9b3d0479a8f451eba18e41e788750e86158a234c6bb08be114a019c28f0065108e3b688c504d50dbe275836e806700cc5958b1f08460efc5a188d7164d108e0198b2b163e108c234878888472c7c3d484230bbd144e282847f84b61022211cb19017a2ca458f87a900662cac23f84231642055c59388d70b6e1e6424a86d30102247c40c8b1b00be088c18086d9020a113428288510a82026400183890612297414d442380662cac58f8abd08461e1c593442990622f82211c03308d22caa1f3c79707d1) (ReplayFast.packedGroup 6 0x1b1c5898b29164604e41a28b1f0d6e29f45218b0f1636020c1b3809714be0efc275809300c20efc4e8818b030e1314438846280c3022c250813a8053229c41b8bd304f60a0c142830d05021b1c5898b2902720d1435b8a7d14862c3c58d809714be0efc27580930592107414382010052041c5a3830700f215cc0308159029e018c37f8301164e261410a80050f3e133c10980fd0f1d04ee54e813b050e1f243ca820100521814106898482771a042d58b1d1566029e276898481172f4c14188a705021b1c5898b2909d62c8c09c850d0a0e0d4c41b86b714fa2c3c142830d068a2c7c5218b1b010604f42b780a706ce025c52f83bf098a095c36789db13b20e54153813b050e1f243ca8201020e1814045820d02920adc180413b963e1bec152873d0eb604ec2fe413d86ce2c6c1df8a7d163e08f41ba82690462131409f813d13f21b3c267808b0bfa1ea428d87950c021fac37d829f0c0609340e1856902f2135c39546d19af61b4458f41a9963e16440d485da8da3284436885871b26232a0cbcb1d08ca065a09ccb13165213ac5e98285061a131c58f88a717a60a14186823d050609ec41b8b1b01062c941b38b2715962af453e86b7148609a409c80a4962f19fc2644b13914e0a0c53a823d16fa0a0c13d8a75106e230c4338b13102e2c9a589c56f1155174e50c83ad061216a42e94b118472162a586cb45110e09b2585c8cb110e188a584cb2908ea1ba23c5ca650f15174e5928ac90ba52c1659086ab03f50cc602f86fa856b251c15a8330948b2c745328a4495fb265c4664a458a9e2912578c80312ee220239fc9990e7d214623b885095cb366c31748c5918a08c2412c845104909b61368b4507fa278c0d24ac791a2352c1fe8a9b1a620692548c94f136a0ebc69846418c822a42562c621132e190c2c08afc955f18844cb8643119a2bf223fc47f16510b0646882c088d73a0c23544719d0611c2249ce830925239674084708c9b23943264a6f91ca39b23dec7bd0c9928be3de8e6c85bf36cc16f46d19b661b42155c2ab1b1127b61558d8a80170aac005427784ee36224cbc2771b15188613b800a85e30bc4310462385e2188a4a7c2f11b0d187e537861e8c7729bc31d426d84da187a36dca6513d915c62b886da920f05b44cb48e38ef2241a0cec94f165506660ce8198817f0a1405f473d8e7a2c8a423c847145d10de2b88436815b02b447146539062194a090c121164d1ed63da8b24845709ec1154a4d949a2c6a492cac5124924d606a893487430e8459449fd936627f216dc0b705b514f629e8b2a95132b1c59145db8b72176a41dca8b151101f603f807c8c1320ec304499d818e2aba439cb2b177e253a40dcca904e736f4537863b04ee2c6c65f8ae1105a26745728af104e62d2c40d82f1120a34c2436c55510e621b431f49ed8d120eb44018ac913d92236418888c960729744614b0185fe111a21fc2830a2210fa578cae515e1291658e87a9148902be02780ae839335ec0e4863b04ee002c6de8d890c8609cc5a587cf133a32a45704a918c862a42578c27315e22d2a57fc8330d6d2bf65a5827295232a441394a41907a290229bca7d0a6d2bc66c588cc95db0cdc4e8891a91a309b431d481b9b16361c55b4729876e206a2c0cb211b22161c46840179676005c394858095cb002c6c5864295c32c6c65f882d05812b4600f8021003613cc5758512959b2ca41d18a809597235c59344b98b0612e24ffce5f1cce23e23afcf2d0cb225543af89fe958f1ea42ef4a0f941e2c72074c6a701d126ae58d838b135504864a48121014128f633386779e9619da3d5c2210f55282622d86bb08a5022604483ec9233046c26842058f8a0812460c37505060d72099c7a702650a765418a09053a08da2b0c2750a82246225cc56111810d861b084b906b927965928b270b5e2c7a2f8cb1f163a1ea434284c902f217c24dbc283061d26ae58d805f112525d633889aa87ef2a0c1fb43878d760e1a478c053089922e64ba887a809b2c6c11a8301009a041242fca3d065d1ed65648b2e8f47172431f412f9d3a19c409742c58f4a1e8a0c4c9b7058a06243da47a790be229239fc831093d176e2d4877b1292176a11dc73f04750ac645c82b0805b13cc050402b805600b408245a7963e17f42d387ad064518ae4788b2a8b17106428f422d95f62e9449b862a84570dd42c54225965209744f24205845a08ac11282050e121e9c2f946b5906e0a3c18f8741164d0c8618f8321150615a435a48a985061444229485790ae218c4544abb9652053c20982668e0728245e18702956b2c74532854f0b792ace00c801b06022c7c1ba87ae955f03543c74aa99656235c2db4841924e210254fc37504f62a5a54dcd43075e271a548c7cf16952a3e58f8ac90da9126e111849a951315cc1678380929f1aac18b4821964210843e688208cef3cb41ea87e90cee253a239c46708e62cd2543c3a309ed225e44b86228dab1b5458f4a819652096c20886e88c9f364c6cd464d8c9a193c49b8e6a8187030c58d4791917601ea30dcd7b0f9d159e1c580b50acd078e0f181e9020112de537861a85331e442ee40c394de2e9c06184b7197e2c6441682988f23143c3c84a79801e005410845678f5601742b34a679066127a531c8330ea9293602f838b168d12de5d380c3163a))))) (q (q (q (ReplayFast.packedGroup 6 0x1be452589bf137a1bd448d841c824b0dd45898124877b024c0d6413987760ef409c45b188ee0edc0c544938926366a2c5c6b10db5151e4bb898c888336445908623120a34c2038c07113fa2ca21efc7a50f861ddc2f943058cca1b920fdc31f0bc9036e07781fa80e3295459380db164213ac5928ac9100601c41d2832b07be2c842758b1b1642055c18286f90c5a241c13043df963a1ea4344878b01c210542e987610ada2a2c3164071964a036c59084eb164e0efc4dd89b30656130426289e707a20f7c220856d00e22c445df43f58b4216b44a283f481b725ac5938b25159216c42c588c501ae036c2a345b18b622c94564858a8b63147c06b80db0a8d162e2d086b30b61110658e87a9156a162a07dc9bb122d0376450888f11362ab407d84a70e2e23f406e84408b632b2459385ad0ad20c222d6c5a111b223222bfc91b0851062e0b6818a8afb0a5c357452f874a298427e450785fe16e418144fd88ee11644544139827220fa04fcaa7013d135e5958adf0b6112d65d786d0845b08b475244af9a962c32252cb2115d61afa250c76d084104a66c9812885432ca440b8a750bd205841504493929e221c4da4141828a0502237c05d177d11ae1108893045d119e37385c0855b0a3c28882ac88ab2c6c05a8290811b20cc046443595f611c2216ca75097a292a059cb2511ae02ca211c9ab0f5510363698512880b35ec3e7422989ce0e3c114414f8abe053a00bca11002e1b42200c1691d350fae729810a82eb3cfc74d8f2d1d622c9c54281691d7e3b540ba898315f6249c733860f1ca63d447a98a11085e28a446343e782720c3a070c0e101ba1472094c9b502510ece4da8bae87431abc117410b94de042a16fcd931b362c8431782df002e35ec46543958da2005c508437394d62944521413b9ca6260c537813a869b29d44754345876604aa148cb1b012a043c22540198036006458d8301016a23c2142ca5f06e509f65458475147d022e6a1813d11ea022a04dcb271d62161475d8ed51da2026a0bacb251d36161475284fc801f05c458e800f163e2c8c3d488071266177a0a7c169111611aa007c00f164904a66cd86d0801f05c458e800f1642241458f404d9d7e196476a895513062102013ca7d0e7d003e0b88345004e00940078b1f16462c640268b1b117a0d4c180838b0209013653e8b27042a2c743d4897711a621b4214873f016e16a44a487a3096a21ac48d84af0b79003e01383451632009458d800f117a0d4c180838b0209003e0ba8171163a0ebc0078b291b7a34bc6a18ca9096e09e454d89b51af62ebc3688997156e2d2c7258e5314de3a6c5918b1f0f52002c32182e90c9a061c142855d08d608b47528ec10cba2c6458d882d197e24146c9821512ee3e3c1ea8f411e5a397c29788310af619c40978ed705e60b9c52e89270cca10043718f4901a613ec7ad81bf165a15fc44840238aaa20aa008c8d3088d003e5938171163a101458c8027004a008c58d800f021e0254082844b066a0a1c4fd8050801f2c8c58d834511d22c640b88b1d049a26640268335070a2c7c4f086810f52246c33f800f163a2c7c33f8005141e1b741a68758801f003c1b3832d153a267c36e8a0e801f0d141d58b19165213ac1ca8b1b004e008c008800f134203ac2828235022604a2026c34507562ca42758b2302ea0e544cc8b1b049a13c44748171163a009c0128239020a044408a81130a0a04a4026800504fa2c8c0ba8b1b022604544cc834516520eac0b88b1d04722a2c21a84670c961e5c287824b00fe0fb4592826702920a444bb883d0ca60564479878307b62a8454e88b71426053a13ec6e9080e206403f815908462a841d085bb164a0f9c0a4878104fa2c7a1f3c3ab07ce115420683ea884716d43c685bb13b910165908905163d100652e842287fb139c2708b34869b0d3454e86cc874316ac2be829f0d86171a0a7c403131904a65918b1b068a093459484f109d60eac0b88b1d0472091c0a78abb080e2064545843508ce1e5c1f68b1f0292278434085f912de04cc4528aa102510e5658d881306a60e2c026434596460d142ef8171163a2cac11c85f912bd0dbe279881286a72ca423a8acc868b2c8c0b88b1d0f522c7a198c5851d663aea182c305164102ce3fd8b24809b2c6c059804c860f29d446e42b78b0235f43e742a79ca628ba152c573066107c60f881f902010a1658c8b1b105a32a465f8dbd163a0ebc6978b1f09120a064828d9284f727a4118425794e62b9c2d6424d849a1fe4592424d905e2c9c40888ed13a217ba10acb1d0f521722109c1db06b9083600786ab0281080672a855c83f7037443e412f92ea04ba0e1cb2908022e6420241a195062a920cdc2830859065e6de8b4a8317117c45441878b320314249417b894212942bb417980c62a6c698413f875e0694465413d9a862b1a09dced51d7e042e0b4846b018b24dc73340b196360e2c48a409d9636025c02f83010162042a045c9b510aa253a041c2690d6d01e659485eb07422c1a031c61f168a0ff44f184b680c315043068b9106b900a65e988a7050a0c3414086c7162604e4014850d0a0e0d1458f8b291636224c0418097164a255c0bd83a5018a0d9c59481fb09d6081c2b6846f0342066c3f5809d06de24bc3fa8196805300a45e98285061a229c41b82830502) (q (ReplayFast.packedGroup 6 0xda047cbbf077901860308627164d01861d58b25011e2c940308036811f2c7434487a9156a29940714061963a29943d4868901e62ca423b834110322b245068803164e1b343f083f300c2212c0fd4073965211dc27581570d820a5c14a8073061a0bec1064073965211dc50684eb07a21332030c0f30d9a1f8411b402f82da088c0174037964e00dc2888626806f2c9401b80330b8e2c7201bcb2716422c940308037163501865958ae3155100de05a8b2516422c9c0308817106600dc4a485a90b261ed446d8391137100de5908b27164a01840388073011e200c07d830f14aa29d401b82b10d3610aa07dcac911a625dc25d8aeb0a4610a42f485fb0b961ac40ae408f902e02d44d985b11066295453a88a5056222ac0478593129216a446d83910f69023e1d68271063d01ce5938061102e2c945648b21163a1ea43448103031229941288ab504620bf42df85a10e9a1df44718a470aaa268c4ca85c280c32c9c5928ac916422ca423b83b700c205b440185b11066295407d808f021a1eb4039853b031e09142c985b9129216a446d87b50d4e21841b1843b0bfa0ed434181ad05fa09943ca8152831f01845938b21164a2b244018a5501f604343d68073043e0c7a0a9c421060605640404073843605b459485b1106602d43cf87171102012c35389810b3e04c4073818f02262ca4419895308ee08a41db80b508ae117416883fd00e6247c1c881530619063e0c78a150bf904365928ac9164216444198b2701f6147a047cac916422c9c46989770a46023c214854715e218a42fd88b70a76208434985d280c320cc5908b2500c22c9c07d8b1d04a2299440186890f522b2418d8603021a29241b6831f061208dc4c08bcd13461e7c2f281e70eda1322086cb2516422c743448b2715921ea41fa8ab503fe04341184061963a299434487a9016a2b245938375050603cc1fa860300c2234c4cc851480c3066c03088db0a29147e10f88de8a2b2ad458e8a651462147c49d878a861f2c9c40b87f300e202d41ba8283007e0c3c0308241148e29d428a88a4894b2c8457584a51441180e069883889431284590438d8dde0e322f9ce530be5180605e86d88be722b475245ef9b7a0b4a2f4c999106226922e9c68b0e6a08c229ccb2102ae1efa027cb2100d2013c29c45b58ea21d4c2da45cd81e6266446984c907e611f43a887530edd119e2338824828307140a045c7964e0ab431345c1964236442c38ae48b7b29f43cf42df8c5e161c16f453991c214e22cac5e109690ef61d18b1d02da055c35587ef070e0ef41e440e381e6038a2c5c00b0c8635ec155417d9c96397c2bd817c878b2d0c5768a8881e3031c3d48a49016e034c2d4877b08fa03c436483c48afb19bc49e86731e6619da2b3c71d111115764c380f888e335ec36f442d94ba10b2172c2e51615031647280c508e10b5616a8090809b193408584390099150e53e8b0e88570c7c4068236818f1ea406380d50fb10f1e326842b0217397c2af810a85f70f1c17d450396520f547968e5f1ec619342af810b08721e6a22ace551cce23e2215c4390ebd10062bd8a26860b1e9438d427784422c4a108cda9133a369a104c0b7018e2afa0e8cb25061216b20e3cb290b2a0e8c2798080821715ec0b440fb80e2189c59340e395921ea434484190d9a162a06ec72d00c5036e4da8dbd05a5036672580850aba11c204dc4a50b760362038c071163a1ea43448a5708cd023e4be892480e327f4038408d932e186c4734071964a32a431d8071013635ec13b8dbd1652055c0e281c716f22c9c2c285bd163215cc58d8cbf15c202d41118567161a3ac422a86f91cbe19043e788e701b6392c52a88330af60e943de8a850562166432b808d106629541588b1b03fe2b242b981e903c611342a081170bb61d54343810d0ef21acc547823101ae26bc2a1888511fa23dc253408d81ba287c7298e6715f6023423b808110a1023676e8f63011a3e3c0478e9a81bb369c39d81d10031036e0e28bd30411026e74d8b190b7a2c9c59080e316363ac42c2857b195218ec3108d910b0e19147258ae1197e2c344cb861b0a4a239c3de810b01360ccc72f8a850b32195c0b48ebf1daa3b744c1854901f63e3c0ff8f411af617046c28d9b1776394c7338afb1d4a3aec768893d08563d2433585cd0ce619bc3468dbd154d026e2b98b190b7a042c2be8071164e2c840718b1b1d6232a431d86211b22161c3228e4b15c232fc58689970c36149447387bd14aa20cc40180db01f63e3c0ff858515923b747a082f505f23a6c06e82110b2610e472f8dbd0b82394c1f5889d0cae2a9c4218ebf0d1a3a9476a866f013604bc4c182ef0ce60c12085ce9b163216f45938b2101c6392c654863b15c232fc5868f6301f63e3c0ff85851d6218ec3108d911642161c32289970c36149447387bd0872195c76e8d7b0b8236146cd8bbb1ca6023c2818dbd154d038e2de8b290b623d8c58c83750092206c5938b2101f63e3c2c381ff0b0a2b2476e8ca90c762c6c65f8ae1016a038c5568b0d1d6235ec0d48e5f1b7a265c30d8d85157e194447382d30abe166432b85c1154e39544ff84011d7e3b544c185490c3224f47688ebb1d4a3a6a047ceb102163a9475f809b011d17066bd8b19163620b465f8d91164232a43118d3108321ff22dec83d14aa) (ReplayFast.packedGroup 6 0x2d452e84870ada0d0411481271032040c4eb418f9cbe15ec6de8cbf11a218845708b0d132e190c58d822101b2392c1dc865116520e9476e8f8f1af63a6c3e78439169605f409c8f631d621d7a09cc95304c20a5443940d9816a01041f3404f963a013c288837c809f2c6c03c8b1d016a34bc5938b250b0a013c58d8b1d14ba2ca4419848700f213ac1d28157010215b42098301068220643d48b25164e054c3dc80d911ae2a841bf8b1b016a088c2b0805300b214141f380950cfa005458285410ec6175a06ccb1d006e206c03c8eb11a5e2c9c59285851b7a04e2027c0d911ae2af42478b29163613ac1d2815714ba20cc24380810ada104c180834110321ea41bf804f1542275a06cce5f0af632fc468862104da265c3218b1b105a32a44a78ab71c96149432885e1006e35ec74d82f105be05f406c8dbd002d040e3d48b1b04462c9c46b837f1542158402780530f95013e55e8b2711ae1ea40ab84eb1636088c2b0857300a6141433e85410bae040c3b18685009d054e297819a827332fc468826d132e2c6c4168ca9129e2adc5a585e1165202d476e8f8f02723a6c6bd852f05e23d8c1ca83c681b32ca41ea8f411e5a3b7474d84390cb225543328f8f1ca622b47528ec11daa3ac43624079806e3cb476e8b1b00f23a6c6c88cbf11a2188459085870c8a064472582251a6209b44cb85810a4a0a0c6de8b4b0f7a10e45938b250b0a20b40a982d307d619644aa8e5301b216bc0c78e9b055a3d8c7c78edd1e5a02147528ec11daa260c49388891e6624f47688eb11d75063e6de8b210b0e36445538d7b04c901e65928b2101b201e428880371e5a3b742bd8d91197e234431085870c8a064472582251a6209b44cb85810a4a397c3288dbd16962a142cc8b270b0a2c6c416815305a6394c45680c50cb225547b185af1f1e065c3468ca9031d065e7538ec1134e260c49388891e6624f47688eb11d7501e66c88cbf11a2188459085870c8a064472582251a6209b44cb85810a4a15ec72f8651164e036440b8a7510660a0c59285af1f1e2bac2c28edd006e3cb475880791d622c6c01b8cbf11a234c413689970b022c9459385af1f1e392c59085871b2220b42c28edd1e5a0f546bd8e9b1b0a099421c8dbd0b8217bc32b8aa70216394c4aa868d010a3afc753812f0cde3b54179893d0ce6249c7998a3c80f33cfc2f0819701e62a147298599115a195c06289551d7e3b544c18e9b1d4a3aec768893d0c8e3d440c186a30e0a16e403c4225964a03640c88225006620cc5814225964a09441128b2685072c9406c8191163a0a0c019883316050a0e58e8b2504a22c9c112ca7510662c844148a5d0f52031c0f382fd135e129445a88b7063e1f0c3e685a91381054e654894e81b306447258d91197e23443108b210b0e19141128b1d1a6209b44cb85810a4a054c1568e5f0af619446de8b4b150a166401b8b27164a161476e8f2d1d62195c4aa8d7b1e8200dc59483d50cca392c58e82ad1cbe32fc4688d3104da265c2c08b1b1b7a2d2c5428b210b0e36444168b27164a161476e8f2d1b0a09942f78aa71ca61a3404280d91d4e3afc75d8ed51da2260c49e89271e663d243a187e90ac6114415d887b0aa619d4339866f1d35054e7b18037044a06445938b250b0a3b747968e9b1af63ac47a08b2907aa364465f88d10c422c842c386451c9634c413689970b0214946de8b4b0f7a10e432b89550cca2c6c4168d8504ca17bc5538e5307d6021475f8ea51daa3aec4c18152844b241459041fb9652121420641919642161c6c88cbf11a22c6c4168b27164a161476e80371e5a206c5568e5f0af619440fd8d3104da35ec6de89970f9e36145a582d30abe16641328aa71caa1154062865912aa08942d78f8f032214447588f63164a2c9c2d78f8f006e161476e8f2d1d7e3b544c1892711123ccc49e8ed11d763a9474d4191963a11940248219155a02d42c28edd1d623afc76a8983124e0b0417b82f51d3605ac75281911d763b4449e8f330aae3d8c14188c10b620da41c78f3f084e191a160c81714ea20cc05a819b0aca0d342a08741148e219c5ef4225963607ec58e8dbd155a2c9476e8b290b623ac474d8f41006e2ca41ea8f2d0af6206c72f8651197e2344698826d132e35ec3e78b4b1b0a0b4c2af8599164e161432b89550cca3d8c59085871b222c6c416810b1d7e0892132c2e51951089676a8983124e3d247ad863308a20aec43d86310e863ccc49e8ed11d763a9422a8aa705ca32a20fdc9051641026e5908aeb0135079e4198a7514ba0ac440b87e70c122bac18f830909a226bc2df896281c30c7c0e680e10f3d06c64368b32831f2c842c38d911b7a2a9c6bd82e483132c6c22689570ae623ba0aeca7d0c21054e7688927127a3d247998f5b0e86165a0a6c2c1168905065e78a9482730dd409c835b17a60c5a086cb2905a2121423f814d0e41041e3b487670141040e419831f0b7903ee21c865881e706d44da8dbd05a5038e2b985bc806f00dc419854280e72ca41dd822480e334c41368cbe80c3069465f4037964e00dc2888626806f2c6c5938627075600dc071806100e201cc4a9814114ea0c3447781b10aed038e039806104c22ca2039c061006e254c11180b5164e0a3c039807102821a9418680970a8a0c74064c54109220324083407380e6))) (q (ReplayFast.packedGroup 6 0x34c41368997163620b44a78ab716962c9c01b8b25172201047258a850b3217847b181b50b5e3e3c2c28edd1e5a12d472988ad018a19644aa8e9b1d4a3b0476a8983124e2224799893d1da23ac475d404190660d341108a7506ea09dc23280410c1a1d0445d88670c6e2f7c121875c809b2c6c01b8079002a088401481251c9636f410c81b50af6397c5928b270b5e3e3c65f88d10c4202d42c28edd1e5a32a45708b0d132e190c1dc8651009a0eac0b6895302723a6c5df8eb11e7e10e45798657099e25546bd87cf1b0a2d2c0be8ebf1daa260c4938f490cd6025c01b8f2d1dba397c2bd8079002a36f458d8221005204947258cbf11a218846548ae1161a265c32183b90ca22c9459385af009a3a6c21c85851d62195c4aa83ab1af61f3c5a5817d1d7e3b544c1892702723cfc7a4866b1b0a29d44198f8f14ba0ac402780cf0422031c2278d931eb6366c4348a110ac6394c7ab88ad0e49013e4198b27163601e400a8221005204945928a7514ba0ac402680b50756254c5df812b04460744216856f04a623bc027833c812f34c42f084b51ca622b47528ebb1da224f479987e91e8a21a42b18f571ea23d4c21783c90f320662027c09701921512026cca9009a34c42f08b1b009a3d8c01b8079002a088401481251b7a06d45928b270b5e3e3c2c28f2d1d3635ec76e857b1cbe392c65f88d10c422b8458689970c860ee43288b1b105a34c44a78ab716962a142cc817d0cb2255425a8e53115a3a947608ed51306249c4448f33127a3b447588eba809b3d8c0148a7514ba18f472f857b00f200546de8b1b006e088401481251c9632fc468862115c22c344cb8643077219445928b270b5e297474d8439106629d41588f8f0b0a3b747968d7b0f9e36145a5817d0cb2255402780371e5a3b7472f857b00f200546de8b1b044200a40928e4b197e23443108ae1161a265c32183b90ca22c9459385af1d3610e42c28d7b0f9e2d2c0be865912aa36144f9804d0422031c6c98d9b1422394c4568ea51e5a3b747608ed51306249c7c788891e6624f45dc8ed0809b20cc5938b25005229d452e82b11c9601e46de85af1f1e161476e80371e5a01340e68eb11b26034c75f8d9b037e3b5450889831ca6249c4568566809f3cfc02780cf0422031c2278d930cf2366c7608a110be5013e03c8b25164e00a42d780371636005411081251c9636f42bd8e5f1f1e161476e804d0c9e05d200ac037163602d403c8b25164e00a42d78b1d14ba20cc20b80b71d62013c79f8cbf11a234bc1368997105a32a44a78ab70bc2188432189cb1d361ea453a857b1cbe3e3c2c28edd1e5a35ec27782f105be0ba432884390cae255400a82b102fa3afc76a8983124e3d243358dbd01b1013652e89cb1066105c53a8b1b044602d4593804d03ce07e446d8bd502561f9418f40d99c963ac479f8b27102e2c6c111882d197e161401b8f2d002e394c4568ea51d763b4449e8f330faa1fa47a2867310d219bc2b1868d1eae3d447a9844f086210bc514811100a6231c13a8aa70a822c2c4dc8d92802b2c7405a843f0336005410688db036102de0148b1d10662c0a027cb1d106600a45818b1b105a34bc65f8ca904da253c5928b27005216bc03c80371af60bc458e8a5d09de13ac41984171d3629d47c780b50b0a3b740a982b1009a364c1728eb11b7a3cb472f857b197e2344697826d132e2c6c4168ca9129e2adc3108643163a178416f82e90ca210e40be865912aa0f5475f8ed51306249c3338e4b002e02dc58d8223154e369c6d4873b0f260444029804f064102de729868d010a3a9c097857c809f150413a404d94ba272c41984170f5229d45938829009a0c7c4d782fd03cd01362d480d3016e2c6c05a8b270b1a0aa417f811703d20622014cb1b00f2088c05a8b29074a13ac01480b10db207ea014c04f1b7a00dc0da857b1cbe2ca41ea8f41197e234458d882d164e2c942c28edd1e5a32a45708b0d132e036428882731ec6194474d84391d62195c4aa8665020634c42f0894f156e2d2c0c78079009e36f465f88d119522b845868997163620b459280d9009a2c9c46b80370a22143455e81031a62253c55b8b4b0bc22ca41ea8f411e5a3b7472f857b04e6194474d84390b0a0e9427581570de20864758865712aa19947b18221036a20cc05a837500520d846bd8385096a082c0858ebf1daa260c4938f491eb618cc22882bb10f618c43a18f33127a3b4475d8ea508aa2a9c4658d9314fa27e400487c905c6290c527886b10e21ec20c7ce4b02fa3afc76a8983124e3d247ad863308a20aec43d86310e863ccc49e8ed11d763a944568e531af612d2081c51102b9013601b8b29009e036475885111d363d8c6548273197e23445708b0d132e36f40da83d51e822c9c59285851dba3cb47c78405009a0364288837c809b35ec5a58d311b0a165402640d99952013c03c8b2902ae13ac01b83a5163602d45938b250b0a063c0818eb103222ca41ea8f411e5a3b742bd8e5f1b7a32fc468862119522b8458689970c862c6c11080d91c960ee4328882d1a62253c55b8b4b150a166432b89550cca17840da8f631d3605f475f8ed51306249c7a48f5b0c66114415d887b0c621d0c799893d1da23aec75288ad1ca635ec25a419192a611dc130876101020a540474103843220cc59483a51636) (q (ReplayFast.packedGroup 6 0x394c291828512ca2cec7b180590b1e3aec7528085154e35ec220405f8f5209ea02bc057163600544228b27164a234c05a8019021e091402f8095044611344ab857306860d2419a83070dee2ca41b380671726055c0958883040e01a440f85bd04520c7c214800103be246a02fcb25002a2c9c5908523085217ec11540599e5a2ca47a083d50415015e00a8b1d00ae27341324057802a2c745928057164e234c1e28b2a80af2c9400a8b2716522c7442283730f522c6c05a8019021e091412b80950446055c275844d0ae601642de8057163a1ea44cc8097018e08dc07a80fd0a3a296c12a4057960a07f400085df041e2c5c48d4019802a2c945938019065e2cac4e888d3066e246c214401980ae0062029cb2716422bac5928015107a230c52c8a4f00a6264c4cd89690eda028c1628a4d142e100c59b80990bce181c4f889f5147d014e00a883d164a2c9c59085230c12230c5278a5915d6234c1ac85fb12362df406e86a114e6017c143805304f5017e00a8b2512ee2c6c1c580b500be2c845938a4d04ea026408b85f50eee09ac502876c80af2c9c00a8b25108a0d3401540538e5e1082015c6090afd00661288b1b002a2c9c59288d316522e4c04f822302ae13ac00c848500e622f44d48513013a05ac02b4019806e00545938999013e2c944698b29172621141308b1b016a09440ae80190a7225dc214807f00a60244088802b068e0d0c1a483350d5e0d143d782c302ca111a03fc015164a00dc58d82511652027c1108157164e234c5c9815d108a266405a801912ee14e410c826109d61bc4282856d09ca2a2c2418819115e20ec45d807f0a722e0412187ec80ff01f428c86cf099e111c3f58247020a08d41a382590741006659484eb02ae1bc458d807f008602440888019005607a41a18349070a0e3c19a87ef08f21e5a03fc2191332098459484eb02ae1bc458d822311a614142b684e51516120c40c84a7114a0c242b98247046a01fc28c8031099e1fac082844b131e0d0c0f48316813f32fc468815d1a6209b44cb8581031207ec7258525163620b45938b25002a32a402e85c10f7a00dc12888d316522e4c59080b50522033424d8e5314de061c6de8523085217ec4b2858707aa3d047b185851e5a3ac404b8e9b0cae0fac3b582e70cca04e415d81250c663d6c555858f1d763a9404f8d7b088103365948b1b090a03341c5805f04322c845268275013204440898115021a13cc27083fd0bea06cc230877f05b2059a148cb27164a00545908523085217ec115cb27133220f4590821f0f9229f424f85b90ef628cc1c6842083f700dc1288b25002a2c9c4698b2917262c6c14882d503f6029c24b849904550a4665f88d102ba34c413689970b0200dc6bd8d850b8236446cd8b210b0e2c6c4168b27164a005465486231776397c2af881b0c9a148c59483d51e823d8c2c28f2d085215ec2fd859912ca36f45538e9b08aa023c752865900ca0b9c3328139057604943198f5b1556163c7588eba850b17ec051428394fa299a053c465014d09ee14385aa84ef213c426852312c502c658d80b5016109963d485de84ab234c18285ab0f9a1d8c3b2825482cb0d9c0b24261965213ac00185050ada139454588190f4d095e59089051639094658e8a7d0c2108a658d8223038a1aac49880590521089644389c6841b04941e742099d760824413414d84da221c0a641f982723d6c0fc83ce82972c7426e86850296283a105c1990d2907e6319812483cf19a40cc81dd87aa3cfa0cbcf33032d071e72f857b0ca106d658e87e1175217c20d8ced105dd06b633a8f588333249c3334197924e3d2a0c8cec11dad063e75f865a831b3afc76b400b801619120c4c6210c8505d6005864282db3e3433641539f1a18e20a7cf8d10e904e67c7866c825f3e3c31c41259f1e21d2081c6b9038d031636c80c481bb12f413d40d992860ad2068c5ad164903362868228815b116c14240ab815602b2063c0c7163d02de02e82f0812f032c49a408f829e042a02ec063129d005600a8b2b164e01742d78b2480bb023c58d8223016a2ca40ab80b7012e02c44d58903090a293402e8505074e101c54081dd02cd025e58d808f165202dc0668b251d3632a40178dbd012d03360478b2902ae2c6c11180b5002a2cac59380cd074611dc5928aa911ae2af42798495038e2bd42ba8819018a1c42066cb2519523a6c6de8097903632fc468809715c2037457e8b4b002a2c9c2c280b7036a3e3476e8037019a04a47588502819b2a4c2198d30816f2c7405b80cd00662c92066c0b7011e005459280c9965211dc1d18b1d0f52055c58d8223016a2cac5938aa911ae2af45a184f3092a2bd42ba81c7146e1d8440c84130602031428280030032014c04c81050a820e2414d8308818b19f414885410f6502de2198b1c812f0054593881f1649023e59380151642207c592407994ba1b82027ca5d0f521572026cb1d165213ac1d2876104c20a5c14a8411011d01063d68a5901f100a64d187d104ad005603c8b1b044602d400a86d900be0e2c13a89ab00520104211846f055a01745c28a75152a11ac06680d1047e0c040d6814710660132020c83300810136581897f0319010600a8b25163a00cc5818028802b35ec2bd8e5f009a01e400a8ca904e619446de8cbf11a2144401488331606) (ReplayFast.packedGroup 6 0x2ca47a083d500a504fe58e8d2f027d099620c8230845b1f6c1038229045902de05b8a1083830e9427684f70a1e118a011ca5d004600420c8cebb1e5a07040c8895504c9005e6c98b211a862c7469782ad034a005a05bc9c3016d00460088b2485b32c9452e8977058617240784047808e2c920b3c8a102cd082652e88bf0e620b64521418d9d360fac3f18e9b164a1dac0c6820909f50b0e58e85550e161d2c16142d995160b5e409851285870b0c58e42d58a62080a07ec0671a8623d407e42c59a860b1407942d38bf217ec13442d1997e04f46a1878701fb03f442a86a8858b225c4e140c993660322161c5550b8900464bb8010829717740a588c88583350c6548786856b1f4c50585fe8047008c58e42b18af6209a156c13d1a862c7469783af034a1aa2150c0650662064214dcd3104410a664b68984851b097414642919cbe005c3f18290837b397c2af81bc852315ec413428583f219a40a982bb029e082c7ab81ad04f701a4796417593da05d213bc20f13d909d61d986d0809f260c5b5804e84e319bc4a6867284df266c3e0413b942204ea136c76b04d906f62bd81bc84a31dac75d8983127e0942136c9551306014a111ce5f030e15ec111422d824a0aea099c2a102650806100822c84cb260c01f4053955606640294261964a0c2c1848298807f065c0f38139007e0aea12cc71f12c217fa03cce5f00f1095e796825680a705b40fd805284af065c0f38139079e00fe09281fb007e0f5479f87da84a32aac3ed8f570cd200fc128404f8a92013a12ac14d092509460ef81c70575090e39982370d2e1dd2115c1c703be0f3a114cf57041508966bd87ce84472194111404f8cd2013a111c1e902d21dac4c185491092209c75d893f16d619a409c83cf024a01a40fd4221886e12e472a82e0808b18ec0228066841f04f446884ae841b09bc79a855882a73d740a9412f9eba04ba01fcf5d007d082e7ae8562840f3d6c09741fd9eb611420fdcf5b007d07e679a8f4483d3395453741df9ec625c209ccf63027105b67b1816c838f3d8c31a418f8b32063a0e0c439031d06f62cc8656836b166432c405d80ba2ada0d9c9b5156d062e16b8072809b062c026409f813e2caa0d4cb0b112d006652d801883470c14591418b829a2a420c3c2e9038d05e632081c682e729ec175416b91a62a32017cf411e6a3d147ae8743005d059e44f86fa82cb021c1b8415d9aaa355c0de8528818f1854595408b811623d4063414d829a019a02bc9a300ad055e41988b714d61e7a0a5c50f176904362b78772820707043e9857081fb01746cd40cd964a100c06640f9965229dc0d140f587e223ba079caa709ea1222078cb25074a13ac1958b00809b12d41d784f51a620132077cb210b721dec2fa40eb95d61a8c3e4880081bb10cc69840cd942e1742064ca1904e1031e6cd833e818b294c42d40af851e216a051c541071604ca003c427000e228a04fc51107562bca04ec3a513dd026e25e859c812f235c59340918ae614d2042ca4f14da0b72040c8330a8501fe5948ad717ce12f203cc4551d4901ce72f840080d30f544a840678c7605e202fc9ed1199016658d8cbf105a02da029c14f0575013e7b181f8809b02dc508404791a618fa022c22500c500fe7b18632805f158c097820c803325e43dd80f8802b0e445244001803200bc5938b2500020054290851116360eac4698999108a205c53a803f14ea00ac4e4890a807f2c744a982ad177e1e9c0958977005600ce1fd8446805f00045938b2115d62c9400a85230a422c6c00c88d3016a00bc58e845b055a0c1c4cc881714ea15cc4a080330a221ca41a3809b0d6900ce3048b39005500be0008b2716422bac00c8015164a234c0198277175a0c1c4cc80ef018e2802000c001163a2c6c5948019007e00bc0ab822308ee2c9400a8b2711a62e4c05a80450a220132022cb2b065e217c5548abd0fba125451d81030e222064062403f964a00545938b210a46207c0008b1d00320ab421485fb045500063d48b25002a2c9c4698b2916360064000845b007e006422d8015164a21143d48477164e234c5c9881f0bbe062c4b38a5d01e100fe59085df122217e45cb82210a2214e4352872880032c6c00a8b2700322c94019899911a6211405a87a9165211dc5c9805f008e2c84064815709d60d042b68429010220644b3804f08260c0429c80190a222c8427581570f522c9400a84fd007e14bc1ba8173068a000448d867f065a13241b380eb008a141458a80ae809f01e452e804f0f521fe40da863e809f246c33f8466808f005459288450f52013c5928015164e00644698b930066207c21485110f5214bc1ba85ab00b2148c27980530bf621144cc88d31236204406381331476011a02cc99911a628c429185fb12ca211405a87a909961b3c0638053035208dc48d8811094e16d43d3860514762404423404f80f22c9c592804f14ba1ea400a899900ae052c46986490ffe1fe42bf867f08f9015e3e6865480a719fc3d485cd099228dc3a7899e808f1fe4423403796562b4c554401980ae2c6c00c80b51206014c01b8f2d164e2c942c28b1b002a006402b80b512062c84023805f163a3a6c6de8cbf11a220b4654814d132e16045a58273021e0e2c4ab803b0dee34c42f080f30c9a10e41ba8e4b07d61964758876b05ce)))) (q (q (ReplayFast.packedGroup 6 0x10744cd8993050e1f1447d8b370db20334324824f05ae141410483670a1e11b4240872100621fac06c83390ded036618b8ab903c207945ee40ab81b22c8c0078b25008e02c459484eb0046086445e8b1b071602d404e872314fa02b407185fb0bf22c6c1c580b5012a043c3008109050e0b3c16580ab0549038e16b8505046a037e23682cf0e4204140eb8481022a044c32587eb0f2e0592055c1591581008e4698977107a2c7410a8a5d0412008c161824517661b5a041c00f16462c942d78b2909d602ac58e8047117a27e455e809d11a625dc0208b1b010a02d41c580b10432020c591800101622c6c1c580b50b5e2ca44fc8abd11a625dc020883d010a17e42fd896904d2038c520890f04fa07dc124821d1286144c188860102321fe442c8287044e1ce43b985cf1562037c223408386b210744c98315050e23ec12786d90c92034416b85050a1e038c236848112460a2c11c82c717b9011e59285850af6397c5918001001e32a413986511d3636f458d882d06fa34c46a18cbf04ee01745a58787163a20f432984290bf6020c06c82d5165235ec026810b01f60f547a083e30e0a3cb44bb81271cbe3a6c6a18dbd00f2011c185412785420b9c3328139057604940fd8aab0b1e3ac475d40478356392c435804681c709a44fc8397121d03660078080815720f413587b8813b0efc04e400f9636003c5934011827a32fa007cb2511a625dc0078b23002209bc41e80410c12107448d893313d602ac2d589f9080606ba049cad514490046594801108ea13ac071845b0756003c28880b5051e0e2c278885b02de294c20e80b106ca0b5c300811906a22c24390828d03c2024a008ceb116522c8c59284f10a222664418857b1cbe04fc1ea8f4107563cb4469858512ee3a6c071800f105a00046a18dbd0e0a0d6453e8653197e32a42fd831d027a09dc47a8273044a19446bd8b4b10ca0134085876b05ce1994008882d164600046a18b25195232fc47a8dbd16522664469897710621c146bd804d14fa086405a837504062c8c592837500922ca41ea8f410b0a3a6c2bd8e5f000232a4139865110ca3cb46de899911a60d642fd897710621c14329831d1a8632fc13b813d044a2d2c085876b05ce199453e804104221e740c080791d76163c555822d036219bc3408d310316364c0b9844503461a5c5ce81310e02049c06c814a8407299c18485a90296244c5ce40119c961f8c4138ebb0b1e2aac11681b10cde1a340d58a670612004412285a9029604ac2d58505067224220d5c2110f3a06066a18dbd09722a9c6988281112d04fe5918b2511a625dc1bd888d0bf6286a071cb23163a003c3d485aa80e72c7428880f100332974161400f964e2c8c0078b250b5e0064039829307560a1c28880b501621b640718a77107a2c944cc8817005622c412083fb025a0c34189801081c71444147845b05260eac275885b0a0a05bc52983f9033a0a3411f8b87081501ce039800e811f023c49b816880e72c8c58e880712661bca019c50b08f60e4a00cc019164d009e6a1813e80332c8c3e2800f102e080c4188999079622d445b87d10ad22c944bb88d30056285c019400f964e2ca40078475076e13ac143838b016a02c433e82d6801f06ac4188b2300021c1453e8b290fa21f1428880b5164a194c21485fb0f2a009c17a834b001e294c119830d104615cc0ab87f70b7a08c445a8a170022205433d84c8801f2c8c59284290f2a194c469897710621c143e887c5163a085416c8a5d003218fc00886ab0ff22b0c007839d01c61982013cb23000220b43e48d93165206ac5928ca905a2350c3c384290f2a17ec2c58dbd197e04f402f8b4b030e3a6c758858510ca194c4698977016a14441ea8f2d10621c1472f83b71e8204ac013801115de35ec22d8219067e08443ce8367112e023c55385450ed601e41738ebb0cca163c55582eb045a2ae420781b10d4a19bc346807306ea039469886f703020c6a18ecb2500ea1dcc059431b9322114a175c0750ee506ae5918a7d035626fc4de891b08522c92103c2070fb60baa013c8d3091e085401342b19b26397c393833f0fc60ac2187c20705d708a4175422d96523d041ea822c861734c458e8d7b05a50c1e2c78eb11d750c1659087c9043e0c94184426d90ca09b2175c12505750b4e0d2804d0fc60ac2135cb2305a61692115c26b0a2d014e432816900a5024653b82390122208a06ec0fd1a86225c5dd83eb0ed6260c55581fb04563d5c3ed893f1d76080406e8616856b2c9417582b4857f0afc289413792d604da159cb2503fe2b240e88b25164229f44018ac912f602942b788b3063e1bf415486ed05de06145748ad9130e0e72086ca7d021a149a0eac83314fa149c46f41cb963a2974159419f964e2bac40b8a7d114a0f2c0cf856f03aa16fc25e81ca840b048c1028a16860734bc25b42fb891e299a179c5411332230216dcb29082628aa0c1cb2515061a8c57588170306108425280ef05b61ddc3be83cb100207344ca89a31256287450b853f088d0bc65928acb157a123c18f849f0f3e15a42b780b303a208c457b839085df2c942d489490a550bae4c0871e85d32c943bd8507091d099658e84d9148a0992172cb1b046e10ac0028573167d0b86221840885bf1e7415a425192aa094216ec86507d6014e4aa876b1306) (q (ReplayFast.packedGroup 6 0x2c9c018806316522c6c0cd82f9016a29f44198a53017e26dc58f848f093e055410f4071914a215c40587b701061c541ee819280b3018c5948b2b0a220144593803100761b3c5918059015216c40068b25163602d40cd82f909320bd4529883314fa1c1423480710ade02fc04e8b230152144405f8155136d02764db8b210482030451882370612166c1cf84a680e32ca436788a50fe2215c405885d0f6e1d640414059965614440288b27006200ec3678b2300e22c7c53e8b27164a016446d819b1635020e59488a50fe21bfc40c88bb02b212341e6826680e32cac0078b1e80c72cac0288b2700761b3c0318b1b016a144401884a90ae6094c59180a90512066c4db8b2505f2090441987410546217443184ff0b422c7a031c063001e2c7a031cb270a2200c458d8a830d9e2c8c0cd82f9163e0166593821505f501461d58b2a80772cac28884c509862c9c0188a7d16562c9417c84f3164e2c8c4198705007613ac59086eb043e2c7a01dc833164a13cc5938b231652205c3a082530e8e04cc2ea885d10c622dc25e811b01fe177c20e84ff03d623ea018c50905e50086413801381722c9a001c0510af6392c0018e5f006236f46bd8b1f0002350c1558013007610cc00887cf16962a1469885e1163a32fc58c8b1b105a32a402687e3086a19043288021165226ec1ea8f2d1e823b7474d82d31d6225340c782508077004c57f4021802626b2001c003138a0082001c03b00062c84009883316462c6459484eb00b2204c57f843314fa0f8c5518a9d163a02b45278a5902622c6c058821907162c9c0048b1f13f22c9420188c906ce018c1808235020a1bdc36c82cf05960dac11381130811018e58d8b2909d62a0420880de80b3004c040403b877e00860098afe80072c7c001801f024e006c009805100622c8c4d68b29013a10cc58e8a7d015a00ec1ab80871d8e10446bd8e4b1b7a32a431d8d3100c6265c0c483b915fe32fc58c8b1b105a01745a587bd1d36086412d89d313a23d043e480ab026215440108f2d01663b74000858701060a9c05b80fb12aa199402c84ab096213ac27084e706aa3644758815d01b9016653e886f0e42144c07281f503de0b3201dc03100262c6c1c5809d135a000c00f802100362c6424e82bf02f5000e0938b230166004c58f8905163a26b405587c9013a2bfc53e8b2913a2274c0568003082622f427680e5093a1f7a001c01316462c7c00081310f9216ac57f8b1b163229f4592838b10660f8c5278a9d15460b8c059830100b20d9c464800314fa1f2401d81090ae6149c37e8b2700ae13e2001c235000602c408a87af0f8e026435381350be901660098b19163e0004028803116462c6c1808e4b1b7a24140388d7b1a8627b43e78b4b0b0e34c4654805914220a9c09381310f9216ac10d89ad16522c7474d80b7164a20b432087bd197e0f547a08f2d10663b7407680e90096253443f80fb0e8a255425c8665040201944c18aab03f6071c15d81df1eae1f6c49f8eb11d75049e009808081cb00045bd811b0af101460098b1906fa2c7402489ad165204c4093837515fe10941bb83bf15460144072846510d621c41b381c11636118c14c4131963202d458d4127824e2a8c0098afe824f086c0098b230b562bfc1bb8a9d149e21ac52c8871164a12b447d8b2681733ac42c287068063003c58f401393ca2ca40188013163a02e458d401380262c844828b1e80632c640188b1e818b15044cc857680272c9c0098b29163e16bc592400f801e2c62039c2930619004e58c8013001e2c7a009cb1900260a3c2888b1b01722a5c0ed8263097e2c9c58f8b1d16461ea42e4807281732c8c58c828f076e1444054845b018a098a009cb1900622c7a006cb19001a004c05c89b6822b2c6c088890c821b2c8c054cb27021a2c940548b1e82271a3c282410d9632003c58f40a9965623a419b80a8817705c405d882281c72c6c65f882d0299021604280e312ba1c7a071c08504b1036659484851501033619387a10bb1032e3c280cb149208dc51a8702816f15ec0b4400180022c62059cae3164d02ae59187c9083902164ac895b0bfd020e69880b68003000459140479556081a018cb1b16462c9c12688330e0a29f428880b50106003c4168b23000210947968b27049a019c41987051d623b7401880cf01aa24e45928e9b0b0a16bc7a08047164e2c8c00780b5000200c459285af16522af410a80cf14fa20cc288837505e6066c46084bf14a605541868239051202fc17580f702ae16f40ea885701a2146c433861311f5011e02387c915c60b24086811b0485011e6de8b230002350c02f8b4b02fa1dac4c18aab02ea061c43289550cca364c7258cbf042a08446bd8ca90f0e225c1588aa71d761a3449f866f0fb619cc02340839642087c3e48ae30dda299c2a08b2501660bc414b85a2808f08a47ab81fd11720aea018c00f016a2c9c12688330e0a29f42888b2501660bc45658abd06122f2414b848f14d21504533402b963a155420f400f801e2c9a011ca37036d003e0078b2300022c843e485ab0a6610740d187ad164a2c840b987c914fa0c1432487f90ffe246c516869d034d003e5938b23001e2c9441e802314ee23ac01540239646003c02380b116360e2c05a8083013a2c944698977008220f40428b2909d6008c10c80ab06b2) (ReplayFast.packedGroup 6 0x23443ce821116323d040468d7b02fa32a43b58787130609d432f87e3104e004c5b58669005e19cc337868d000e2a9a01ac40301a1001e25c81a9031e34c2001c07110662c9c3828b23164a010453e8b19001e02d4416800716520edc02180710006049c17b8a53000e2ca427583b7164a20cc593870506122c6405a80cb08b608cc18686a5007a02ec01a84530ae6237c12285a9091e164c28286cf01fa04fc28c84ed014e076c0a5807d046a0e1407b8267010e039c0e78371042e11ca021cb210f92015c03b8b2716462c8402b80010f9220cc53e8b25024e02440938b29164e2c8c00088330e0a2c843e4815507aa116c79685871b220edc7a08b250b0a3ac40b98e9b1b7a15ec6a18b191cbe15cc05d8cbf061a234409e8277028a2b1415b8651169621944aa8665013a0ba453c8d7b021632a43b5889713062a9c021409d824e2ca41db8833164e1c1453e8b251632299c11b81cd0a8200c43ff84150c7e0fb41f2814b093201f417040918c3a237c3cf86fd091e176c45a8185142d01de0cd806311be299c11b856f132a0e443ff881d0c7e0d7c2504063964620cc3828b2501a603bc5168313091e24a449689d505f9010e023802d80f2004a001c007165201c41db8b2510662c9c382830914fa2c6400780b516460d5401d812b015a1b040e880c506c61d541bc86a7048a16a424787b50a562354287845b00062a1c01685730f3e0e0412f892d0d561aec5048239007a11cc11880770b4e1f4435e402d963201c4007803b0d820d8c1bc8b27018a02b405580b506aa13c41db883314fa02ec05c83c1139e20641808235115e010c0dd8790800f00040388833164e1c145918b25008229f42c28eb11632003c05a8173105a3a6c6de857b1a86397c40b81830c1200a465f813d02ea02746c9805f1696061c43280eb01a616a40df802d116e22d4191809103360d54725817d0ed6260c32f80070ade032c1d5809f0256133c6bd83d70c0a169c0e8848f1a621e941cc8231034a32a41ce88a30d061a7c1588ad51e5a178c009819909e2065c0ae80a2800f05cc74d8eb1164a2c9c2c280011a8632fc09e81751b7a01c458c800f016a027402f8b4b030e219453e88330e0a205c0c18b23005203ac01688b7116a01041918091033605f43b589830cbe392c1aa85a9061223bc2548a990aee0e441bc8297052a112436087b50172018c7968f3f09d232a45558d7b000e1e1c33482b10249028e106811281232c942d480d30c122c8c0208001163202d452982f705ea049c2478ac3142e116c3e280a30ae61bf41ec8719030a21e42a581450b661a94048822e81470eac367812705ea294c58c80bb061a1aac0a28adb01fa15340f681f301462d1a016c833164e060c5928705061229f458c879f0e8202942b980bb025a0c3409383c30482071424782a301fa16cc016412d902e2c9458c80c5052a112435680b9025604b40e882a281d72c8c0148b2510661c140208a7d14ce08dc0e6899513f2135204ec00116462c9c01488330306205c59287050612010453e8b190f9203ac351874901a6067c45987ff0bca0a7c2b98541132a288c1ec81f103c6116c172809d0372051c529887883072c8c59087c9030501c6592807112e62c9a0c7c0c11b25022e6de80011a86022a0a7c79d029d01c60388b26831300046a18b190f0d01c60388074829f2c9415a8987029d01d65928b77091e0c7c53e88330e0a02940e88b9680e32c945bb8b23155200dc0288a7d1066010403a89f9073a029403880d1123a24844574181964600043e4848a82f722dc5388af882e7043476e416f82a601e20b6cb270c1200045918029102e01045f382c903460fdc57582fd080624620b5ca7d0ee1059e393816682d325544d8812e82cf36f45084165964e251c56c80a082af161459340ed83f2044c076827b035a082a0aac0010565054e00082c51631053e16f8b24829b099458f4041930e0102008c001002104561398b1881db0454076815281cb0454072816c829725dc109404d809a2c7a09fc501029504e60b5841b165503f617f8b76801b003458c40bb852e02ea019c2270065005e0008016819b095407e4003874a000c55c40cb84322c6203dcb190391015617c862a80972c640938b2707562c8c3e480c1019609142dc8949014213cc5758b2908ea297456887170096033420985050272227c0b388a116361bf40ac830100aa1c3c42982af00f504e625388191132226c56783fe819b028427980cd1562059a09ac201002504ce58c80b5163504c6555812f8cca03940fd8115822a0aea093c2f90c5504960098046822b053c0018124801b000c00640478006011a059c0b31655044e001830e81ff000c0c8404f8006013a076c003025d03a60018222805f000c01740e5800604e201fc003007d037e001825681bb26b4595409f8006027a04bc097165502e6001819c8013002459540b78e6e2caa03ac075165502b600183f88157000c20740a98006201204ec003098d020e0018af280e31dcc595406d80061312031c003098101664e88b2a80a32b74595404993a62caa01dc0030631003659585111646014401d86cf164e00c40318b2900b22c74054845f009216c40068b251636066c17c849905ea294c4198a7d08d201b42878071165614445918059163a02a4028803b0d9e))) (q (q (ReplayFast.packedGroup 6 0xec5918b25000601040008b27005220cc3828a7d039a298c4ca823709aa00bc006800f16322c6c05a8035197e04f4468882d0a5a3cb475885851dba3a6c6de857b1a86397c6c98aaf0ca221944aa80df0332004c072882703f62aac79f89f71af60f6c654829a80c7000465f813d1d3636f46a18d9300be2d2c238810a80771a8c3b68aeb07be0f6c3ba8b1d013216fc080807f03b207bc26f4031800600bc006800f16322c9c0008b1b016a00d465f813d11a22c8c2968eb110661c1459285851dba29f474d8dbd0af6397c3cf87490076364c557876b0ca2260c432865f01be004c4138d7b0e4e28443f180311c9500ee0008b27197e04f4006800f16322c6c05a88330e0a29f474d8dbd1646350c3cf874900be2d2c0be803190c621742b281270c7d00be59388331646087c0c140178002350c2c5401587aa04c2006c003106629f45218a4f164e002659189f9164a2ddc0208a7d12e60024063839d014a100c0688b9680072c6c592800d000625cc59340039646000c10a800d00ea2c9a006c003163a2c940068b2710661c1400a8127002e2c9458e83ab14ba20cc593870514fa2c8c3d48215163200c443684590eaa0e6c2d4814904c2215c1e98680802f005c5928003163a0eac0068001164629f41ed8a5d10662c9c3828041163202d410a802f1646000c10a8b19016a2c9c01a8015024e20b459385931e5a2c940078edd1d363ac42c280011a862c746978279153605d46de83af13da32fc0d281b31696061c432817d0ed6260c32f8e4b0af6397c6bd82750fc6209c009819703ce1a04725800116462c942c2800f1dba2c741d78d2f1d3636f42bd8d431cbe1f246c980710d1a32a4138820d01da0774089402f91be299c11b81cd149215cc2a089a3132a001426a814b020a2ca4221830109d60b6a00bca5d16460104419800116421f2402b829f08421c341154015964a000c58e83ab00022c9c591804114fa003458c800f016a1ea410a819b002a16a400b812b091e0cb417e856f014a1bec3e883230c09005e41981831312018a006cb19001e02d40018b1d164a2c9c006819b005e3a6c7588b25164e16142bd8e5f1b7a00046a18003163a34bc13c8a9b02ea2c64007800d0336392c1dc865110ca20cc3828b23008229f405a8edd075e085441681830c1200a419486a3197e00d41d58d9300be005c15681a5025635ec0a68b4b031a07441488f2d13060a8c0098955014a153c6548197116a072c10681e70e12228c089402f96523d041db801500c604ac01787e51b2500be74d8eb1164a2c9c2c2857b1cbe36f40008d4300062c746978279153605d458c800f0336392c1dc865110ca2c8c10a88330e0a0c2452e8edd075e00ec360808d06060d8c0be86a90d4e15ac148876b07aa1ed400989831e5a197c0cc8046802b2c7452e883314fa2c8c10a8b25002a299a006cb2500022c8c0018215164e20cc3828309163a297453e85851d622c6400780b51dba350c6978279153605d43d48e9b1b7a049c006818300521a8c65f80351b26017c00b8b4b030e042c0de876b1306197c0178b27102e2c8c58e87a9042a2c944fb8a0301c205ec2ea81210142123c4ca8204805f3cfc038807900262dac33480ed0ce619bc34688c110da03d2006c003163a01dc0938b251646085459388330e0a0c2458c80b5105a00d40838d931af636f40008d43163a34bc13c8a9b13da1f3c5a58b25164e161474d8727142200340858065060e003c76e8b25164e00340098e9b1d6216140008d43163a34bc13c8a9b13da36f40bc88651e82197c5b586691e82003c76e8b25164e00340098b6b0b0a3ac474d802f0ce619bc6548b1d00020ebc6978dbd1a86397c0c58cbe80ef24145904071800236f45538d7b004d00d6419870514fa2c646d38da90e761e4c08888df14ce2cf2006ce9b00022c74697827915361c9c6de8a1100f22a9c0138cbe80072c644168e9b164a36f459180011a8605cc0388b271d6216140018211043e32fc09e8175006a294c03b8b291e8200340af81610d2e056c3488f531b26017c5a581871af621943938a1102161dac4c1865f0cca01f4796823303fe2a3c19d407d808e004c03c8aa71952225a006c07100ee000c58c882d00fa01c4007803505ea294c5918001164e000c10f8a7d163202d4592800d06ea230435580bb017e03dc40a86ff0a36058c264407d9af600047258e9b1d622c9459385851a8632fc09e81751b7a1e7413b804303662d2c0c388651e8208440b9857b1cbe09d4085876b1306197c3f1882700262dac334802f0ce619bc3468aa700022c8c65f80430f3a350c4658d93018234c42c18ca880ef01c401a8a530002350c5918003197e09dc09e8b27043e1e7406788330e0a2c940208a7d0b0a3ac458c81731d3636f42bd8e5f019200a451c844f1e5a00f43cf87410ae602ec18682331e7e35ec3e78b4b008600c40bc817d04ea392c432876b0fc625544c188270cca0492021c00116320b0201ec8b7116a0c8c1ce8a170806024a01acb2300022c9c001821f00e220cc592804114fa003c0b98b19105a066c01e869900520fec51c83ab0256182401a8817132a031414b829501721ab426d85ea806b094c3a08231116e00d201ece9b1d622c9459385850af6397c6de80011a862c8c65f813d02ea392c1dc865110ca) (ReplayFast.packedGroup 6 0x16e40504035806a15cc58e8027075600c42888b2316320a3c0178569112a223c5928b1b016a2a7c199838b0282052c546837900961e0c590850f006604140a883ef14be2c7c2778446806b15cc58e8027075600c42888b2316320a3c01780051142225444d888f164a2c6c05a8a9f06660e2c0a0814b151a20241bc804b0f061764590850f0b760d4c0198105053a054458f812307d21ea45a94027806a2c64013802f155a2c6a01ac003163d009e01d8035005e144458c828f004e0edc23a8b1b06660bdc17a8a08804f00bc52a8b29004e2c7a01dc003163d009e592828f1006144458c8ac909b2009c01d8b18804f164c58d80b5071605040a580270b1220d406481d28077049c1998b1a806b00d40018b1e806b0a3c5918b25100600bc2888b19163602d4199838b163e01540a5802b042a18fa018c001163d00be0078b1e805b2c6c02d8b46802f2c945938eb10b0a09b2008c01108662c72008c011163d0056796801480233a6c0168b1b00060044007838b163202d40038b29021e0e9400b84eb0db2041408c81ef044e1c841a8814105720af41ff40179d6225340088b1b001e2c640018aad1c9636f400b83b9000e2ca465f8001027a350c4f6822516961ef443283d51e823b7459d811d164a364465482d114220fac3b589830cbe04bc5b5801304022a9c6bd8896805b3a6c01680811e5900b658d8b190022003c0018001155a392c6de80170772350c65f813d00be2d2c3de8d93000e3d045948edd16763ac44a6886512aa0f540978d7b15561c9c09d401196322c6c0878cbf1d622c9c08e894d164a001c4b98b1f0002000c008807b103e14f46a18dbd1642364c02f810d1e5a2d2c04a8edd016a32a44a5808b1d360a1c32682dd0b56392c1ba851a804316145ec401d87d603ea003cb1b021a14b476e8b1901ba2c7c0018e9b155a392c6de882d163e2c947588021005a350c2c583b91af603746c9837d000e2c74698805f197e32a45a5810302a61ef41f58201003900b60008b1e80530e2c58d40278b421b2a010c02100022c7a010cb2317ce2c7c5938057164a01043ab83770136293c5938817023e046c4fc840317a2028200ec01301fd003674d80208013000458f4003800600342888b2516462ddc593800d12e6156c5548051006e27e453e8041146e0164024807500120e7438980a50bda08c40bb817f0da900364198a7d1486293c0068009164d00366bd8001164e2c942c2800f1dba36f41be8d3116322c6c4168ca91a86001c4f68cbf00ba2d2c2bd8e5f022a194425b80811e5a2c7474d804d0abe042c0da8955001a2ca47a083d5025e2aac4c18eb10ed50036419834d00020204796800f1dba15ec5928b270b0a3a6c6de837d1a622c6458d882d1952350c00389ed197e01745a584b7163a01340858e5f022a19442af81b512aa29f45218a4f1d6205b43b58d931306054c016803e800f00046a18044800700046a18045164e00bc65480031646000429b80271a8627b4006801d1e823ac45928585002e003c76e8e9b1b7a15ec58c8e5f13be01a41128b4b030e03a408581bd0ed6013c00988270fc6392c01882110f3a00a45538b1b197e20b46bd800680632c944018ac9000620cc593870514fa07440e6816b05de218c052402f804e00046a189ed003a3d045948eb1164a2c9c2c28003002e00340078edd1d3636f4796822507aa2d2c0c3810b037a05a2013c029004e0ebc06140298002350c58c8ca90f0d009e6de8d7b04e900765938b23164a0104000883314fa36f440b8029197e04f400e80cf01aa1e741fd8a39007a010c3a081a1132a0a8c17e8027025206042df8164804f2c8c001852d1e5a00340078edd1d363ac45928b270b0a005c6de8001197e04f400e879d1a8609dc53e804303662d2c0c3886512aa2c6c58c8247005e02d44198a39008200a401e87410a821e7c2b981050602043c08883fb102e0684151823d0e0a033c22782150af6397c085876b1306037c0cc801301ca209c0fd87e31556392c79f837508ca092c282835d0752229a00ec02f00022c9c65f813d11a200340078b19163602d44168b23000614b479688171d622c942c28edd1d3636f42bd8e5f006a00742a082831372364c55780630ca21dac432898312aa037c0098d7b004e1c9c3d48a1119522c74698816e804f3a6c2bd800d001e3b7459280031d622c9c2c2802f1632000458d80b5006a205c00e8541050626e4031876b13062c8c2968f2d1cbe36f465f813d11a22abc328886512aa037c00988271b2616a4014804110660f2c19187051af618143938a110fc6392c503886310ba272c31f812702550076017800d001e2c645938b1b016a00d459288330e0a0c245918029102e3ac42c28edd008229f40188573020a045c00e89830ed6018c15485db11661ffc0cf85e505ca265450e84d5164600043e28b191636041408b802914fa00ea00ecb19164e000458d802f016a00c42b98105021e2c8c0888551022e2c9401a802910661c140208a7d003a000c296855100022c9c65f813d11a200340078b19163602d47968eb1164a161476e8e9b1b7a15ec72f85db1b262abc328886512aa037c0cc801301ca209c0fd8aab1e7e0e946bd872714221f8c03c8e4b154e15940138127014e1b3c247401d94c6073411b82e5132a287426a801d0f8a)) (q (ReplayFast.packedGroup 6 0x658f8001000e2c92000c01b1632009c58f8001000a27e423a8ca901c632fc46889971af61f3c6de8b4b1a8601ec58d838b016a20b40588b251d36009400f801d09e600ac7a0835305ae364c5938eb106022db4122894d0cfa225c0b38023001e053c1438aa70c9a1a042d582e303d2219458e8d310436198c04785f704420054725800d13060bb45b58016800f006c012801f003a0dba002ce9b164a001c5948025000a2e4c58f400580362c940038025000a204c279801f163d001658f8b190036002c0038011164a00b4058823501b21f443e48d43000a15ec2a88f2d004a32a400c804100622c640718cbf11a22bf46de8b4b00f6364c58d882d0026193400484331a6100266de8b250032055c7a08009004e2c947588085005212240f44009919216a4312848903d20022018cb1d042a29743eb848f164d002e58c8027000e2c940168f2d1636009465f88d11952038c4cb882d163e35ec000807b003e002c6a18dbd005606243408b4b1b2603340d48b1d1a6215ec19f80f302ae19340f48e9b1d6200a2004c027011e0022016c025005a2c7a013cedd0219006e58f8b21164a006c59340178a9219bc33980268013002400b402f801202da016c0090a7900ae00480b280530024029402780120a12012c009012d008e00480368043002426b401f801216da00ec0090f11006e004881e803300245bb400f80120142006c00d1649002658c800f001204345568b1a802b0084593400b8002350c3e7820f197d00265938dbd1c96006400580071652006c0048d4300ce05d41dc8d3104f2265c1128b4b0f7a2c942c28e9b1e5a3d040868edd003e0fac00e8955002a260c758876a803f030c00dc00b14ba0dda00cc00b0101004e6c9808a801f000c58f400b8016000c58f400b9632002c0938b1f001e0ccc58d400b963e002c00f8b2909d60edc00d80130a222c6400c808300da0bdc17a81c5045e1b1c01288bd004d006601486cf164e008c2238019001e006c58c8a5306662c6a00cc019163900a600f8b2908ea002c27583b7051e006c2888b23042a294c0b880b904ba08ea011c28f1632003c592898b02822c6a00fc01f164a008c1478b191316050458d401f805a00a45918b1f042a0eac593802b164a049c00f801b088e2ecc21e8260805b00a458e8b1f14ba0b0a015cb1900460ccc58d402980462c6400d8a5306662c6a00fc023003601ac014801f163500a60168b1d0036052458f8b230f52283c384834f042a00a4593800b164a0eac035828f0026144458c812705ea0c34363802500561b3c017838b163500be0a5863f0a1e009c21e806e805b008c58c8333163500ae5928b270612123c22382371792261c4c0814b0c16203c2a085e5119e2b9c26a402980162c941d58b270036144459183e11592020c0938a530b262c7410a802b148a1b6c0e886b0804f2c6c1c58b3e8047003c58f401b8a22006c59483b7163e000c0578a5f16460a3c5928b2700162c6422d82c3042a2c6c01180b50716052c078401b8756006c0018b1e80370a3c593800b002614445918b19163602c401180b5071600cc0868383066605041bc887701522cd43f5801a80472c6c1c58b19016a0a3c00581c5163e003c19984e30281006e08c801b046a016c0a1830c80172c7c6de8d91005a350c5908587001600a458c800f0a22009c14785770266230472583b9164a0d74593802315d62ca417a82f7024e3b7459183b708ea3d0474d85851d6200bc79683d514122c7469783af04f2018454d808d01b6270c3de83eb003a32a43b58955197e260c3328489026a011a014c02707162c6a011c02700460e2c58d4023804e008c5918511164a2c7c1db84750052003c1478b190aee0bdc17a8a0880530a3c5938b1d14ba00a41c58b1a80532c843e48b1d096602f410f8139029600c2011cb1f001e2c8c593821f164a009c1478511163200a458d8577016a049c0a5803516461444013828f164e2c9458f800f16322ca458d8aad164200b401480b502960ec435180ef043e1f2400f82410e9203e41518a7f01ae008a01acb1d14ba00c616180ef16b900be590821f026d00b60008b1e804f000c58f4013964e004c0018b1e8027004c5928b2316320a3c0138b1f042a2c74367802f0a222c6c05a83330716049c0a5844714ba0b0a013c013163e134c26786cf075600c42888b2316320a3c017800508b62c6c05a833307160a4c00f8383024e0bdc17a8a53094605142478a0910ee02bc1c38a8b08f61fac59a8b2902b2085c00d85730dfe1c543ac81948037041401c81088027009c1d5802f0026006c58d801f963201cc199401b88b623fc0a2808880270eac0188b23005e2c640028b1d164a00d458d8333024e00ec01a803116460d4c00987c914ee09fa009c0271e5a00bc76e851116323ac44a68b1b1d3636f40188d43163a34bc13c8a9b02ea2a7c72583b900be2d2c3de886512aa0ebc00d8d931d362c640178511153e392c58e8b25105a00c4697827915360ebc6a18edd1b7a004c65f81a5025208042448ca88037006c4c1876b07d604a40d28cbe8037009c796801b003e15440cc8b19005e2c6c19982f507160eac0238f3f04b613ac208840b00da07840f286ab005900ee59087c900762c8c59087c914ee09fa01dcb2908ea096c2088ad10386056414f87591292) (ReplayFast.packedGroup 1 0x58f800316462c9c58f800500020e8c59483bf00422c92000c00116522c7c592802f0039))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000a000000484005000000000000020085000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000a000000484005000000000000020085000000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000a000000484005000000000000020085000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 91, 101, 156, 158, 170, 175, 178, 205, 207, 235, 250] 0x40008000000a000000484005000000000000020085000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
