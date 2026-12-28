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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229218ac79f16450b6e16d8b2486272974188ca7d061f20cc521409981322c842e28b26861b2c743d88302861713145954309905e0c1e3fc8878860b25fc2f6861886072c742ab8a5d0da109fe13f827903950c062d78b2485ff0f9c1f780690822074a17ecb1d0aaa1c2c36c42fb82ae0ffa179cb2b157a2a9a178c69f0df50bbe0ef867f0ced0bb649e8bd112750bae3c382e685d327344e781ce85cf22e445981d485cb0edc171c4eb09810b862778aef16410b664a282d885bf0dd41ad82dd85ea0bdc0e542db8592243416cc94903a90b5651a86fc8117022c3a142d3964213ac04b81fa85a31a7c4e78676859f043c08881d2859b2b2c55e84c88597235446c81ce840b2c841028b7104010b26592890902fa2432162cfcb1fb509161228e0c8587091470542c1848a382215dc2451c0d07e60fc8d20856f07e468f42b583f23472159c1f91a350ac60fc8d188437086c68942ad84363442155c21b1a1d0a9e10d8d0c8543086c685421d843a33d214fc21d19e50a7610e8cf0853708746774299843a33b2146c00b19c90a1e11c8c8c84ef08e4645427584723222139c239190d09c61158c6a846308c462d426f84623162119c233189908f61198c4a844330f411e8221185d09b611e8c2a84d72c5c354426996261a32130cb1504c1018658a806084cf205c502426591ae2c9a128c703175e1c02127c6990e01093638386850dad092600387b50f161f8a123c1051635091670080011c0508d667b868b19f108be3bb87790ef61df40ea88c9119a2cda015cb1b020200ac083422d93a2274c0e74225963a1b5c5d286d4843b33a40ef8cea8437341c68481598d4a1a9c59081591651082667b8b6b19f107e668a81e71a2d03ee2f78b22815b33546698ca716c9002e0058ccf197d002e12280ad0472323c11b8c81046a31c41188c6101f6082410d821d044a07e40058fd91fae2fc2005c00b17fd07e60fc8c0c844b08b460b421d844a309210dc21d186908261048c4481f708bc62940ad847208dc11582310466328c6528c911926323463e8c7f18e631b462d8c4d01f6088410d8c2d185e30a460e80ad183503ee61e8c3701f62c6a122c239046e08ac65c8cbb194e090464f8c8d18fe31ac6318b5518c909066538c9116be324a11ec23d1832075c60d423d8436307211ccc8303c2321211bc22b046a31ba115c237047208ac110821b187e310461c8c2d185e30a460e80ab183508e61198c4e846f08c462e4235846a08cc1178c50846b08c462f4233988e000c624423198aa076c62b422f841208ac6214209843a0824619421d844a08746114225845a089460a422d845a08bc7eb8fd517dd08be0058bfc845b07e4605422b841208846184209843a0824610421d844a08746094225844a08ac7ea8fd317d908ae0058bfa844b07e460442218412086c60f4209843a0824608421d843a08847e98fd117d508860058bf8843b07e4603421b8412303c10d821d1f9e3f345f3421d80162fd210dc1f918050826104821b1fa23f3c5f4421b80162fda104cc0503f32c54600400b96222fca004c0091746002a0fbc0091742002a0fac009173e002a0f8c009173a002a0f5c0091726002a003c00916fa002a002c005168e001a0f3c005168a001a0f0c0051686001a001c0051682001a000c001167e000a0efc001167a000a0edc0011676000a0ebc0011672000a0eacb1716262cca0e9cb1516222cc20e7cb13162e2cba0e5cb11162a2cb20e4c00b161e00220dbc00b161a00220d7c00b161600220d3c00b160e00220cccafd0015062e54a800a83132a440054187951e002a0c2c9af0015060e41480068303209c003417f904a001a0bec823000d05ee410800682f3207c0034177903a001a0b2c81b000d058e3f8800282c31fbc001415f8fd2000a0aec7e70005056e3f28002827f1f84005413d8d7e001a09dc6bd000d04e635d8006826f1ae400341358d6e001a099c6b5000d04c6359800682571ac400341258d5e001a091c6ad000d046e3398002821b19c400140fd8bb2001a07cc5d7000d03d62ea800681e7174c00340ef8ba2001a076c5cd000d03ae2e5800681d3172400340e78b22000a072c58f0005038e2c5800281bb161c00340db8b0a001a06cc583000d035e2c08006819715f400340c98af6001a063c579000d030e2bb8006817b15d400340b78a86000a056c541000502ae29f80028153001c29e8004814f001c29d8004814b001c29c80048147001c29b80048143001c29a8004813f001c2998004813b000c29880008137000c29780008123000c2968000811f000c2958000811b000c29480008113000c2938000810f1484004408189fe002203fc4fb001101f627b800880f3124400440778736002203ac26f000901ce135800480e30994002406f846a0002036c231001101ae117800880d305840024067827e0002032c1390001015e09b800080a302b40024047814a0012022c0a1000900fe04f800480630274002402f81360012016c06f000900ae0348004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x148e0eb803288031004594440988122ca2203c407165110162028b28832f065c58e419183222c7203dc00300f506360c68b1c8327064c58e4195832a2c72290c1df0ced07fe0ff8b208403080459041fd83fa2c82101c2031641147e36a8b1c8a3b1b5c58e451b8da22c7228bc1f715fd145649d8b268a1324d4593450595522caa281caad165514060048b0289ff2a9459544fd8f3e2c8a27dc743163d13e65558b2a89ef2a9c595410382062c6a080c1011635130e2618b2a85db0bb459344f583b6165220ec7a11645105e3cd8b22853b1e5c59142698012148a086cb1d0292048c086826884eb105c20e8b348097012c2ad8b1c84670a7413a8cdd015a337c65f8cc3195a08cc64880fb192509d613a8cbe870f3b1c1c38ec889df1e6459144ed963e16ac55e868b0e85063e0c78b1c89cb030405f81ca89bf1eac2d5861c89bb2c6c11180590201136e6aa870f1aad0ebe1d781ca820f041c58d44d983ae20d42b78546849f1c1c12744d794ee13565238bd5147d11b62368c3a84eb09d4663438d871a3e7a268c38d1f3911362268c66886b10d463b44c7964a200c4c58908897b2c7c2d484b1963e1dec3a3437b964a0dec401891085af39cc16b8e74895f369c3bf8da8895b2c7c3bc86850e9512ae58f8b210ef21d2c0918770893b3b1c4a58ec889371c740e081d5092f00140e944959bce08dc6f244939b6a36dc6d38da91b362dec6c944919ce622ec73a448f8ed62c82246c35916ba0d8a245cb2b14762a9a23cca8508f22ca2244c157080d120e2d4898b08fb0b9c20d81d488e32adc5598b3688070d7c5c2835885c729f41e08a3e851b251c4a18b3684ef235c46d827185c62caa120c24b08220faa11cc47f02da114a11bc7d3164508ae35186fa843b032c06d88768437100c594420983ae151a0fccb1f0e962f043a340f18d061d0a005c20908e207e410d82311a0a087413b8271001608ac11b823919ca339c12080f119263354632860481e331ac63f828d1922334c63980f116350a366468c7b1916328465a8cbf199509c61388c9b051a02b46584277851a02b413b8cb5199a002c67344719a4634b2104cd411a7e11c469782091a6111c61188d01055a0adc14fcd231a5508c614f847104ea33341188277196d11c66718275198e32fa13ac231196632c412082338442325a118c22104e23272110c27508e211f4118823308da088223ec44d18d111c621a8c7888db30dc2b98c3888d737cc0038df488c338bc0028e3088bb38f441b8e3e88af2c6c78083911e0511467b88a5f1ee50e361c68f9b09b23e621c6c38d1655113e7dd81f71f790a1e7e180091f8909de1388ca1050e10d411b8c7c84e309dc227844d04e1113e21a8c7a889b318c58f8c650601112e5938e211032388a0fdc1fb1641111e1d182fe88772c7c55d84398d121d0a21acc73013231d2219ccd319aa10b6335866503a910ae7368e811d0639cc73a8e671716397a213c54b0c3110960f081d288431a6437f441b8ffe22021fec98713022cda1fac4d91532132a1f8c0010502090c11d43e38e922c7a1efca29141d0f6e0ac80990ece07ea1ecc83314aa2912178c2f1039d049637e812501ba07521ebc3d10f120c921eac90716490f4e3a08b1e8387070c59a41258df6049437e43d18f1a1e44173426b8df61bf40ac812504d50f2e2638b2a878f26f44df81ce878b1b4c58e43c1908621240e743b9816a2c6a1d8c4110826074a1d0c3c30782072a1cfcb25121a2f2c487439d92122c921cdcf5114363d4a1ccca55107629021cbc413028e0faa085c413028e0fb201bc1e70826051c0dc8166806b369c1088da8805b19b43378b36804f167c30c4025806e009458e8b230f621f4c3cf4025963600b40128027048e00d40854395944a287c59b438d9f323e6c55f8b2487131ec43cc438792ae25440ea4381943a288c59b437f92722c9a1bec9c9138e073a1b8cd5b1add04260848b1a86df1e84591436d92222c921b3c81715060c5a1b2c93f176e24f21abc0f501de185a1aac69f14090d4e7c181f11f090d467a88f53145228ac0ea434f9636088c085434d82162c6a1a5c7b116450d260ea87ff1221041658d8b570209026604c8b1a868f3a5c756434394fa20cc52143419e1e07ac788417d9f4a05f2199c77316410cc647488f106b10c761988fae82fb0cc47d6415b94162ca207cc16302f9039658e86df0da500ee58e87b100732c7436981330da100d601b80390076000c0eb8b1b013200d418f8b23163a29743d883230da604cc59389a706660c740728333063a2c9c0ad880b03aa169458f40e5964e165c07281d5101624f201acb1b013200ec01c8035006e2c7418f8a5d0006075c5918333164e269c58e87b10c32185c19186d30bca04cc07c815b1022073c33f8b1e82b72c9c49e815b039e19fc58f432d95d60cb218ec0f306390cfe53e8a42867b1f14384870086771c243868b3686733d4420a8f52866f2c7437086d2866b22bc5d788ac866721e45e9887686633ea40fa8faa865f2e441b0432d8d461daa194c8ef06510cae40881ce865323b40e7432781ea04d40ea4325916a22dc59b43238da22c720bec11b039d03e607c82e703aa05f443b432195a62b7459b431f93122c9218ec17d03a90c6e593893d17b624da18ccda7041636a218bc8a717a6)) (q (ReplayFast.packedGroup 6 0x19263be8b368c8f3afc76a452581ba03243814085810a1492322ced51dd10496051809f01920492321c38b1635190602e85d88c7f2c9c405852f030222ba302c60505b2145231ec079166918ee17381d5101622ba302cb27176e16e4302463994a2296c59b4637977e0f1231aca77045518ce79b86319e923d6a317c38b091918b640b8a75115d18ae2b88457063a134414f817d056d10362068b348c531dec0ea460b8c162ca2313cd851b3518463088bcd0c4b15a453e88aa8c2b2974309c87b179221f2308c56914fa22a2307c5a109e9183634284fa8c17103423784068c0f1dec2dc85468c0b2c9c16c81d5101614ba2cec59d09e9180e59086970ef21582300c13d026215822ffc87901ae22021a4cb2505b60b642d483488bfb0b640ea87ff0a6917ee22d82388bf32c944018ac9073911a623484528bef26242ab85ab0f7218622fac5a10ab517ce59281d505b216a429a45f195962c92263cb251592131a1b7c7a906dd17be05c80bb039517ae10481ce832f071c0e285ce83131a6c2b0418794f214020c2c185166e061c0c48a4283232c740c88b69032d179e2a682088bc705bc0e545e1914a22a40b28124874f0ea41d381ca877f275459583bf13962ca22efca7d147d17764db89b9039d176e59285a90aba03f429443af942e28640ea438982da0e2458e43ad875a0eba2ecc03d017605ac29145d7898217560e381c50395174e0a88526877b0ef41dd81ca835b06b40d881d28ba3262c59245cf852a0a5c0e541619022150a0afc15f02c214ea2e6cb230f5213f22e5cf2f1e8d17267978f4285833c8c77b82c08b8f3b3477045c59d423af22e1cea11d6d170673c8e8e8b7b393c73142ab9c9e39a2139c273055515e66d68dc28a2736b46e444959b02365a236cd811b390a861508d6e88d734d46a6427f84fe351a230cd351a8d117622884951b891146158846d1b5d0ac6158846b1b310ac615884611b050ac6150845d1ae10a8614c84511ab90a6613f82b11a9109fe15082991a6d00ce007800d03ae016c13f803289371c540dc849a889f26e40ef869f0d0619da226cafb0d550e3657c868e84ab144c12a42158a260852110c2210af109b61108cc304da113c66d42a184420a842268cc486a70d4c1c6457586a615d22b8c5710ae916ee7a78f608b6f3d347b045b59e9e3d7a2d8cf4d1ebd16be7958f3c8b5b3cac79d44359dda10d22d1cec51db5165e7618eda8b2b3b1476c45939d863b622c8ce971d5d163e74c8eac8b1b39bc742458b9ce23a122c4ce711d0d161e15d8e5a848b373c12245859ba209122c1cda51b7116066d28dba8aff35dc6c6457d9af2363a005c00b1ad115ee0058d668af3330c15042218af2088464c4579992a32ba143cfb3050d0ade7d88286855b3ecc7db429f9f623eda118c2311aa109be1188d4e801708c40058d52846709bc69c42318af20a7c15b82ad046608c4681457984de34f22bbc26f1a750a1e7da8286863b3e9c18e438d9f2e0e322bacf95071913467c884d086a73dbc1a945719eda0d4a225cf6b0895115e7b4844a886b3bfc21a42c39dfa0b0a1a0cefb0682115c784434186823c5a15dce1f05750ad670e82b48567386415942ab9c2a0aaa122cde304890a9e6f082a68537377414d42739bb209ca24acdab08db3654235cd7f08c335b422ecd5908a33514158c2991a650a8666c826c8533113c22882b1054233ec66b829888a3348c692444f9982113664a8caa847b30a411e42c5984e08f2143c2c5050e113c7e04287850e3f22162c2c5089a113c7df444d850e3f1a1a9c3531f0211447bc435386a63e2a225c44b1efe11447bb444b86a63e2221ac43508ae3c3221ac3411e350b0e16184571e150b0e1a08f1885830b0422b8f0685830d0478a42bb85760b042258e2c8583118471d42bb88ba392215ac2b50576112c71542bb88c238e215ac45d1c8d0ace15982b5089638a215ac4611c6d0ace22e8e4485570aac159844b1c4d0ace2308e34855711747214245848a0aac24a8df0855711ac6ff42a785860a9c24a8dee854f11ac6fe429b85820a6c24a8dec853711ac6fd4273857609cc24a8dea84e711ac6fc426f84de0ad41198cff055509be6918d2884db09b415982a7053633f2136cd231a4d08f61398435089a09bc11e826d08d915b64d38b2688371ddc3bd877d0ef207541fe841a8283077c0b9815102810f7e594880d07bd15ae0ed859b0b291086383842087232974187424384860e4458d424392ca0d7a058c1df075205140a0408383b602c404b80828477000412183a7047500260048b02804f1794013456795be2ca45718ae505f62c822b2c511148509361268b1c85a3077c16842e585ca2caa264cb1f0e962ecc3a4416783ce104c0a681ad028e059a262cb2b09922e442624105820a0422057c1e1015d158e2648b2a8983130459544cb89962caa1ffc3ff165115863b88b208abf1db4590455d8e8e2c7a2adc745163d15263a58b1e8a8f1dbc5904007800e1f8a2a2c6d91639150e00087f283e307c454b4541940e2ca229fca0f165107d60fa8af68a7b0014416453b940a2ca228cca0d165107de0fb85188a731e64591453783c2176a29ac90f164914ce49e8b268a6324dc593452f927e2c9a296c90b164914ae000823a8a532434592452783be0502292c1db0105) (q (ReplayFast.packedGroup 6 0x8405745db8bb62c7a3e3c9890f8d099e1338b288d8b02cc3624671905e19c2339c83b0ce50dbe1b78b2289132ca427584888f2f02743cb478d80b21e3239ec4310e791bbe3778b248013268c00446a78d4e11ae11a846a8fab2c6c04a81068d67297435947d3957a13e23e7cae309f11f1e2d587c68f97154c43f43a1874214aa3e3c8031592244a3dec67f09f51eee1db8b2886cb0d9459347b783ae073a3dacee905850bce59589d305e5017602e85228f5f073c34e879e8d831b04595476d963a29743b686128bc31f242f046c191ae2af436047a191ae2caa3cfc6830a411e7638586fe8a2f2b1c28b470381b2030c3814655901e19540ea479b8f2e073a3ccc3b3076a072a3cbc091011a1b1a3c8cb1b020e2d3408445ad886a16b23c6c0b302d61b0a3c4c39b16510a8614c82a106e206d46a14787964e127459247859636041c5a7834c8e4f3b441a0c7271dca0d023c1c11d163518fe385863e8ee73354669811d1635191675f864505851dc619c835116511dbe1e387fd0a851db601c82e68b8f39cc5c58e748583171c160476b96461f2427e4765939228fa2afcb23053a2eec27e45478a8e2f0c2af45f18be22c7a3b0cb290826053c349426794ea099a097c2cb0c1d04a62068129025e0ec2398cb211b2212bc371cd9b1b6118ce58e85570dc5152e22b83198e4a18ca01ac03506322cd2057c2cf015d01ce1ff8073080d0cb65368a7b051909d61968b20822b044c08a8275059d124e6db84931b22366a292c87b0d6614940ea42098a960822345cda70de236a20dfc2e90e6106ee0dd81bf166905260a4868b16391cf620a842f1652074c514873c8ebf2af4592475d9daa3d6c7748f4905861d663928f368eaf27a427d475382aa1a4a3a8c5a703a91d3e5948477080d1d360808b5b02051d2e04c85088e93015408247478f5616ac30c47458006074a3a0cabd155d1cfe55e84fa8e7b000c0ea473b82561bfa39cc8150a8507fe590820316ae07fa399ca5d14951cb63968b228e2f2b8c56f87168e632b7c557472d8f92173238bcb290e2e2c82395cb1d0292064a018c247006204022ffc4911cf911a644085ff0302075222ac45508d107066aa8d57037207040e946d58226045459a465d81f6107232ccb25157a1af2315ca71116e19b22c3cb230bda13ba162c2c50cb915de162862a886b196421a42c18daa196416043418cb20d0211ac2350aed09ce20782728567103c15942b5881e0ad2158c40f0b0d09be11a826e846708d41194231846a08c211ec235047a0ac213fc23d046a09fa22ec235047a1172228c23d046a11446e142a1846a08f41504299846a08f414c40ad846a08f4056457f801615fa2bec00b0af915c6162857086a70b141a94575858a15d2225c2c50895115e16284568b5f1b542d745ad8daa16b2161c65905851c9e36a8f268e4b1b5479447238bca17a40e74721931e145a287c805164913c62788473071e089c28782688e3f17942f4822c8e2f0554293465b8cb62c9a383c15704051c1659281cf0dda1fe41ce46f7892635ec6c246f18f261e3c0ea4671902619c2377c52d179214a2376c8e311ca073a180c301163d1ba614082850395049653e81250c491b8e3dc851a8dc308f411a829909b60dc236fc99912e11b7616b8e670db3392c72945bb858a3d2c35585bb0aea115c369c31d09a205f436946d1905e20d40e7457b90662912005c2350af61b646a186d70da2002a36cc26f00151b5e0da8d2e8dab3c741df8f1e846b33dc67c86d5046a2c7a36ac14916390b1653e8f7a847b08f42ac82c4881f103c59246d39f720a1a368c233046117f62fe8b248d9f11d422946cd89b634c2365c47507fd121e2438477148505e60bc851882cb06040b285308d8f073c1be86a105dd181e3038b208d8b016c361425f8a561ac412f8a7d11491b0e01e85228d832cac57184f88c372ec430d46bf918a293c44046bd964a20142d5839c809f009402785228d7711dc22946b9902e284235bcb1d14ca1a2419146b58f6e1efc19246b390f605ec43c464b839e1a44325413589f604d42ae460d963e1ee430646b184ba14aa357c0410a45035e06d80d70c2d05e60bc853a84431dfc11046ad8e0e1a5c128465185ce1942327c64f110111e623c88a8899b13ac2664093963a1c1c342824d17521512042c0930109002656e80088c7f1c1c0ea40ed8a1218fc29780ed03a91aae7ad8f5d06723cfc7a246a99e8a3d5a353c4db1abd09b658f877b0b52088658f855b177e1572056c221015a09b2352ce531ccd06d66aa81b51aad1a6e45c86108c9708b432546939652086c5c184068d1f3ccc7a24253964a201458882528d1b0a7c15b465384561a8c32946819aaa1c746ab467d9afa361233ccb210d2e1c0409c83328cef2c8434b856102721c0233ac0eb03a919ce4e8867081fb21641ce40ef81fa03bc294400994f20022079c36d01e60e72338c7f90a8519be148828b039502be04a80ae8cdb22a45e688aa868729741a1465f9aaa1c546ab465d96523d0419c85b11e923d6c315465b95be13cc59446058c0a2c9a32ccef10ba23bca207ce0f100a3842206c40f0819195e6d3878f1b5119563518a770456194e06387008c931ddc324465183aa11f43ff864f975221fa0c4cb210ef20622326c521039d192e0e7867b0a41) (ReplayFast.packedGroup 6 0x186418280fb11b90f5e45e8b1f0f5616ac44982f50bf220241eb84470be22b0c56383e7028a0b742f786c30ae619b417587d109f9111e34d88d087af10dc21f8b1f0b561eac4c485f910120bd4221844515162c6c47385f115862b1c39b83e7028a0b7427281d707ae10dc21f85f907de1eac2218445151611dc27583f70d3612ac3bc812b02721e3c12886ff046e15cc0fe8523012a009422344ab8bfa07841ab84470ab201321ebcb29102e23842ac85230ae616bc18b89a305d508e65908989047220cc58f87ab0b560f5c5908239163e16ac3d58833131210fc21b8a8b08ee1a6c3e484ab0cee20243bd85fc87af0f5c404877b0ef21a6c2fe48e983be0b7211ccb1f0b5608e23abc0d705b207540bd853487af2c7c564875707ad19561f783f3099512ae3e48b1f0b561eac56484fb0d061c8c3d1423996422c7c3d5843f086e110c222844104721b3c59487c915d612ac30386550fba272439187a287af2ca457589b3102e14fa175c3d705d60c92026c04d0a45239e09a82c90bb623441738553104a19b2449c43f0886110454588e71652205c47585f1026a176c47482e711261232474c1350592176c46882e70aa623a2475cb2b09962de426148e9904a22aa473cb2b087e110427584cb0d3617c446848e595da1422470c619004e1c8c1be869f0a41237e30c830501f60d6246ecb1b07160d62468c13505b50d8e1ad8b6106c51cf6164832687b703ac04c88b107ce0fac24c820107b61dfc39e815a919f2ca434c813d108d233658d838b0f5603ec39181df0d3e0b7429086c500b61cdc29181050692156433586168fd715a43f546298ef218a2465c4a307cd040e04a81029193051429348c795d61f72019c041018200ca404c55d099217c440448c18082163a2a4c8c1164e15223b7c14909f51526421881108ea10fc21b808f0ede2a2c58f87ab0b561fe44c4869b073a14d42a185f115862b1c16c8a3707ce0fbc27e8149082a1f443e28549051a0c9409c81f08233087c08c87d48297052c29348c19652271c33848bf89ca0d6245ec97b0bda1b7a458c12b027a056a2f5c1cf0e4615bc2a685ea8c7b0fac31e807f87ce01fc1f5407d9656133c265807d07dd1b4e44e85750da5144e289829a9147056437d45c78b8e397a44ecb27113a2ca47d08aed1f4522767d084f31f45225e5928e89164e236c745457d9ad635d42be44939b42124a448c5a51122188243fc15909e6280c34946218c3a2e9c310477f8efe083c590421d843a036c5ea887e912715b445743278e6a137c30c80cb064d224627d83270ab9174e0a285d290eb2c943ff88508def2c846c98d9f0ded1306046856f10e90f2e59583cb098122361ba88769117139458d48898eb23d222f1c1710bc5221e2bc8272910b15bc4554881901a22aa43ecda7041a36a243dc20f1af636a46c286e290f30e2c05a835c90ef0e2c05a836090eb0f04336486f85f20d62426c84d10d3324407d8c9290b3361c6cd881890a71f5c7354851964a26242d583d4909f20ec41f81ce87972e5c1e5484d815a32fa1b6cb2506ba0d644c5872506d9212e42888530c31211e0ad8bd10a3121060b9817505b920f61c1836b06b905be0b8816f05b916061b4858090732c8c3d584ee905b0a6c6d88dc6904f1a8c50847e3828a0f9a2d7c57300b622aa153cb250b56209a0aac15501610a6e2d7829a848b16bc21a8da1048a36d41588dcb0b1a0a9c1a387d70b2639ac2d68e810b623a543f1857684e716bc139482b8b5e0a9a2c2c5af0b0920a62d78244904f2c9455e839c88f311d423c48258aba13ec30b80c3064d1f9658f85ab0fc9163e06080590a45102e0ab840a8a0b2cac55e88d70a090c667298e6d0856162474a858f1d52164c75f85ad1daa16c43da83190aed208e33f872a8cfb36d424984af0cf92086173847d0aaa184a3cec5690f391bc63788b1e903f2c9c57585bf0a1119e634c87110e0119de5908679176e19da394cd550e52355a40ecb27101625141b2481b8cae2c7a40ccdb31af61252409cf3f07f23d021cdcf571eb20e6c79685c88a8b15145d4851c90130f9c0a4c149163d1ece05180a70bf91e9e3d387b3166d201e2b4870b0df9084610882028ea31d44592406980d20fba3a8c75105b51f063e084fa8d971b2c5944785812a1e122b5c5b30ad520163d287c509f920065278a6d14951fee35085208fef2ca424282fa8feb198433383508b5f37543e08dd2846316bc11887f31a9508c61188d628fe735546ab8b771a851fc653a8b288bcf17a42f347ef963e2af42d581490f5613ea3f6c2590a550bee59484eb05f51fae53888bf114d1fa60b886c48b3f167c27a4531966e1df4561855c8a132c9c2848bd90a611f9e2b6899906c51f9658f8abd0f721ef23f1cea91eb61f8675f8f491daa1ed43ac41b59a6211ac58e8d5f1ac206d46a18460897b12f409a81d48fbf206459347dd96521a8c53b853a8fb7205c593472591e22c9a2c1cb2705b20754407852e8b030dcc59a44358b0616046d38da91b3e364c5bd8d90881f03ec29c42b3886a103a14dc29b056509be1378d628b5f08c46b2440f8e4a16ba15dc7251e710ad615a840f057639723ecc2b51cb11f5e15a8e5685873bac16144f3964e2bbc2798b208f832c7c3e047af878e1eba3b7c09b0edd04be048812e815f)))) (q (q (ReplayFast.packedGroup 6 0x34bc23b8d4308c2136c1b88e5f046608c42be84471af6362421a86a707ae361424985851dba3e3c6c98859092a36f474d8dcd1b8e20ac14d82b50fb239ac2c48347085609cc2bc8da70cae1e4c4c488330d3617f203fc079163a2094220844508762cac1a58b2308862c9c0df847507b611dc2f28b1f0b5610fc21b83f300fe1f2427d81f90ede052433f83f70a4e1c8c1e082251022049425e407f887e10ec03c8b1d104a03ec2208b2b06962c8c22185ed163606fc1ed8437163e0fcc23984670bca16ac59084eb0ac6134c0fc876f09f60fdc1e7867f03fe0f04105879300fe1db20dfc441104a10ec5958b23164e17942f48b1f0b5601e458e834b087e2ca40df82f911aa0b2c363867f164213ec2f888ea837f01e458e834b037e297439d41bf80f22c744128b23037e10ec5958a8b086e10fc58f85ab01f611041a581f90bca17a4594837d08862c9c40b88b10872183439b830c8c1b2c7c2d584fb05b60524465871488732c7c564843887bf369c3bf8da887b72c7c2d58ac90d1213ea0dfc825164617942f48b2906fa2c9c58f8079163a06fc1ed82ef05950f6e03c8b1d06960f6c52e873a87b701e458e88251646110421f8443086e10ec07d8b2b069617a45938b290c1a2c7c2d588150bca0df454583db046e1732177c69f05dd06fe594837d15d606fa1edcb29164e205c58f85ab0ede202416c83db059a0b841ef867506fd0f6e59382d9163e16ac4048b2109f60b6c0a487150cee0f6c376c56d0a6508963bb877d163a16ac40e87e7134626541648639158e1cdc19d8224837f06fc363460d963a2c7c2d587dc89db1f44280443b904a03ec03c8b1d087e10dc2218441163e1f942d587b9157a2c8c38f85e90876179437684ed0e2a1c122edcb1f0f7218342ed81d488572c9c758849d085513b658f8abd0f7213dc27684a507cd1cce4198732908b052428e4039963a155c52e80388edb155c3b6476f87de0fac2f8876e902b2c7c21f8437151609344228a370be220541f74845963a2c7c1268685146e233c1e9417b82f60f52412c839163d208e40183d4902b2ca434c8a2b108d1f9e4c8856d0fce19dc58d80c105b91f7658f8ac90d1213ea39dcb1d0e1615441e244d19a86134230ec0cb0c390da61c2836906b91c762d580f1959203c22c0c58116511c564c8897b06b51b8640b88c68d8b16fc2cf44d184fe1342346c5ed11b919de4c8897b06b905863fe816081c316ac070442b8b2610ac2d685b08c871dfc0e944d186e21b3415040df91a6037a215ce5f1caa10ac73383270bfe3aa4268463d8ffa0e72312c7150e3a07522fcc1390e75134675f84ab1daa3a9426845eb9b4e36c22c0caeb04cd11f6309855308f901fe03f863d0b020e141ae40ef947a13da026c2c901de0752012c0250099030e06186168b8328845138b36810f2ca404381ce87e717c416683f307dd01e603c8b2289c3205c575837d0fb9132e59584cf09c2132a06dc0db0c490e6e5948f3f1e8a0e6a268cebb0f6a3b443ac83411e923ccc7ad8f450aea3d5c18e844b0d1a05f6268817c8b772cac26784e30ac516be26784d3166909962f88ac907cd06fe40a87dc80f310fc21b80790fde16bc2f485e5177609942dd8989164e06fc594847510661a6c58f85ab11a116ee2f88ab907cd16be58f87ab0a7101862b980608633225c44e8318854335ac43482a0848b225c44e82448b2322742dd457f9ad621a437042c5913a0b122bbc89d0aed152644b85c08a77225c2c84347912e0d1a11ec8691ad608f213fc86904fd11764348d6b08b911464348d6b08a10a664348298815b21a405643719ad60dc226ccd6b0afd002e6b5800b1aee363a18ec89d063905f644e817c8957225c74944479ad635d21ebcd6b1ae50c9e44b8e94860b02540fe418f8ae6041203ec70d03e101e603e8b1f08ce2ca403c844f164e0c1446a88d9031d0c1603e8079163e16ac07042399312156430c418f878217aa070c9890bf101e603c843f086e0fac58f87ab0b56052421f843700f20fbc2f884fa81bf211445e407d80fa2c843e4855e810f0df4350853a80fb01f459388d511b2234c5ec8b2b05f210fc21b8443088a110454588eb0be2134c2678b1f0f5616ac11c81f9026a13ec4c4887510662c6c1b180e101f61c8c4378087070a2cd403580df0ab20d5c41282c681c326240a487ab064e038406f818f0cfe155c26c81ce858f0b9c336406b8cfe0524035882281af035c45342399656110421f807d05f223ac58f85ab0f5617c44698bd9086e110c0fc84fb131221d411c832701f6190c4374239891a0e2c58d406b80d6063a0fcc1f9101101f65938549087e10dc5458239164e1524595843f086e110c2228a8b106626241eb8b270a922cac2218445163e1eac03e82c716361b1416e81df0e4614e2163c437087e2c7c2d587ab131217e440482f50886110422286cf16522c6c16385f10e6e0f9c0a282dd09ca075c02d85230ab22382163cb1f0b561eac4c4813509f60b2419385e90bca0df4466407d9312110c21f843708822c9c58f85ab08f611142fc807d060a2c7c3d58b2b16f207140e384cb0be2134c58d88d10716154c46f86c5016a1b540e58105058e14aa182c441163e16ac3d5843f0886262459384c30be223442a9830516360e2c24685ed09dd0c162d587ab1312) (ReplayFast.packedGroup 6 0x2c7a395c1910e561f02247cb2116521a8c3298179891e05e42b0434b9cbe12441a5417981d605e24a5c37506c5250639184c0927f1a74165435f86d60e141af471b86d61032358c5d30c033614398451985b21c6c146451585161ac2156c723107105e628c81790c020752153c989054d0a1e156828686ff14545e6837e8ef31de458f492785ce249a49ec1c502a924ee2d587ab03f124e62f88abd11d5180e59087c90c0524de56482248553117c02482a8926b15bc2f342258b5208922cdc9490b361bba161ced1058524be3ec8e6a924f15a445547798b561eac09a460396421a5c3bc860292470b9c31d85690cd90cce5db833291c3169c47047018d46194c380891703a900b666a802d19a5246e31484c8885f11b42174919838a0b9215bc1c705c90a7e14f82b68b0f2c8c3d585868c3b2c8c3e4841c8bd718742f547b78f6e0b72301c333176e180a48bc7110e262cda2a6c9890a9a1d1a48ac5a90b7214da38ecb1f0f561c720b0c9bd02c1244e0568cbe922302b4230490f9cd62436740844692173ac42e1444185ba09c21adc0b508820d6a155ce4b0555242604c83ce8ce72044339475d9d823b520decd55037a355a155c2ab09221d72483c71f107124165908799039620660e38818860b1dfc1828b2091bb2ba40c3487b976614d240ccb2104460b4a30ecd931642187443d8818913b03c445848298bda20e23b6c0a5013e1d42362c5e50d891cf63b68d548d630bd4358472f83aa0b6429b4585964a1cbc39e432f92f60cba21fc9c9087d0ad62c282b48a7720a415a42b18b0a0ac218ec82905610ab618e82ac853f0c7414f4327864e14ea415c3271d55111e1938ea884df09bc22342318462111a2edcdcd10550f5e6b083d685930b242ed47578eae2c92346c0fb0d19216642c8b2289832274591416191aa0582044c08909811ece05487b2825f022409740af803e02ba423c3a302da116c35d443b877e275a1dac3b5087507de28381f681c30384592421d908e2ca2065c0cb043919ce471867284c31f7c13041b1808604440d8805300f509ce46e827291cf0df447349038ade18d63e486348dbf25dc36f4275964216fc3e482748537372c6e3882b05351d2658d81110e9119e63e28678920328940fa48fd80b60b72216c6170f6610b22e0c5c11ea523e602a8121048d095e12b852a91ef19b431685730ada040247ac2030f330a143cc40f181e22c7a350cb290d421602479c1c5038e1ba2478c16b02d2072a228c45104e5223613d8375111a23065c888788f3305ac4604783846e157a3a6c74d1ea1040e58d8783020513b66de85d2879f2c8457587c9079d080e17b8798807f07ec01f820286ef2b9c276432f86ee0cbc33b479985ba1e6421d46e18dc22ca242cc7c90539144e6d885128233046458d442f885e2162477ceb11d75118e2f8846291cf213c18681ce8f7f262452c87be8f8f0b643e348e1929214d246fc37108d923766bd84508f7f1efc28b43cf8d46123a07ec85f01f90f2658e83c9079e233e0ca8b49032506d60da83d6919b08dc27e48cb965608b409242c58eb20b12463c40d118d10be2178db085530dd4154472194b21efc39048c78b5e118a43dc371000a21ec0e048bd99aa0484669446387de2da41f442198be20e720fbc46309a60de410c81f68bb30ed43cc866f0bb122c63d587230a7122763d5841c8d6b0df426a42eb963e0bac35a855c8a632af459544318a622c7a217c4af1b2510967a88f5306a210c42178424912f369c6d48643841a190a21dc1690875224e11181008e8b08343a2461d9b2636c440c861d0d1521a66c98d31163a36c440c865708660a822bcc2730af2083e6d38da90d16083c10684968d030aec7a443e587d62e5c1f243f18f320fc230ec68106e117fe30e8618895717fc25548259cce1d7240ac5f1098904b609681289027079c0e948099b9620aa3f3cd5f07ad1f765218bdf147d0f1e1e38a468edb126c6ab475d9cfa12aa18cc46106e10a6e3eb829b063111f64c4847c8e9b14747a946759d02164c19385ad1d5216c475f86748e0b0dc46c346c786e21252356ca5f14851a1e34381d28d4f39f42558ea48d2b1eac277468783c2189233ac75d0aed195659186318f92157a2bec7591f1e15f2306cebb0e4d174e6e3829a8b7b0dc46c38d9a8afb3d247ad84570da5117622e82728a9316c43ac86310aed1476217843103a50f664d983d888fb0b9c23e44bd936629d41ec44ad85b218ec0ea82e7179a1ffc29e44458f921ab21edc80314aa0f6a220c78d05b910fe33d86950a4110ee0e285d282731a143d4851d027213221e8c3d105d510de5638ac3166d063e0c782dc885717f45d9834887e7271456f874087b71a1c4f6434b8b7a1522186c7f90e710b560a484c8844b252437741bf8e9a2c6a0c7c05b020a0334291412596562af427b407f859e041203cc56d031d019621f8437088201e458e882508762cac1a58b1f0b562c8c2f48b27037e019417c82cb0cfe10e427d85f10ca901960df84770882110c41280fb08762cac5918079163a0d2c21f843707b601fc09287c900ca1cec385856905a9019658f85ab163a12b40fc8b270c52089403282650c19049603c8b1d104a110421d834b164617b459381bf08ea0f6c21b843f163e16ac3b7881303f20ce47968cbf015a)) (q (ReplayFast.packedGroup 6 0x125c345462195662b4c27c430793120c1a2d2c5a50c411ade430885f0a35158e27987170ac50986174826084af11640328452847f08fc12b42ef93920bba0a5c7bd163d050e0a1814a883f0edc3e34419963a1ea435b4115822a106420f86d48baf13cc56f85d716551d160e786d11269126e6ab8d551b4e36a41ef879309351cc6344851a8d5f053c203429b9e9216d4467428982e20a2435742459b0a136421a82450cfa0a6c6d38da90d161d1439848e38c520b6448a81d4861b271c1864601963e35ec30043eb96421a743e4862906650ea60a283a907d50dfe1bf8b2691c32c7c55e85ab0ab9222e30382e68f8f117c13e86ce8f1b0b2c3e34761852e009223fc28308fd168e14b878c88bb34c422e43c387860b721d6c1cb075a23222bbcb2909d60e943b044ff9d4a3b042d185ad0b6223bc2bb426195be13fa129c56f06cd01be037825304c10586421816091071fd42e0487b8ffe220a418c011001e15cc44586ae8d7705b435d4319909a0c622bfc57f05422c72279c4f316522bb459348058aae1ec4311426f84de355411882331a6234bc5ba8d568b0b1cdc2c2464d811a193209cc13916391fa643d8b248fb70e2c2b687db062d08161028b1a82e705cc41847d38fa62c8a3b6c94116451cce0508926855b0ab459143db95920f6a390c9591635149e46985268dcb254c59142b7856e2caa154c28305511b1648c8b2a8ce32384592459b8b362c92112c22516490a9e1538b248c6324dc5924561920e2c8a1bbca8106ed151e3188b228a07029c3b6430d91aa0c321f9c8d707e513de595850317b613da13cc5471641060613c818086672c8419985608c8308dc372429185221902319c8e30ce10a4e14987e88bf72adc390451587761452268c8d90d89090e4c882428033007400c81c0803f008c00f81c084430c0455e82208963219c72542c59e5a0b121fac80516450b8617083f48633134418c435594fa1cca102c38b11c907f6594840916e21012004c7d1001101461d585fa80772c7452e85570075011e58e8a5d0c6500be023802f03f90116028804503f904b61aa8b2881ff03fc102412989622c7a093c129025a049c1d846338cfe18ca018cb1b0716017c01842c794fa0b1a258c5a5096125c641f85e692df15bc53e8316845f08bc52147f1877e0eac1d287f10af525b65938aeb0b7214221d0c0fb0bda0d82190c321164d08ee1d081ca8303097411d417782ee0604453496396520ef412d87f691df3d6c7a487590f6a23bc76b43199a862c7469784db06310d564e48a7706a91d4e59484eb0ea510a6594842903a50bfe0e9824b05fd1d2e3a5834c92b3088c3c2473f8e7e2c7a103c1570446081a47fc5731149230e2f181548fc7116c3f1477f8f8a1f44146464d8d3e1932081c103165502be3bf80ae845f2f8c52041218242230c117467d9b0a1bdc6d0867c91cf03ec1ac48e59636072c272805b0061233e7ad86d388ae1b4a462c1df0e451f2e45c87ca88a3364c22845c18b823d42449cb1b012e224a422c8cf163920c60e585cf0b1d1f3e4c480268ed715b404c8b1b016a045c3c8434b9c960d2a3a7c5a70cb507060e084db16391b9604c81008dbf2c9c40b88e488ff178c22f845280730a3c01c41218c922314117410389d60c2a01cc03916562c7c08183bf024a235c593410380722cac58f810312b20482081cb1f0f52040c29c44298762096c2044103963e1ea421485ab0cb62c6c1c580fb00722c7c23f8103164d196e4c485570c2d040e58d805f16522cac55e88d70f9e095459084f302ae088c082814d00e6040a214c0fb16522c7c3d48039165611fc2148b2102ae2c9c46b82550cb6159c0a680730e9e1f7c58d805f04460b3c3c28105069e0ec447f856d0132000c18d82d914ba0932214c03916562c7c55e84290f9e2c9a293c8310dbd10a601c89591655108e4c883628713144413141518596239a01cc0390f6217b429c40b3884610a436a406980d20f9a01cc3ab0a2217ec01c847f075614441c4845314be17ec58d805f04c621e41c580b505ee0bd458f87a9119a033405981cb09fa1dac5908151038a1b94422852680731ec42ab898900722c6c1c5896305f22c9c58f85f70b5603ec21688cd9636017c4668246871314441c442e185c22c9a059c0b30a450e26420868d071125ae16e88be92d30d1c2c94229845209a247fc16d09d306b40d5439389d20e4c134451f8e16147a47dc8fb11fe193a4b3cabd069104e609c8b1e92371a1448d496583c20ec24abc7df081104865958abd12ad040e58d810302411f4e3d887d292c71a3429c47cf8f9e2caa4b0cb2902ae1d3a3e9c7230a7109563e98b2a84a70954129429b85620a6a354cb291e820ce4354487b86920b6443d4175879a10220b9c17502e5257e3d484fc8c5f2c84111895c84c70a3c317425584aa098a4aecb2109d607ee0ab81fa881713ac2054707964213ac383495b9b0a1b8c2e947859636043c3c2414d965205342098692917f0e2c45f417382e6072a4acc8d7164d10be6bd8d85085e2c7a338c9cd0ce1255e27c8be509ed1a0e56486830b561eac3a149559636043c3ea49538f5617b429c49519b62176a0b3c16703a5253e1df8a3e921f1f5c487454d8bd21532090c12103a524ee49d8b1e90a32f64428494d9d020c9a3e0c887095e) (q (ReplayFast.packedGroup 6 0x1f9c36b80ac8a33251c48b85188a9f2c74532854e884f1c8c3d8842690d31fdc37b4729833a1b1a2a7c54f0e51215e1f68b7f07d121366cd8950815b02b43f383d70fe6244241ac6bb1a960f5c0e688319a622442415cb2510062b2442880e08dc71364371453b8afe1fdc21a86f70a75111e741844690533a0c41543279d060c9a3ecce811055044e3ec811290471f6473647d78fae044a40dc7d71cd9176e6d985da8ba736cc2e9426f84de3622403c26f1b15002e137800a846308c46c447f78462362a2bfc231001511b62bf846c892b15fc24a47358afe361a235c84d08d508d64268234815b02b423543af94ca0eba36dc0a50db5161639a8584835706ac595426184c22caa3b0c285106119364af8b22813b027432640e981d22c9a30dc9c70c3511862308b248ceb19d458d4733813e1cca2b5c829164502c60b480b0881723642b540c18b72102a038c0c10ec101be038806e861b20ec18647cb906a24d212cc0a104b11f06595820303551e9e2aa887310da1fa21d7c689075e200c56489ec8f3b143c12b474b94ba08ba398c2cd06911b6e31f86850db51ca658e87a90e611c966bd86268dc710d437147179066177a29dc8090a751b8e0da853a8d7702b411a4645876e1aea011c3df00321ca438b40218042008c00e84f315d610a2228cb29074606420a9c8d7164d02c60a980b0847b08f422842c59e5a16542d68645058915162a28b1c8c3f2c6c1c5848081d32524074837e8c37210c39c46018eae229c061c0bd018517d63e4855e8b170ed4337458988b6178c229458180ea0fb229bc05b0209069e3e281a68a570dd4141835c81db0324076424f9506201c12781d489db091c2b6874a88a31f0422844e1964a2c9c1f98b1e892f0a0c16f44819636017c44944738ee622f424b8432875b178c1d6434f80a60d3a230cac9104510be58e863f0f52024c0ea855505fa0f140a48a5f07cd032606488a4881716a43bd89490a6d05d60ba852a8197154c065861687b313cc1bf4397963e156c27d87ad07a109a63928b2a8393120413441b7964a235c32c41af965209743fb41a7839206dc0d781a70e121e9c003437193121f2a18cc2830a22114a150c85710c622a214dc61b0c3d0a2e4038bc30f39099658f87aa84b302a437842559656235c12a41fd85f2235c26141e98eb20a6a0f1cb2500ca143c1ce41d186ea09ec43c41cd9a86136c42f41b58cfa20220d9cb1f1592067a0d5c5d504e106a62338473166906961d1839683470c6424a419f8bea2c7a0c8cb2904b610440fe41138b12162c2e38e6a801f003c58d40cf917601ea007cb23001e17b441c8b1e80cf35ec33e400f997e02b40da842f00ce033c6988067197e02b40da8b23085e2c74594800f194e0a8466a8cd30cd622f458f877302261f243518190819f350c0678b1f16461f245948903098217942708b2683232ca426085e90bca0df42c08b26801f02d465f80ad036a019c594800f15062c8c4198191106624d45928b291506021c5934191964223941118da71b52206c58f879303a20b9c47b8b26810f20cc5948817061a021a0bcc4d102a1003e58f8cbf015a06d4591842f00be0e2c6988b1d00ce1eac0bc838b001e02d414884ed05ba0a2c1b080d5119905e665382a119aa334c3b988bd0cd6044c3e4865d02d62c8c59486a30f921eac53b861d0bd217941be817915d62c9a0b5c1e303d20402089cb210e2e2392067cb1f1a622c740da846111ca126c1b8406783222c846de85d3164635ec58f8d930226033c0338d31163a244c0da842f11ca36146d3887d09360f7c3718d9b039a0dc42308d4302d6068c2768a7d197e1eac0cf840f194e0d3c080840b04b20b3a0cfcd310afe21a445e8496833b21342304191963e2c8c3e487ab09f9005e00b8534822732fc05681b5085e34c406781a51a8611841b88b1d163e126c47281131645033e42681b5164610bc69880cf1a8611841b88b1f163a126c47281138f561f2427e40178a1e0992007c00f002e13b2067c1b5019e36f430085d281ef20cc49140d3906618ea067c1b5085e34c465f88cf036a36f42e98d7b1b0a1b8c1118b1d14fa019c05a819d01ee06a41a680cf01a6067c0c840f7844636f42e98d7b1b0a1b8c33a80b50ada102c3ef88ef070a0e3c1118157038a071c275810f022603dc06781ab036606b412c807100e605cc1ec81f7118d23be1a78573062d06760808107033a034c0678190919f329c2bf8b23163e33543b988bd19a619ac38b88e50f921eac27e440b844602d4205857303521f6c17d440b869a044408783b1081519d602f838b037d195e3eb858d1cd60d1c33a406780ce0e945944067963e29dc65f80ad036a10bc58d88cf0022019c6988b1d0cae0e941df86e1164d195e59088e51b4e36a432b849b03a21e4c1b884611a86139441984dd0ada0e2c4918b2691cb364c6bd8dbd12b517ae2f585d2919f0ecc27689130369218641c8b1e89db218427648138ee622f4409843290c31754300485f9a961f9a413cdbd10111b8e0f481d11b26369c371442f885e36f42e94115963604543c844d7938a135a38dc3790e351ace2ab86b2904b367c6da47c79cbe124441246238b56188a3deca77104d16963d585a481930324457462983aa18a42dc877488831104595408795d61344043471790fa) (ReplayFast.packedGroup 6 0x2c945938b1d0f522974243848905f601cc20987df059e00ec0238557078a1b9c58d80b5044625c416583150762000c029801b05b2091c04c86ec862b07842c5402f8f522c6c1118b2711ae0c5455084ed005e014c4b2402f957a2c9c46b87a902ae13ac58d822309da15cc02983b112aa15b4284858b0ec61a14017414d965212140a646459642151a05ec2e7095a02f4336439194fa0e422ccc8c110ed16463b4876706fd162e41982e706810eee1a38594835f2ca41dd81ae89f3244465f44cd9c961bc20f4ce9b03d102161018084877b2c9c415418996422bac0c4888a82d3162c590403f80be2c841118b29007e02be5908157103100fe4b18b21165201140ab84eb090a05a40e2803e808b2ca41de81af039500be590802f008a02ba257c645052a0a5c3e040fd96562c9428883ab052e080c07e42eb906613e456e8ad3126224cc17588ad0df222ba1ebcb211b2212bc42642c5868e3e3c38e8eb1058902de3d589710dea02da097c5e5025d0d0653e866c864f220c331832685373cb47c78ea71d823b543da87590b223ccc1a085991da1020e2488e5f10a625347a083391e5a3e3c72987c701060f5c24e8eb1058905ee2a9829a82ef229c0bb817a87c72af43bc43c989563a92057c0af07c502161d18b1d02da055c2ea84cd075a02141e4426f801610d46bd826e8e3b392c72f8491121d1bc672987c68aa335ec4ad408181020d2a026c2df06c615444c8804c8dbb156430b4669905a09fc32bc8bd0c9a083a02ec55900b90e664de839881071f6404188288c9b33543358cd286e326241b885fe83d3044c2e0834703d1190e53e87dc8c5f0b9c44081d48c471ea405080a9123516be2d788568b83397c49785c08c37190c2ae429b8cd60a6a255ce551cce12aa12ccda904b2369a30ccb2505b213a22e3cb2909f20e8c27980728b83124448645999d623aea27ac5b30b3213d2033c7f700ce209a2d2c6c70ee609fa2a4c7b51f1e15221adc37510ce0d6a042c0850359045623b83b70229001e3d287c30eee001a05bc0b70f4513a62d088d90ddd04560b6811486330e94420847708b20c6201fc03f09d10dc61b887f90e450f4e3c7868507a514165958adf0a09163e46f88a8863f0a5c2d1858f0ab20c7c30c459f9a9621ca0c4cb2115d606222c5c64906650bfe6c982fe8a7f2ca440b8a750a7e04c4133455b8522080a2a1c8690a76202432b4501876a224c0e544ff8dea157a273cb2b076e14442204051851e144402844e38e3a1de43c644dd964a262428788510d7911be04c84dc850b2c9446b828488d7187c2c5445182a20b2c2cf444d81f614e20a6c14d085110066bd867c85bf252c16f438f9b26366c20085da8453139c1c78228860324bc1804023905a008c45444239ca6101216fc4230c3103f649c855c818f03f416f40bd818e02f41e2444791aa186a17fc70505fd10ee38288de8863260c218442791ce14e2202c823011509ae4c4826a880335ec36343d79d3a13fa1c6ca6b14a2290a04bce530f6a208c04b434f94ea1d921a6c6650b490c3e45e820e812b19fc04e401d96360254087834c8037007400d8b1b059e02d41a741fb94be0c3a047cb21044607ea046c08d011e109a1a2c153155d0c9e3fa87710cd21702180c90d0dba111a17fcd9b115107a675f85951daa16b43da81e885a72ca423a8450850b259c5924281963a297439d426b8f56188a132c7fb039d08865398ae70a01084659084e3042108562e788468427084c3fc8b24842720bc593881111da27442a1420d963a1ea4049420793220d72100c991073906865948401173210120cdc4950d8e1dcc39e4163950622120a7c2831295045622f8318820f2534041832681bb01840e68d30818b136c48886c68137350c41a40979daa3afc045c90d088e020e2e38e6681031254443406d96360e2c3a440638122026c3e9406188d61f9c1eb87f3033900ae47986e9050a0b7414085ef10ce03f4015850d0a0e0d1458f8b291636224c0418097164a1e4408a83a5018a0c04594862f09d6081c244846f0342066c36a808102061d7c110872a805700ac479828505ba1ba441b8283050217bc4338b29164603f41a285df14fa290c3ee8b1b01060c0404b8a5f077e13ac0428061077e27440b1815d098a21c410c406181161284106402b8dd220dc479827b05060a1416e82810bde219c59480fd068a177c53e8a430fba2c6c04b8a5f077e13ac0428859053a08dc100802b020e06fc169806d0ae601840ac814f00c61bfc1678b2705fe0854002866d099e084c06e86f0841b2a7413282370f921e54100802b0aba083417f426589fa0992086c10b05fd022e47982830dd20a042f78867165213ac59180fd106e177c53e87dd050a0b741a28b1f14862c6c04188ab0ade0234180809714be0efc262843b0be2276c4ec844d071a043411b87c90f2a0804083855d011608340a48241059d043658f86fb04d619343ad810d0ab522ae1df8b1f03b608b40e784c5023617c404587aa915335ec58f882d0ba612bc6c986c68e572c74232872a81fb219c59484eb11e60a1416e83cb163e1ba4479828505ba076c141827b106e2c6c0418b2506022c9c0a98abd14fa177c521822d01fa0222433c6e9050629d40ed86b5050609ec53a8837045e219c4548817164d22a62b788aa90e7))))) (q (q (q (ReplayFast.packedGroup 6 0x13f415685e5137e1e7c37583c682f70d340bd81d488af05bc3674451964a25242d383d4886b0a3c36744078ada0e2c076408b9036022a14dc34b05350e462ab861484533cb479f8ea504510c1e41d8306815b02b46c28ca71b3620b42e9825907210f4e118819084533aec3c3875d0451047608e88f903a5047658d811d0fa90ed646b8b26807729743e5837d00750bc66a183b48337350c58e8d31033a066a16bc57305e1041e4a6810705ae1b621e2c8330c85066e36386cd03350efe59486e112060df21dec6650e9d0dde4d18376876b2c7469784db0e510e9e2558ea487470b9c43d81d4847b22f411e419b994e1b1c32f84950336029c2194391886612521c2c3390f1101ce2b7807281bb08d406e435b900e1bda190c92f064108a63da88890b2a1c9c2d68f330b6e3d147ae822886ab250c31c4039807220b2180cea5035b2ca419c8f2d1e8206b4759849d0b2a1d7418042c5858a01821a9cf6308ad08862c982208577112c15d429191121c9c14842bb81fa0aea135cf5b1d7603f4393829f1e6609aa1a1c24310410c86248894c844316b401585b10c8e08820dacf2d03690c7e3e688dc86372cac5698254862b164c32383018b5a1ed4117cf2d16523d0419c822e80372c9c592801b01bd0bee53e80f6821b1194086406d963602d4036426b8d5209aa175c67f0a350b1636b885e8453049c11442bb81de0a7a0d8ceb1035b06b475d85ad036216c43da857c85233d6c79980fd0d520a7c135c44b01dd06d679981b484cb1c74122c5930c8e16b42a4422984520a7a110c1270f6a088414f422f83ba15f2114c45701dd08862a580ee836b3cb40da86ab08ae03bc14f8353042316dc0ee83391e7d082679981b48407397c248858c83f703e427d41eb8b923d620f4c2bb1e9507763ac85b4836b1d647a541b19d823b5a0d6cebf0b2d06462bf84348017002c21a418d89b210d20becf8d0ae1059e7c68574828f3e340be41279f1e15c207ecf8f0ae903be7c7817c81a30df413240cd9286146205bc0a90db502761e98b1e811f13a4592408588b607ea03ac091013901ce2f4820880a7188c58f40518bea2c8a01cc01d08d900ae18085c0803b018439a401b80562cac593801b07e62c9200dc0511636088c05a8b2902ae006c00e806d0c3e1c84242867505220ec41d38407032207740b3401d80562cac5938b2511ae2af409285ab0e3e17ec05b82eb0b3a232a00dcb1d00e6006c01c8b24803701cc028802b164a2ca423b83a3163a1ea40ab8b1b044602d45958b2704aa235c55e812509e6159c077848b0b8e28dc4b087df08260b3c00e83b10006006c0298099020a15b418d824d05b100764aa801d0ada23fa039c34316390146593802b16421b04592403b94ea15ea01ac7ad14b2145a017c9a30fa20882015c6451636088c05a802f0f0a017c1c582470c3e00ac01a846b0ab6014414885d914ea21dc28080cd01a208fc16781ad028e20cc01d4035906600d201dc74b0d5a063201ac02f164a2c7401c874b005500be592802b005e20cc288834f045e13fc593830d0e46205c53a883312e219b44528865006a1142017c645005e36f41de83b5164e00ac40b8a75092220cc72f8b2507e63e3c58d8223197e1aec05a849d06b6392c3d585ab0f7e00ec59583ab08b614440398b2b164e2c943df89890b560144419851109fe0eac22d816d0f5629d440b830d0cda0c5c45c88b313460f4407e845300ca143c26e893905f2080c2f9831f087e1c8a039c4af165100ee27f8f631d3625c43ed866d114a255445988b91176268c0d883d1084a00ec593830d14ea29742ab857b13920df43918035025d00ee69880ad0fee00ec1d280730aba297c5228b27077e0df449c812f08de080a039c7ab099205242d5855d0be235ec76e8f2d12760fb403a83b11d623cfc122403b9cbe124435d8d31015a3e3c24e8edd1e5a3cfc0438eb10a8500d63b5826a805f2c9c015881714ea20cc592830d163a011c2d5898909fe1c8c4028971114a1dac228402b9636191411180b516520e94275802b00da1e140a6402b8c8a2ca427583bd074a055c3058b1b164a2c9c01d81f7131200bc286802b094212ec3f780b7006a0e9423281b707cd00d65938abd11ae1efc3d5883302ae13ac11188e10ef200d43aa855e806b084404781ff01321e4c105878b025e11f459a822d149e07ac190874080570ef43228b29007600bc2868eb10a223d8c5c88dbd0922397c19c8f41197e1aec58d8b27164a127476e8f2d1f1e35ec118802b0a220e42015cd31015a19f46c286e3101216340158d9b0a8e364a015c07316523e3c6de83b503ee13ac1d281570c160ce47a080b51dba3cb41ba802b06c20e1401a882d03d101ce7258853129a164c2d685b10da63d6c7a487590f6a3b5475f871d1d3500be01d86451652055c27583a5163602d45928085005e01cc0428833018f15842ef40859636191401d83bd076a031c7258dbd0922397c59483a5197e1aec2bf8b27164a127476e83151af63a6c7b18231086a0c742c6808516520e943228b1b00760c5418940859a620b1405681b480e7168c23b884712c201cc14a8084805f07dc4198b29074a2c6c05a8a5d090e122417d8229024e1f7c0178354862b168c42382950f81031e05a8799018d00ee41986451652055c27583a51636) (ReplayFast.packedGroup 6 0x8a40b88f62809f0dc45918b27078e021c0e281c70cde2c9458f814d16521b9458d838b0f5616ac4c4841d00ba08dc2ea88bf09ca016c17c82470f66013a02ecb1f0b5626243d585ff07660bd449c877900ba04a20a6c371010e0f1c0e38b23164e07143378b25163e0e941eb838f090a0dc404383c7038a071c5918b270cde2c7c58d86e5164a0e941eb8eb1071e3d8c45f84bf09ca17540b58d931d3632fc76e83391b7a392c11a8d7b07a60c745bc8f410062350c06e835b104e36143eb8d9b068e0874472849b060d013e58f854d0f56262420e817b0c8210fc097815080632c6c111803111e2013c0a643d785ea145449c84dc82d72c6c1c581c7038a19bc3d587c90c3a197434688fd02d50f1e2a38b20871f11d42c44377963e15343d585ab1312200c0658ac909c50dc65928b271656235c58f8b230f56049438f84ee869f155c3dc8a5d016d09fe653819d04fe0f1c698432d9a6232fc6538d43033608f42bc422d96562c9455e85ab0a9a095446b84f70dde08b438f89250b390ba65958b250c6616ac55e89890f961eac40b850511ae273c174839d0dde1c8c196812f1096216c48f8334865b18cc3e78744817f02fc46184e4810f2c7c0438b25164e2cac55e856109ed0c3e6c98d9b12a2126c1c740ad9b26329c69880611b0a366c5908b1d105a17ac056829901460c3a193cca700c236146cd89510bb6195c24a423d997e2c6c00c823c8073329c01c4307994e19a42c740398072105c2c740f5803a366a02fc3ab12fe1eac59285ab0bee137c46985ff163a17f43f4845b01ea143c0fc405d813e029c448404796360e2c07d8b2513121204235822300be1a34437824705ea0b7421688f100b9009e58e85570f5626242a68027008d0ac65948a77091d039607287da84f3221c2d6829a843b392c5928e9b105612742118f2d048907f6443849b04e507ee59283a509d609dc39840398b1e136c24d8d31007103e60e786d10bcd021e0438b1f164603e45928abd0ef103e65938087163e2c8c07c814083c7158438b414190661eac59280b10b56262445c80c30681040e59085b90ef609e2058cb2513120a12043cb2301f22c7c59380871722144441987cb14fa1a6c2a385df129e2c8408d8b29020602c459241038f56040c59285f10b56262430c81fb0691046e41985df069e271c15640b1874a040c2f88778810f20cc5918b27163e02c40438b29164a10fc18687231071021e59380f901622ca440b8a830e662c8c1bb811b164a087476e8b1f1056153474d83ab03c63ac40438b1f16462c9c08d80f901620502043c129014e10cc345808683232bac35187c90c51021e653823501ba1fdc0c88d43165232fc5418f3f1e5a153424e85ab0f56124472f8e4b0f7e021c6c9835b1af60ac46c2858d1b360d1c2c985ad03462544289871d099a191c75287b51d76222439385b71e661aac7a282bb03d63d5c1608327084a170c32d801908ba0d2a094cb2505b226242d585fd03aa0be449c887481632c8c58f811b164a0eac59380b10252180a058c11b164e03e41838b23163e046c592854d131216ac1d58b270f562c843e481fd1642046c07c8b2301622c9a0fec1e30aa60dc40fe8616860f2c944c48b1f0b560eac2758277059a1ecc3a888b90ad229f433641fd8d3a1c0a0f1cb2505b2078c16581fd07d617c443a4265902e2c942a689890b561eac53a843f061a19b418b82cb02a21c8c013860f10b6247c29a4179887e05e210ec5ed0a4d0506594881709fe2c942a6898907561eac53a87bf010e19b418b8b1b164222d445b82e713460f442d584c90aba052449c843702820bdc17a86610dba05ca094c4eb059a1de2058cb2509a22c7c2a689890b5620ac1d587ab008e116c42380b1052e0b7426185f109ba04a43b782e708fa105451a84ad018619b208dcb27163e2c8c07c82351ec620cc75883c5062629f434d85df1e5a34c44a780610fee2c940c880df1dba046c1a789c70559046e592849d131216ac74d87ab16523d0408d82f903c613ac16688d083c72c942d589890f662c8430183eb09a21fa43fc874482370ce42488e5f1c96100413882b11af616346c2834707ae099207ccb1f164a262459187ab0a9a078c5918b1f01f22c9459387ab07e62ca41d284ef043a144422d828f08ea046c229421d8ac21c5a0f1cb1d0aae009c023411b82de1a3207ccb25163e2c8c2a687ab13120c1c58f846d16462c942a68b2701f20c3408d851108de0244458411b8f562c9c1868b1b071626242d58477090a116c1d5828f14ee20ac156869f089a13f4372842703be2724290886f046e0bdc17a82dd02de08740a482050b1201c428e848703c503e658f8b250f7e11b45918b270f5626242d58b2909d60e9426285f10882144408d8b1f164a2c8c2a687ab0b56236427d80f914fa135208dc39d0dde1fe42ae84fb11a216142a987230c2e046c333832d09a90c1e58e8557004e011e58e8557008e297418381ce8913011c0a844878be20fb2242c7ab0a9a11bc2f2853888ef13ac1d282cd08831eac4c485ab04ee0e743fc855d0ef213ec46885850aa603ec391842d1636077c1c58537088111be53a86b488db2c842a3441799aa334c3b986650e790f6e50c83da878f1acc2194399873229543d5834d0bd225c441f87dd0de6105a1a6c7ab1072)) (q (ReplayFast.packedGroup 6 0x9c016801d0a22046a00ec02d164600745938b1f0f562cac3e5810709de0ca42f28260805b00c45918027010e36f400e8259014a028458f87ab0922397c7258ca7046a00e425d85111af63d8c1e988330dca0c7476e858d0626195408f833f1a62003c65f8d93149e296427e80611ca613343b887d100ce399c4298829129a013c3bc81ad15863a9c0168080809f3cb47a08e9d1d4a06c201dc9a3063d00e60188b271646007458f87cb165620cc2fd8561001200ec27b83f5100220445598471064a265419a40278062124472f808700a200e46de8e4b046a35ec1e9831d0b1a007458f8b230f5601640138d3100c2019c429894d001e13347298e671052013c26b8b270f961b9476e84bd1e5a3d8c0508b2500be12740bc85951b2616b4196829a80bf2c8c58f804f003a10fc0188833164e1eac5928265061a1bd4391841c80b300c4593804f00a2021c01c81c5003a2c7c59187ab041a2c6c1d58197164a16ac3bc893905ea0b740b784e5106610fc132830d0ae61c8c11c8522809f00e40438b1f00622c8c593801d00b23d042488e5f1b7a392c11a8d7b07a60c742c680a501421eac37280271dba34c400780611ca613340338e6710a620a44a68771164a3a6c415849d1d4a3cb42ca875d0b5a1ed402740598f96084c01dc7ab09de17943254039965600745918b1f164a2af43bc40278aae297405b401d964e2c8c0188b1f003a0ba408e8e9b0062124472f8087003a2c8c58f8b2705d236f472582351af60f4c18e858d068e08c44158f2d164a127401384d701be3b7401c85e5007634c400780611ca6133433e882701163a942ca875d0b5a1ed4041403980722c945938b230062009c06f8edd003a135c7b18e9b0922397c0438b1f05d236f472582351af60f4c18e858d068e08c441585f71a62003c0308e53099a19f4413808b1d6208a201ccb25164e2c8c018802701be3b7400e8817150620cc39984d71ec63a6c2488e5f010e014458f82e91b7a392c65382351af60f4c18e858d068e08c44158f2d093a32fc3e583a50252029c042819108661a2c0488d93104a00ec4048d31001e1c7424a84cd0b2a09e2013c051010e00745918b1f00622c9c17481c5164a16ac4c48b1b1506205c3d5819700be009c2a985690e6617fc3e786170fb603ec36880d90cd60d64082869f0dfe016416e4027804e3cfc5938b1f10563cb4592849d1d3600c42488e5f010e014400e8b2305d236f47258ca7046a35ec1e9831d0b1a0d1c1d58129014e06446c982310d162094404871d0b2a017c76e85ad086600e465f87cb010a02444e480951a62003c24a84cd110e3a941a5875d0b8a1ed439388891e66084435582bb0736242c1604085861a0544391840a804f014458f801d164600c459382e9164a021c0cb8339010a211c0134085964e2c7c4158f2d164a127474d80310922397c028801d16460ba46de8e4b194e08d46bd83d3063a16341a383ab0252029c0c88d9304621a2c41288090e3a165402f8edd0b5a10cc65f80dd0346239444384cd06963a942e2875d05860774042405f964e2c7c00e8b230062017c1744085810e2c7c0188b23164e0074174882b075600e45928f2d093a3a6c76e87271e6607a435582bb1eae172c1608eb10b85020e5928b271646037c76e8b1f1ec620ac24e81b50e4e3ac475d4039964a16ac4c4882b0f56129c058873f036e027c0518149085e116c1f3401d96462c7c0b5814d010e32fc58d8b1f00622c9c3728edd165229f41d284911cbe36f47258ca7046a35ec1e9831d0b1a08c45928e9b105605041a380391ec6020c24f8655062602140858d31001e11cc030801d0532394c266867d061e022c180408380723d8c58f814d02822c9c4158031010e1b9476e84911cbe36f472582351af60f4c18e858d0626020a0b5c0271649020e59482351a62003c0308067010500e65948b27163e20ac19c8f2d0062124472f808700a205346de8e4b046a35ec1e9831d0b1a3a6c1a38b251312050465f86e51dba20cc34d8387046207140e38f410a2208546a180dd04fe361433e8039104e133438e8ea50b2a1d742d687b50b6222247ad82bb0d523ccc3938eb11d7505065938b230062050458f414d963e2c8c593822c80bf17b402f40519642014208fc51107310476288811a820f19ec16840cb8ac21c5a03bc50f08c5013e2d888891d6209aa023cea51d76191c1618290808b32fc0cd8d431a622c74653832d0c9a07f2018cb25163e00c40138b2280630dc404380471b7a392c11a804f1af60f4c18e81c5038e12a425984b709762c9c5928b1f164615343d585ab13120ddc28685070a2219bc7b1865510c21b9420784fd1b26179458d8edd046e11bc1c58b290aee0e8403b866f035e00c402240779a8603741ad88090fae3a6c1a3805d0a2a08fc287811d0196196c196800f1ca6108c155830080bb2ca458d838b038a071c2ea820500b6091c080807703ca1a4c206811f0761013e32a8b20808f0dc45938b25163e2c8c2a687ab0b5626240438e4b194e08d46de83c7038e07146bd83770cde08c41e9831d029a2ca41f9830d0dca05ac76e8b1b197e364c1c58e9b009e03ec2f2868d0e4621bc1be82dd012a10fc3d98eb100b634c40078047086604140308e531a86066c216867d104e208c04581fd0ab21f5c08382ab0a46) (q (ReplayFast.packedGroup 6 0x2c743448742807329f43ee40318062017c59483a5007e2c94590802d0446257404c812f0e0e16ac3d584eb14fa00e426285f1013a052c1e080730596073c40880450a221594171838d14b605741ce852d128e25144a482d90efe18fc064861101b6268c1248184808b2c845948b2500be00b4111870712ba0264097803100721eac2d583a509d613142f8809d003a09c447a804f164900e62d587ab157a1d0c33f83c100e6073c1094031803a2c74594803f164a037c0168b2100be35ec11a8d3100c21fdc37b81151ec63cb476e8eb11cbe12746c98e9b03c632fc6de80ad064e14ec089802700560c52016c03f1cbe2c9424e8d9316423a6c02f8f41165200746538d4301ba2c7c137835b0f5616ac06f8edd005a011c41388f31b7a35ec15a8203197e36141a380390056165402c805d163e20ac02f803f163e00b40238b21164a037c00e88f300b2127474d8ca701ba350c1ad826f104e0ad410183471cbe36f465f8d7b1b0a00e40158595038a3b746c98f4116523cb419c83a508ca16b475885b10c8e09143da8f6311123d6c15d86a91e661c9c75d8ea50956011426d804d0be224e408582f502de0b742728257004a092c018404d9642017c0238dbd007e2c7c6bd8d93003a397c6a18cbf01ba361401c8e9b165200b459280df1d62127476e8f2d1e820ce41ad826f104e0ad41018347005616542d685b111e6016432387b511123d6c15d86a91e661c9c75d8ea50956011426d82451ec616ac3d584fb02961b2402682f911aa1c8c16f404d9652017c1d2801d08ca1eac59285ab164213ec0a48241029604d42ae88f30106000417a87230099020e00e846500be2ca41d28b211af636f447981c7038a2c9465385d509ca16242f1802500ca00c435e810b09461c5202ecb1d1a5e0bc421c8f2d067216b42d88eb10c8e1ed44448f5b05761aa479987271d763a94255823d110e0a04107405994fa2c9406f85ab0f56007446b8abd097e15841f1844d08061c543a0856d0dde140c46889210c01011e023802d164a2c7c2d587ab00be2ca459084eb074a0b3409a804f93120a040fd4047805a00fc59280df1dba2c7c2d587ab01ba350c24e805f16522c842758e9b1e82007402e8f2d06720e9413b82cd008e136c0278b25008e1f9410987d2809f0f2c2dd84c51d620bdc17a8d7b0aba134c6de8cbf01063d8c14180bf02de11fc1b4893d009e06a4273832f043e082c07f8288808f2ca402e803f164a037c76e8e9b163e1274016805f16420e9402382770ac201643a040479a8634c40ce8b2906723cb458f80dd06b609bc72f8b211b263d047588d7b1b0a366c18782b504060d1c2c985ad0b6236f402285eb095600ac02340839b2636146cd835b1cbe2c8411a853b10120c1c1018027044101765928161163e1a0c156402d810e3a6c01f80dd046a017c59280df1b7a14ec6a18203068e2c7c65f85111ec63b7472f8b29003a01741d28465005a2c9428885ab0942235c41c85610abe031c3f785e90bca1d0442183e70c96143c32c898d01062af4296402d9af6361401c83130059021e02f851106262c72042c5ab0f56058444e408385b21dfc48e89210fd500b606e8d4306b6202474d802b1b262c8459281ad1af600b202ec1610d0622c2027c01d08b22ca402f83b7164a16ac59084eb0a521af43b783f7082207fc3a1868505b2000c30d403f9642020c58f803f163a0e2c3d8804f0dca007413d805f165213ac2af844d084e08dc1ae82f503920dcc02e404f81062ca45908b2500be0e9413b84eb163e0b3401f801d071609ec027867701f6021a027cb250b562c743d8804f0a52296c528877f0b99020e01f838b003a09ec02f8b29164213ac592850d1722141c58f83a50302020c04385e901f60e84197808500ba2052042cb25163e16ac58e87b102960b2c5928b1f0b562c743d88529009e296c528877f09f9020e59285ab163a1ec400e88d70d2a158455e834501f60fd456e8ad3065e1bbc1aa804e807f017c00e80830f3200fa041c05f165202541d2833901062c7c796838b01ba350c1ad8b25093a3a6c7a082351b7a021429d8809197e3d8c3728edd1d62024400e846504f62c9446b86950fde03ec346832f094a19641f340919af6361401c8113068e02441224095964a2c7c56485ab0f560e2c00e827b00be020c042856b02c2190c424834d0abe11345298a4d10de1dfc37740858f56007413d805f1652107c0b7868d09dd020e02f801d01061e6401f4083810603746a1835b00be2c9424e8e9b046a14446de8f63101214ec65f80851e5a2c7c6bd8d850072044c06f83471dba02442ca85ad045e1ed47588646812303746a1835b1012364c59084051caa0c4c022405d96520e94275878300b9022e592814b05961bba043c839163d00e66c98d9b00722c82042cb25163e1eac2d58161107203c4391408380be2c9400e84a111ae12d4041805f164a2ae446b84b9003a09ec1c58b1f0b5620e41d082010d061ff44584083963e1fbc23287ab157a0f9c22686bd04f60e2c19740819aaa355c0de81c280bf2c7c5938b2b164a235c2b0812480b32c9455e85ab11ae007415386ef10ba215448e8921066901463108b2a809f2c942d5824d0e760b6a01cc0ad09b60c1a018cd931642225c0e985a5110d00b602283c8804f397c190401d963e) (ReplayFast.packedGroup 6 0x229451c83c10d4210fc59080390e2a24e405b80c30296075458e845102da1e7204fc0d10756161c00e8b1b164a002c07d8283164e0004473835d10820bd417b82570a1e0a8c22388c502e500e60ef87ab1636034400e82f505ee23d40b98b1d0ab20baa005cb230f5614e2001cb27164a12746538d43001608d406e8869005a36f440480451d362c740008cbf1a62000c2e083bb0b0e3b742d680d107e60eac6c98b211e7e144400e828306a216c401c80a90cbe00cc0b78eb104ae191c12587b51026222413980c702f100e659380d107562c842888128806703441d5851112721de2016cb23026a0074068827d164e00040c58511164a16ac1d58b1b0716064407d868d0bca17a4197886f05ea0bdc0168a7702de054c01c854706fa095c01981df028a2c8428785d5075a1c8c10c873902b2158c0af402d826a062c0688511003a09f40c8868d05ea0eac5928b1b071603ec437832f08b216ac3d58b27163a1cb4590802d014a027c33880170a1e095c02b896b00b60ef4082402d805a062c09a80d1164a144400e8b1b071609f40c880fb06ba21bc19780d107562c942d587ab164e007410682a50f6617f4217873b10d608620c8c7ab09dd00b600e80d104fa04d42888001089e00b43d584ee805b1a3417c8b1b071600b2039c88900e5062e2f6886082a70074068827d117e25ac0b78032826b2cac0008b2707e62c9204ecb1b026a2c94591809c826b028405a8b27042620cc34d8a7d0a222c94142813502a62af416c8bc9052e08941b6856d01ed062658e85550831061651b852483032b54480417f963a14440fd817d94ba044a06fc50b08f60e4a062cd43018902865938b23164a037a039c0730d1e02820bcc073014302840bc40af96523d0419c85b11af6017407680af050d05ee1618eb11d7505e607782868243048420d417794ee075c16b86c2825f2c940b08ac90c322c945908a7d10062b243d780890ade22cc17386fd11c6181c097813f15d22b644c3832482cb2c9c575881714fa229419a81650ade060c2df837d0f7905ae07581a7086d059e697819c82bb089407b41578ada2664295414d9652104c3574141964a2a0c3518aeb102e0f3c199818902061ccc3bb877d066a18a42568995134624ac50e843707fa0d2209acb2502a62af411282e7124619b42b4856f050a18640e788e9048504be59285a912920f52093cb1b03aa18bc002857300fd042e2218408818b2c7469780c48047364c5908d43163a34bc08589110045047e30480c0804f22840134113963a1554385863702262c7208ec9b307b5044e2aa851e80ef14d403b86ee8217026c6a18b1d1a5e136c48885bc81ff397c01186a501fd041e5958b2700022714282401f80021a8c53b8b27005e240c3e48653003e0942027ce5f125e013a016cb250b5603ec3918677005903fe24886a6818f031c34740fd83721a1a078c3851e59002e078800a81eb201c00540f1812a201a048c091100d03b621d88a881af1e040fa40d1963e2c8c00080d10bd2179453a86b481a32c8c3d58538812f20b404b401f964a1344000837d15d616ac3d5801d04ce1ae41d284150276062c31482d902fe111c068814910ae17c400f83d48187030c06b40db800205842278722803f15743bb801e809f124402740d98a7e03b2001cd43033a037417f865f1a86329c0ce80dd1b2617ac17f800301e9032653a80c8802f2c9416d82d9002d03262b68407103e0f02063c60d017f397c1d340859e5a021205bc80d02ed0216104821100ba0a7c0778063010a0ce479f868e815f03bc21187e100c502b61d282cc8003000458d40a19eae020a00acd7b0cf90046008801507e102761f18b1e812b08d416280dc8123026c35d859e811b3d740b340879eba03f2042cf5d06a5020e7ae844a80e73d6c07e40639eb60d4a02fcf351e8901767b1812680b33d8c0be404f929a164a026c94d0b29011e3828492808b0ad4101403f8dc6080a01cc5e3083d00c6469886e805b2c94564863c80573d0479a8f451eba1aa415d4027913e1bea00fcb1f0b56263421840018a8e0002001c01f08e500065918b27163e2c9404280270002017c28883128003017c590803f005a00c459480af038a007459280df0dd20e94013802b06723cb476e82351af608c46de87ab093a3a6c7a08eb1000234bc03086f70a76209c1018347000624e418c8f63048a17044728da90e6e0c0a001ce9b007e2c8402f80311b7a329c11a8b25005a07140008d2f00c214ec6bd82310dee209c10183471b2636146cd801d16523ac419c80af0dd23b742d587ab0446055c24e84eb1e82157409a814b060a011402f8b29074a13ac592801d12c20c641d883630006262c01c82c8808b3d8c12285c111ca008c43e8473053232fa01cc08d0595000602f8b29074a02bc00e86e90b561eac5908157120a23d4000893906c6052c27d898b0e461b243a3402b964a037c2d587ab0976235c55e84bf0abe0f8c3f2806306c61bd41e0898b0a061d5c1a0402780be2ca4796802d0062007401f8b2501be3b7411a8d7b046236f472f849d1d362c74698800f022a01847b18eb10dee14ec4138203004e00ac2c986470b5a1ed40f1822e80632c942d587ab00622b24022805f16522c840168223164a257404c812f006216ac3d5801d022a03c41e08038808b)))) (q (q (ReplayFast.packedGroup 6 0x2c8c01a800b000202d40b782f705ea036c1128ac3086e116c3e280550ae61bf419d8719027e211439781450b66173c0bb81ca80ab0eac2f880db05ea05bc000803305ba17540a288c900aa158c0f681f3080e06fa079c833164e037c592869b05b229f4000866d0c5a02242b9803301e60b7406d83c303be0714112815100aa16cc1ec40f3902e2c940008041052a11242eb80c3127204b430c815081e32c8c0178b2510661a6c01a8a7d01ee0754256899507ea0e0206fcb2316421f240a040cb867201ca049cb2501261e845934093964e024c05dcb250a6208941738a7d10661a6c04486191195024e59285311646095418d807114fa20cc01a80bb07ea0c940448093011e247449088ae81932c8c00587c90e0101f645b8a7100f902360508edc810716b43f080e280bf2c9c4a38ad906fd017602f80c900ba03c40f58082810f002c097407b825201ea01ac98700690176065808701190166065805d00b102c64bb820680ef0e7c03b403180620cc459540ad815a14c203dc0b1165501561668530801b00340014033852e00ca025c22701bd008e0058022804f15845954011874a0044265401f83ee000a00ec2f904d1006e00e80db164e0eac59187c9088a006c0f085b912920dfc2798aeb165211d452e80210c26012c00f8413076203cc44f802711422c6c37e8159059e015438786cb055e01ea079c3650fbe226444d88a307fd007e1bf84f3003e21fc01340ef800602d458d40e79112038e2d8805d00c6032e065828681b70be413440d9802601ca065c147002203ba006c011001901ce0088072819300440bc40af802202ba043c011010d00ae008802a80bb004402e408580220212063c3b51655030e00881aa8013002459540bb8ce62caa05cc011056d02de00886c4814700442dd409f80220f2a04ec01111d5024e3258b2a81170044262407593a22caa038cadd16550196008830a80a7274c595404980220b92006cb2b0a2201c402985f1164e00b40458b2900ea2c74050845f009204540068b251636053c17c849905ea05bc4198a7d08fe01942878093165614445918075163a028403880530be22c9c016808b16522c6c0a782f9016a29f4419816f0ec2125c58f8225124605543014093914a0a8440580f3012618941ee819280eb022c5948b2b0a2201c4593802d00a617c45918075014204540068b25163602d40a782f909320bd40b7883314fa1a6c23f809d0ade1d8404f80a10a221d840aa8496813f125c59081df088a20740ea82d90b360cac1b2409d965217c445284790542202c42e80f30c7e024a03acb2b0a2201c4593802d00a617c459180a1163e29f45938b2500ea236c0a78b1a81272ca445284790dfe1f7c45d815905520f3410d408b965601c459380530be2022c58d80b50a2200b41b3857304a60284144814f092e2c9417c81df106618b40a8885d10c60e742d08b1e811702845938511005a2c6c54185f11646053c17c8b1f00eb2c9c106815c80e30eac59540539656144426284c3164e00b453e8b2b164a0be42798b27164620cc34d805309d62c843028603163d014e4198b2509e62c9c5918b29102e18b412986df01b214bc42e8863116e0df407380e30a720a741ce81990efd00b61dc81568027004c593401180222c7c06540139d621274306401189c22ca40088013163a00b458d401380262c843968b1e8023004404e8b1e808315b44cc848c80272c9c0098b29163e0fcc592403985260b72009c0a10006004c1478511163600b443c899104c612fc5938b1f163a2c8c3d4809302fd00b6001828f076e1444050845b08ae098a009c02d013a2c7a006c003001a004c05c8496806705c405d86c2805b000458f401f85da255c299401b8ca2028c41081d5146a0a2a005c00b000100460008b1e8017006c5914003963e00065928107001603ec2c380d1003a0a0c58d803300060edc1b48b25164e000459185e50bd2014c22c837d01b6007c59084f100220bd417b80b708fe178c03283f908ce24f428782dd088e01043918075029201ac2d74011964600cc001800b00021384029802d164a2c9c06d801f16420074068845915061eac1db85ab01f6161c141881711ce1c5415b89390ada030c3bc803905b22c741ea850f04ae1dbc2f183fb0021014e5938001005a205c3d580d10066000c1db801d022a2c7453a8b250b56027c2b6800b01f60a0c18c8715018617a42f28b1b00722c84575879b0f2e014c46a80c8807300cc00580fb164a034400e82830e2a17a43d585ab164e24e41648bd9011500ce5928b2701a200042888b2b15be0952001cb25020e000c5938b230016034400e858705060eac00080fb164a16ac40b856d11ce21bc19780b702de095c28784470a6a1c8c48e812c8007002c59185e90bca00041be8b27007200b4068801d050611641d58a8316362c9440b8003016e05bc12b850f0496111c39181df0d3e0bbc03a82dd02b605243b0804100e2229c37f8193030603f2001cb2500162c9c01680391646036c79680fb01a200741418b1b0bca0efc59083ab08b2000454185e90f5616ac40b8715006624e406182d907aa022c287800303f221b41ab40b7964a002c59385e90bca122400040399646027c2b68001005a03441d5801d14ea002c2f285e905060df427f87ab164a16ac07d8b27102e) (ReplayFast.packedGroup 6 0x2ec5934011801a2c745928011164e20cc34d802301b600ac5928b1d075629744198b270d3629f459187a9041a000401687a708b218ec19185a90292005c15083370b9900ae0158b25001a2c741d5801100162c8c53e833d14ba20cc593869b006a000405a820d0066003401180db00222c9c59282251586002c58e8b2314fa0cf42e6883316462c9401a8b1d0fa20c941c84033858e03dc0ea84ad104215cc2b689a3132a00141c080b1020a2ca422182cf09d60532015ca5d164600d4419800b16421f2401d825106661c340904023964a003458e83ab00162c9c591803514fa004400080a1016a1ea4106814f004616a40158939044a052c165856f01121bec3e883d10ab900ae41980df0f7600f2008c001014202d40068b1d164a2c9c008814f00562c94593800d163a0044419869b1646083406f830d05de0eac49c86190e8900ae5948f41076e008c01e8939005609b46c9402b9d363ac45928b27093a124472f8dbd0016350c0068b1d1a5e08cc0e680f5000202840a78e4b063a16344b48b23041a20cc34d82d914ba3b7426d8049032e019c0b383630e3a16f42e8848301fe191c19c846100261ed479682b303ba01ca011cb1d14ba20cc53e8b23041a2c941a180f680232c940058b23001a083459388330d360b6458e8a5d14fa12747588001014202d476e8d431a5e08cc0e680f50f523a6c6de80db0022037c01786a3197e00946c9835b0046202402285c1009e191c3da82b300562c9c40b8b23163a1ea41068b2513ee280c05e807d0a5e03a41bf8225132a05aa015cf3f006602fc00986810b6e017416085c3069614ac3d380e48023003458e805501b62c94591820d164e20cc34d82d9000202d401285911b2635ec6de800b1a862c746978233039a201c33e880901b62c94593849d1d36189c41680110b821d740bd80a11dba2c94593801100263a6c758849d0016350c58e8d2f046607344038dbd007e25a47a082b30d0216dc7a080a11dba2c9400880131652038401540558e5a2c82019c00b1b7a221c6bd80c480573cb4065402590661a6c53e80011b4e36a4107879302220b1c07b807880233a6c0058b1d1a5e08cc0e686271b7a20b405f8887018a32fa006ce9b164a36f4591800b1a8602340498b271d62127400882590cbe180c65f809b01ea00940b7805516523d04006812b02621a5c09186911ea6364c1ad8809008a35ec4b48627105a170432387b5056616c40158f2d127a05840d987b6805701cc00980bf110e1b1c03b400d8126015401280110056024c01282f502de2c8c0058b270022180c53e8b25001a17543b085f90dfe1eac09984c8805735ec591800b00de392c74d8eb1164a2c9c24e8d43197e026c07a8dbd0cbe02440218047101201144b48f4104b202342488e5f01da170432387b5056600cc74d8eb1164a2c9c24e800b1a862c8c65f809b01ea36f432f80910086011c404804512d203b42e086470f6a0acc7a08259006a12440008e5f134600b44ca8e4b0d4a1a9c00986810b6e00ac16085c30696221c3638d930f920944389813b0e22245c21b828d00d500ce35286a700261a042db802b0582170c1a588870d8e364c01d800b14fa2c8c65f804301b6197c0528b25006a20cc59380010d8e364c3e485e104a215cc066803306ca0b7440881df0ed901de488834f1a6101be591800b0f8a1c44128406b95b2035a02ac093004a05bc0058d431646004465f809101362c9c301865f014a20cc34d8b25006a29f424e8eb10002023474d8dbd0922397c08e802f0cf20d4479680410cda18b42b9803305ba24f479f8d7b0cfa2024021802d007e1c740768e4b12d2191c35285ad0f6a1a9c2d880d88087002c6a1834f1061010645b88b507a20c9421b828d03010096591800b164e0044301809310662c9401a8a7d0002010c34c802f087e19e41d58939061a009440b899500820a5c14a80c30bae0e542a0402584a618b40e788b70049010e5928b271646180c59483b712721de2012c28d011d00460498833164e1a6c5918b25006a29f400080a1016a015459483b70086024c00880db05ee05bc02a8b29076e2c944198b270d360b6400080b5127a0b742e78033004a15cc16381e10b520ec403b898880872c843e4803b00862c9c5918b210076002c3e4883314fa2c9406d806b01b62ca45938b2310661a6c59087c9010e116c1db8b25000215cc01982dd028a01bc2d48017131101be06d8b29076e20cc593869b14fa2c9400080f703aa12b42b6802d0ffe10543f483ed07ca02c424c806f021501ae31582c70cda1bf411280c1116a04fc21b4043829e00f416380f703aa15bc4ca82430ffe1afc3f4893f02d100f659188330d362c94053810307d60b841128929125a25bc165401180aa2ca404983b7164a20cc593869b05b229f400080a1016a2c8c1af8049127202e40cb861900820d8c31d83790ba207842d4822508c20f5446a850f08b600440d280430ae619b418b825f125a17542f1858903ae00f40d481cf00d60e5c3e881868087000404980a10092065c1b18379164e010405c80b7016a0d7c27883b7106629f401980c304761fb43ef82cf03a622bc02181bb019d01560498833164e1a6c5918b25006a29f440b80df005e03c42d480f3116e22d41e88055075624e42ae87aa80ab2c942d480a7061a)) (q (ReplayFast.packedGroup 6 0x2c74592801b16360e2406d801d05a600bc58e801b002229dc21040119636006c00180a10712036c28881d1163a2c94147838b016a02c42cc8b23000a155c3d880d5020a016c52e82dd06121cec0ef8b1f03aa004407c401d96421f2400e8b2316421f2453b822a803b2ca423a825b082200840d0815904a218fc4a485b906fd006e00e8573163a00241d5802f0a222c8c001828f014215a444a888f164a2c6c05a81d107120e2c2cc80b110de0de400d864f1642143c025810501660fbc52f8b1f02720d2200ec573163a00241d5802f0a222c8c001828f0142001445088951136223c5928b1b016a07441c4838b0b3202c443788fb06f2006c32785331642143c32082d30096041412780b3163e03ac1f487a905a9002600e8003001202844468b1a803b000458f400980660074050851100060a3c00483b708ea2c6c1c482f705ea1622004c0a114aa2ca40048b1e8067000458f4009964a0a3c401851100062b2422780090066000a004c631163602d41c58599016200241bd86d1023a11a2019c0db07122c6a00ec01d00022c7a00ec28f16462c9440180a10a22000c58d80b507120e2c58f801d0162062410687e8805f002c58f402d805a2c7a011cf2d004500b674d802f1636000401680a10716034405a80131652043c1d2803309d61e14082811903de089c349871b0b320ae415e83fe80673ac40168b1b01420344000888d1b7a004c5948cbf0016026c6a18807002a202419c8f41164e36443c38e4b1b7a00ac18e87d712d2028476e83df10563cb42d680e311121ed43238423105a35ec313402f9d3600bc1e28f2c805f2c6c068802d01420004005888d1c9636f4015831d1a8632fc04d835b10121f5c6c980131e822ca476e83df1d621e1c4b485ad0672038c6bd88890c4e025a016cb27164a1e8458f812505e601d4156402588460eea009cb1f0235004639184f4801b0e2c58d40098b42131a003c00b163d000600080070a222c945918531164e001c3d084f704aa01c418d83f514fa00d451b807500a602ec00483250e2602240f881cf026e04f40cf4007964e3a6c6de800b1a862c94003854706b620241898d31197e244458e8d93078a046c594858714fa13540138d7b0c4e17ac2e08e5f125e1244119853b0b1a0ce47a08edd1e5a127402685ad01c622243da8eb10c8d001e0058d43012900060058d43012a2c9c41580010016350c40380071e822ca47588b25164e1274006802b0022028476e8e9b1b7a3cb400a8339101201142e0804f010500060088007165220cc593869b164a36f4000801309b6197c58e800f093620b44c481fb1b221c92000c833164e1a6c0128833164a2c8c0058d43000232fc4888d311312155c52e83a3014e1a2c47287c9023e1302012c00b1a8632fc03b40139b7a35ec0764007964e2c8c5928035001620cc53e8dbd102e00bc65f809b000e0294054865f087e19e402080430c5a058c4ca81510596004c17f80c90b7e017a009cb23001a12f4796801101423b7474d8eb1164a2c9c24e802b1b7a002c65f809b000e197c6a1809114fa010c0238809008a25a42d68b1b0002079c01680b5106619e401a802f008218b42b6866d0ae60414167810f022210fc40b816302a2076c34d80a506a208342488e5f0b82191c3da808503ba004c02c86a700c61a944448e4b1e7e0dd4232824b07620d741d486e8800f2c8c3d58e9b092200440508edd164a00347588b27093a00b4000800b163602d40128817000e15b417d896d006e191c3da8b23097a3cb472f8dbd197e026c35d853b0b1a25a42d6808500261a9c6c985a9005e00d4419833507a21a6c6bd855d0c4e20b43528e4b0962218c42e87f10fd2036c49c4007805a02840008b27163602d40128b2510661a6c16c8b23005e205c758849d1dba00d453e80330ae6041408b803b0f6a191c01b88e3018222cc3ff81650a7a049c4ca8a1d07022c8c00587c500022c6c0828117005e29f4003403b80022c9c0058b1b005a02d40198573020a043c59181110e9a045c5928025005e20cc34d803514fa00ec00684bd0e9a002c5938cbf01361aec00880a100022c6c05a8f2d1d622c9424e8edd1d3636f42488e5f0182364c29d858d12d216b404281dd00260164353806311123cfc1d28d7b0c4e20b435280bf1c96221c20180c501b604342f882248077034c25681d5024e265450e83810f8a001c592800d00162c9c419869b005a00440508cbf01361aec25e8f2d1d62127476e8e9b1b7a124472f853b0b1a25a42d681dd00b2018c4448f3f074a01ea01bc00b197e026c74d8dbd1a86364c1ad88090aa21702003c6a30c922bac003833d0eea2c7404c85bf02020efc0ec81ef006d00ce006802d002202840008b2700162c6c05a8025197e026c35d8b23097a3ac4419869b164a127476e8a7d1d3636f42488e5f0cda18d401d8d930a76191c2c687b512d20acc04280130d4e35ec313882d0d4a00cc725403b80162c9c65f809b0142000458d80b510661a6c53e8e9b1b7a2c8c6a1866d0c6a0d6c404871d0067218c42e840301b61fa2016cb2710662c8c30180de8057002c6a1826e80470ce40734011801a20cc53e8a43149e2c9c004cb2307ea2c94298803514fa1e840048051064a0224146808f1195003658d8b25002200343d08b26801b2c8c006820d0022) (q (ReplayFast.packedGroup 5 0x3400285110006006c04e808b05ee0bd40e281cb0bde00a42bb8010803700742f88b2700360d2401080a1001a000c0b78389163500860be8b1c803b005c5948475001213ac1db828f001a1444591820d02de05c4061825d02e9006e147800301422c944c585991635005e00b8b2501420a3c001898b0b322c6a00bc02f003a2c8c58f820d07562c9c0108b2501b6006c0068349176610f400b402f803a2c7458f8a5d0225008600180a107122c6a00ec0a1000600340b783891635006e050800d00ae006c00e8b1a803700bc58e800d02922c7c59187a90a8a1c2417e820d00362c9c0048b250756015c14780050a22000c06d82f505ba17bc01480210be200c41c58b1a806302c43f4850f002210f4034402f8142000c1c48b1a80432c9459382d9044a0d240ea8bc9130e260405886b7101e15b429e858315ce0e0200dc009164a0eac593800d0a222c8c1f08ac9013a036c0b78631163a08340c4854f075e18642ee401196360e2c03f400d8a22003459483b7163e000421a8a5f16460a3c5928b270012000c22d8113041a2c6c00880b5071602c40fd400d875600340008b1e801b0a3c5938009000a14445918003163601b400880b50716012c050883d071216641bc845501462cd436a800c80232c6c1c58003016a0a3c00481c501420e240c78598801b046400881d300b6050c16e4009963e2c8400d800301421444004828f091a03bc59280b1164e00345758b2900420bd417b80db1646180c1db84750f92162408987e90ffe1fe41f5876c803700241c58b1a801b0024006838b16350036004800d164614445928b1f076e11d400d80a1051e000c24682f705ea162200dc28f164e2c7452e801b07162c6a00dcb210f922c741b780fb0c0600c4058802e801b2c7c0508b23164e180c5928009051e1444001800d1636123405a80db016200cc591851100120a3c5938b25163e02840018b2916362234590801b001a02d405882750d46040c30187c9003a077c31a82b102a2213c055818480672c7452e802f8226040c2154021876e144452f8a5d086a05bc58e401b80162c7a004c001163d0016593800500022c7a002c009164a2c8c001828f000a2c7c1068b1d0be202842888b1b016a0e241c580db01620d2452e8112800b002458f84d3099e17c41d5802f0a222c8c001828f0142001422d8b1b016a0e241c58293003a20f406d82f705ea05bc2518145044a162422a8435075a2a2c23d86d5166a2ca40ac8217002215cc37f86250c7e0652008c10512120422004c00907560284008801b1636007600180390711006e22d87e3028a1602008c3ab005e2c8c0508003000a) (ReplayFast.packedGroup 4 0x2c7c59280050006000401340058002031a001c1250003000c00080050142223458d4005964e36f4725800d000a004c594800b000e350c06e80f5063a34c411987f7002a20243eb8b25093a3a6c7968f4101423b7458f8d7b001e36f4725800d000a004c594800b000e350c06e80f5063a34c411987f7002a20243eb8b25093a3a6c7968f4101423b740048423004a16b401187b51d62191a007c6b1084600942d680230f6a3ac432340099af6002c0038d431a6236f4007819d01da00140098b29074a00442758065099e027c28680010aee002400f80a1005a000c00c81c1010210a41d8836b07060afc3a98361047e17ba008c00d000a004c594800b000e350c698823300123a6c7968f411c96028476e802d164a36f406d8b91164e3ac424e80dd0fee005407a8809063a1f5c4b485ad00461ed43238423001e2c7c6bd86b109d602b4112873d01da0672005c00514ba0c42004cb27000a2c9424e8d2f04662c7474d800d1e5a004c72580a11dba36f400887f7002a2024004831d163e1f5c0058d4309b613e475889690b5a02ba008cd2f00c1003600283c4801306340158d7c8003000458f4005800a000458f40058006001406d80a107122c6a002cb1f0012005c59484eb076e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000a000000484006000000000000020085000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000a000000484006000000000000020085000000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000a000000484006000000000000020085000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 91, 101, 157, 158, 170, 175, 178, 205, 207, 235, 250] 0x40008000000a000000484006000000000000020085000000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
