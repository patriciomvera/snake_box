import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1568fc)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c437869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc35863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1be17c2d857) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc2a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101b1) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d432863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021f43685d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 111] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b3)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10615d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2a452825) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x85)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1a432845) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1578fe)) (leaf 0x1722dc54839)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3646b897)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x104151) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc52835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1c22844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x2bb)) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a31461845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63857)) (.fork (leaf 0x15a2744688b) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4f01e)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x19e27c4780f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d436865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee15c1b817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1622a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e6394718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x188f0a2ac)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61d439833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11719b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc33857) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1151d9)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc49833) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239464869)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa33462845)) (.fork (leaf 0xd219c32829) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x106605408))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ae31c2b847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ee2dc53897) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [35, 43, 99, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b7)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2d84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x10d197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc59893) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd219422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18c7112ae)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c4b857)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346584b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f460881)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4888f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea35462855)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d857) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c48821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4581300))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba35469855)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1161a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39857) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5b036)) (.fork (leaf 0x1da2c45688d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10ea1b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc568a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22a452889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1887092ac)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11519b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x73066)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xca18c22825) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b5)) (leaf 0x1822e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c63857)) (.fork (leaf 0x15626c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e634c49853)) (.fork (leaf 0x106a0b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2944a835) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18bf102ae)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3646b857)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635469853)) (.fork (leaf 0xee19c2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2402803004003004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023fc60881)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227448821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d1a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x10f1a5) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e234466891)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5702e)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e638c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235464859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2cc51833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ca1b432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1161f7)) (.fork (leaf 0x1722a452889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10e195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15787e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c63897)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0xe619431843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x2102202402803004)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd618c2582b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105145) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1181d9)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d459835) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d42a835) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3783f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10f1f5)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b9)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4c821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c456831) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021e43a869) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc588af) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18ff1862e)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c69897)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1101e9)) (.fork (leaf 0x13e2744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x5)) (.fork (leaf 0x1622b45588d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1b434865) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x102181) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1161a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a433865) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c27847)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x101163) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x109159) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6a054)) (.fork (leaf 0x17a2b45288d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23646a859)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1d239434865)) (.fork (leaf 0x1e62dc59833) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69857)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc5a839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de5a0847f090e01dc251822c871f13ac276876e871b2cf457987e8870b08fc3d786c70d7d0e0e59b825900ea03321c0c259036609321bfc23f0d8e1c4c35f4251834e09421bec84510962d421bdc929124608ba1bcc5a3125223c21bbc43b0a290dd63338b3686e7112c1b7c5410a150da64cf836e86cf0d9c1b4820e86e30cec4bb836f934608ba1b6c66b166d0dae07880f304590d665c987d486af150c28543558a160d941b1820e86a72cf410e8b8504310cee59f8973034225da19cc339067608b21a8d00f203d0ae615c8e3a869f0ae471c434d857238da1a5c2b91c690d2615c8e3285230a446a54347852235221a0c2911a8d0cf61488d4486670a446a1429b853634f2198c29b1a750cbe14d8d38864b0a6c69b4323853634d214fc29f1a390c6e14f8d1a862f0a7c68c4313853e345a188c29f1a290c060058d0c855f0abc65d42f1855e32e2177c2af196d0bb61578cb485d70a7465640fd81fa325a174c0fd19290a8e1518c8485cf0a8c64142a5854a31da14cc2a518e90a4e633829305323162172c29318a90afe59782be82832ccc0a042e395ba17cc3ea42e19672026c16dc42d01c90b5e4a5841f07c50b3e3bc8bd30eed0b361af820e858b1df436687488577039c59c42b99c5e0004718402b9672039401580e8856f27ec4fe822a85671d245e487468557323464782a18bea2cfa04fc611013e2cf214fcd11047e344a14dcd311a6604f63738b3d027a2d0a14acd4d1a9e1c3a148cd3f048a3502147ccfd19f633445bd8cd2801732fc005829d055e33dc1478cab1976332c00582af01fa33dc1478cf919be33846688cd3198e32e41598ca6851f33a46738c9d16ee327a005c2b705720abc65e829d195e0aac64d82a319160a84148829505360a7c147800b203a406c60d400b801630a2147c28f186d0a7e14f8c4085370a6c6274295852a317a148c29118dd0a861508c7c857332fc66742b7855e0a7407e8ce319ca33446698cbf199632ec65682b3992a32345b78c8e85270a4c621823118890a4e1498c46855f32c41208cb2853b03f41558c9881fb0abc159829d05320a4c6348c6b18c6315c62c8c53188e03f462242b3854a31e2157c2a3190d0aae15582a5054231ea155c2a319110a96638800318e50a8e63f823d19010a86148829d18d90a4614a829118b90a5614d829518990a6e14f829b187d0a7e14f82a12036406460c42a18016309a14fc28f18690a76148829918b50a4614a829118950a5614d829518790a6e14d829d2032405c60b429d8016309214dc28f18650a66148829318910a4614a829118750a5614a8299202e405460a42998016308a14ac28f18610a4e1488c3905260a54809901118210a560058c1e85270a3c616429185220a4c80a901318250a4e0058c20852330bc147cb331855002e5978c1c801300245e3800a851b00245e2800a851700245e1800a850f00245e0800a84fb00245db800a800f00245cc800a800b00145b08006848b00145af8006848300145ae8006800700145ad8006800300045ac8002847f00045ab8002847b00045aa8002846300045a98002845f2cd45988b4c845b2ccc5978b4a84572cc459a8b48841f2cbc5998b468417002c595800884132c9c00541f5964a002a0f7cb1d001507ae584800a83d32c1c00541e79606002a0f2cb010015078657f800a83b72a3400541d39516002a0e7c9ed001507364f5800a838f230c00341b79182001a0d2c8bf000d068e45e8006834322ec003419f9172001a0cec8b7000d066e45a8006833322cc00341979116000a0cac8870005064e4408002832321f4005418f8e06001a0c6c701000d062e37f800683071bf4003417f8df6001a0bdc6f9000d05de37b800682eb1bd400341738de6001a0b8c6f1000d05be35c800282db1adc001416b8d6a000a0b4c62b000d0556314800682a7189c00341518c4a001a0a7c623000d053631080068297187c00341498c3a001a0a3c61b000d050e30c8006827f176c001413b8bb2000a095c5d7000504a62e78006824f173400341258b96001a08ec5c9000d04662e38006822f171400341158b86001a089c5c1000d04462df8006821f163c001410d8b1a000a07ec58b0005038e00385890009038600385870009036e0038585000903660038583000903160038581000902fe003857f000902de001857b000102d60018579000102ce0018577000102c60018575000102be0018573000102b60018571000102ae2b380088153158c00440a78ac20022052c5590011028e2ab800881431404004408d886a0022045c2ef000902261758004810f0b9c002408585c60012040c2e1000901fe14f800080fb0a740004079851e002203bc151000901ce0a6800480db052c002406b828e0012034c1150001019e089800080cb04340004063816a0012030c0b30009017e058800480bb02bc002405b815a0012028c0ab0009010e05480048083029c002403f80da000201ec06b000900c60338004805f0194002402d80c60012015c05f000900a60168000804f00ac000402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc459f43c985ba0cda1d8c6030fdd0e8e5e88684872f2cdc1e283c708ca146459f889d045d03ae0758b3885d725ec59f41a1966e0ec40d0866081fb00dc01a8b370072009c11880fd167a0e5c1758a6d074629b443489e70b6e106c20f8bb30a0213d430484650456064c54183aa87471df438386c10e8d0e5e07e8037006a2cdc01c8027072e2cf4434841f1766140427a860314da141a1cbc41f16710e26575840c85d7107c59c425187b623ba106c6c90d7d04fe7e382871f9103f601a80370072009c11880fd166e000c5368bb309ea00c459f40fd806a2cdc01280fd027e21440c48250827f008c016802f027e00d459b8039004e0f1c5d984f483cf2104428825103132e44124413f967209cc07640fd806a00e401380fd1766137207ec41f1671037e0a583ae81bb08bc44e897a805f00bc01a803901be00dc0018027046229b459b83c500622cfa04fc86910da0aea04ecaeb15e20f6a018c4650bde17a41ca889d006208bc115877d0e0e1d1a018c4650bde17a41ca889d04561b04117402f94da008c0138025006a00e4016803701be0e5c59b83c5080e083459e886d046200340c4809f005e360c6ad80251a9a00b467d8301053e32fc0118c6105260a9415180fd05d60abc665803519a2337c59b82ab192632a41788cc719b633d4684831b1a5e0a6c1488d591ad600e462982e518ca0a641738c91194a0bbc6618cd719e6341418b8d2d06620d1c6ab8d671b023654013803701be101c0c48d6d1af636446d683c5072e083459e886d1c2a370c6f78e7f006200747318e71013a037413f826b193e33a48038e21194233b41768d0119820c4c66a8d2b19d60cbc67f8341062235546938d63064a35dc19e8d8d1aa636a46af8dc11ae637546c48da51b7a37446f68dff027e211c4248851109e0fc46d78e0304922d147e88db71c2206d46e68e1f1b3637a47168d9f1bf60ae46d98e0f1b9238746f28e2b1bee0d3c7068e511c3638a41a68e4d1cc239bc73e8e8f0812119479b8e7f1d4e39c478983e306c20e6c1c4839f07463afc59f8ed31ca63bf477488a51146397471e8b411ece39b472383c91cf63a2c75281e71d72136a09fc023004e009401a8039005a037c1cb80dd027e0d741f1409f9672027c1e385b710a209240da83e306c213fc59f839504561b9454184608a631c3452c4503813a027c59c44db9d9e3b92204c70d1506232424741e78a5e2d0c2448f7d1e523be47878f231e6a3d0c7a88ea71cfe39c47298e5b1cd639e47438ea11d6a3b2c7708ef51e163c7c7998f411e9e3d8c7bb8f8d1f423f948008ff5081210e4541847d1ea63efc7e38f5f03ce3dcc09e8f8909223e742748fb11d263eec74d8fc51d623f3c7638fd91dba3f8c7788feb1e0e118c78d8ffb1e62401479f900d1e9a0d447ae900b1ede400c7c28ff91f32136c7d6850283cf2cf41fb87e903ce2bc41ed88c911dd0f267ee85331fbd083659b8b73041a2ce41e482488a5f3d1413e8f46827f2d140118027004a00d401c802d006e037c1cb8b3916e608c40018281027d05fe5418a5e82db3fa426d413f966e0f143308663167a02742328b3f02da05fc44e82d7027e0fdc3f786e315d62bc40d0822f12ee1a943518ad316a223242154189966e0f142328397030a06241f1839b073e2d0c2488493167e2ee44518b40880f008c0138025006a00e4016803701be0e5c59b83c5000608c42038b39013a2dcc59f8b37078a2104331863510ce29b40b6cb3d078605fc1ca822b0dca05b43f940e7967209e4073452d86ba0f8a294c44b0a15149e3f98b3c8a332cdc2f78b3e8a13192432b85190a11118e2318ff289b7118c7f840df89b6009406f886310ea146a06fc035166e136c04f80df0a010fe6434886310ea0fe459e45218a262e3c285451b84962e341234519979e1a0a282c8410a09142632486570d01141e1bd88c911dd141638b817b8e8a05ec3a145039f723fa47e18fe11f9a3f521d8c151076208ba280c9e70b6e109a27fc62f0bbd13de0c681830e8113d64ec83e489bb2cdc20389d907c9136e5ba8b3887630ec40d288ea898f054411743b182a20ec224ec77f0eed123e52c8c0f14ad122e3bf878316a111f6143847c89133e442538f9288fb134424f84df0a05119e4908bd3123d11964768bff11d5118e7f6828b1fdd11863b8872d0edd0e5e1cb8b36884f109c59c445194da232438b8a5688432ce42db84208893237c471891a888f1f0c3e0822a886b2c4c594442b924e29c447744278cf62f7433e44219672218c319867a881b2bc45a8440b8f7a1ee411544099f6629dc7da43c7878e2cda203cb37108218cc33143fb97660f921fcc1bf048d0f2e3868a5e872f0f141e58841072d0fde59e87f317e61faa1f8c851036609221ecc76f17ce1dc20bfcb370cc20f0c0a9817f06f60f621edc925124e2d421ecc22f113a23aa1e5cb3704960aec1e4c851078f198c5ee8660878b27641f3425190a209421e1c74317ce1d020d0c15506f608bc0d088ea87832ba45778b508763068411743af838e08ba1d5c91917fe245a1d4c8a315ae28321b8c371167d0e9e24b8ba309310e864648a56873b1edc5a243998516156a091c1230dae2d021cbcb3705760f9c31989d90cc50e564638393912a23b217cc5a514da1d0a179c2f905e6083a1c8c5f7167d) (ReplayFast.packedGroup 6 0x415346b592ee2cfa2e8c0030ba111fe23f8b408d6708fc08d443784fa10da358c2450e091abe11e806e81a3034459b40c981922cda065c0cb166d033e0678b368d5b08c40194487890e2d02241c483168112062408b40890b12145a0449389262d0a24dc49b1685126624c8b42892f125c5a14157848a055a354c23f0d7d085e10b8b3c8433086459e4215842a2cf214bc007052d086e10d8b3c8d4b284c5a046a1942a2d0234fc28d16411a6e5608b448d332b145a2468f957a2d12346ca0b16811a1e5638b448d0b2b0c5a24683957e2d12072c0e5167114362868b448d031a0459c467f847a177a33ec685167119ee33d8b388cf31a0c59c46758cfa2ce2257c0090ad512a625484af169d148e59e87f907ed0c5e3868a6d0e8d0bbe5a08a730a4614d2152c31705de34146838cfd19f60a3c33a82ef1a0a0a3c67d8cfd1a0e1a446748ced19ae32fc1524675966e03e46738ced19ae32fc15242ef85de19d433c82ef197e0a9466c8cc105da174c15582e7053217dc1728c5116ca314a33cc2ef19a6335c65f82a48ceb334466b8cbf054919ce0d3827304a519c65a1854b168604e414f466f880a0f9a335cd830f0a36121d4c3a9168119a6222820e8ccf00242b540e981d22ce22cac231119616d42ca465f936e26f45a845f78bee319201cc0391fc5197601c8fe085df0bbc67942ab855632422e9c5d31941196e59e809b0506084a32ccb3f1146274c4b9465783fe2dfc1014655967e1014328c8a312f519366ec87ff1bb5191677e89a51dfd190e6ec88051bb51906015822c8c7f385413b8e128c7b379c6f48dd91bb637345ca8dc48c573a9c4958ea88c5326e45a846278a060264312c7e91679188e5a28a3d14822afa276c4ed1685188616e849a8c3f04e424c4043967a086c10984990086116a30eca670b7d186e2f889d30b8f0dec2e3822e8c3304dc59e885c8c2f2b545678b508c2b0fa45d383e28c2726844ce8b508c2325044a2836f86de2d12306cb3701a22d8c06645fb8a96084a2fccb3d0442086a1c6cb3d0c1e0e322b9c8d10b3a23b2140c7130e3208aa13bc27705022cf44388b388383070c0e0820e8a4314845a24495822e049c47543018e4e1ca411542e9892a2d0a14fc4f90ae50a76118859485371c8c38e822a8523232453288f481db2ce415d8b7501d9002e2fc85fb05220a6c1518d2f053e002c65f82e9198e0c041478cda80170c04147829d19be33d40058d0e8bf70a546ac45f99ab635aa18dc2951aad0a8e18d85f905de33d4151829d19c117e668582ef19e2339c6748d0919fa2df467d42ef8546337465f82a58526330a151c29305d23322149c2ef0bf217ec15182a50bee0a4a2fdc2ab192517e62e98ca28bef31842dd8c628beb38840038e228bc7398c0028e648bbb39c44668e728bb7176c59c8f3908623cda2edcf3713ce3ce22eccfb314de3ed201cc0391fbe147c7ee403980722d12178cfff051a4002157d0070012402214ec2e9199a0abc2e9829d19550ba617885d905560ba22ecc5d3194d0aae64682ab166e020c64745d79caa2d0c16f8e528427084c59e4077968210e403b45d59bb208ec6ed45d3993a140c64f45cf99f633f435586a7045d17367508eb51d6e3a9c7548e9b17563a4a2e5c22f048208b22e4c59f0e95171e44e88f48b8b273c4e48b508b871fec3fc837a855b000417d82ac8b832c345358a54855b0ab415345bf94b6300c52a45bd8bda1f522d4ca59155e295a2d0c9f10b27299c52c4585967e17c44e085848b2318c42cc85948b1f25242f485de8b1b18bc318822a8b1723245328a588b132cf459c86030cfa054c3f744ad9f2212b47c945878ee605cc094822e8b0b2cfc2bf8c0712f1160e5a08a1117f6284a2c0cb390296055433e457f92e22cfa0b9c76f02e61dca2bec8690dca1dba28ccb3d0a9614642bdcb3d0a0e024c1164519967a04c428c45799dfa3bfc4df8b3e8aef2d1455e8c0715890b361ad82cc843b087459e451f8a3e15d62918b408a1f143c5a24085876602141dc457385ba12422b8c9f313ea08aa291cadb0a462d122b7cb390cfe14f42b6c68b045d15a621283e68acf134c26c8b4e88030ffc20085638cd22cda2b0c1bb02ca09cc123455f826e084a2adc1ab00dd156646988d50455116e25184a50459116622d8459041d155e4f38b388aab24dc49e822e8a8f2cfc4bb8bfb12f114f659c867f028e19ea29dc24904a62e5c41b453792e62cfa29aca0d16811466111821a8a0f084c10c806d09eb089411641cf9376270411741918322073c5a8446183fa2dac10043f196860b4c25183c989362e0c24a439785a60f441da40fd8bd2198a01ccfdd1fbe2b7c59f403789d20f2201ac777179e1dd2013c80b16a1009601380fd004a2d141ae83e2805f2cdc2f78b3e804b2a0c01180fd005a00bc07585b707e22cf443480250efa1b8c386877a804b03f4013803714da00d459b83c50072000c118802500622cfa012c3f1167a009401a8b370046009c0018039006e03f4016802f01d629b41cb884110a209243df83c50b6e21a4118800f001a118415b8b3f072a08ac38386e50ef61cd435f44dd86f623ba230c62f0c12177c4a983e2881b36246cf44079bb208a46ed43f1806a00e4011802d005e03f40758027166e00dc1e2802503ce0f1c001823114da))) (q (ReplayFast.packedGroup 6 0x20462cd829c825b2cf4111812d04391c6e38f871b04552016281809b0cf51ffe44988ad0d7d1fce20f83ee8fe329f43c187728fdf09c412947ed922e246c0cd85868fd71c54388822a8fd3167414e47dd887e10f4107445793fe2d1422b8b428faf27c4290853f16851f4609a86b28ab70d7c2ad47cf8e422a0c5294225967a089404982168f9b05240a986808f972cdc2f7868906e91a9635281a30a691f2641e87c78e2e20da3dfc5430aa21a3a3ddc259034e094a2fec5fd0bbd0a861508b36843b2cf410d8b7904391e5e38b8a6714bd19a617e87968887110c33447b385b20a9a3d0c85f1679115622a8453041d1e7e20f83ee8f3b1c5c3cdca6d0b7d0f261e48b428ab7026403a855a8c3b1c5c30e4799968a2b5c4f886828f2f00ec0b186ac8f2b18e433f479393a62cfa3c8c30d061e083a3c7c9f713f208aa3c6c3db10020dea3c5c9f70e0b22c435f47039e1a3bc47698edc8e032d0c250853909351bfe5a1854b026e12422e9cf950ba51bf67b58f8086973d64796834a8df73c0c78b43df87be3bca37cced91de51bde76c8eec8deb3ab476142e785ce3a5a379ce831d2d17d67418e9c8bbb17d42ee463f9bbe37ca2f1cddf1bf117661998dc88baf36cc6e445cb9b66373a191c3231b3d15766af8d78852b0a546b945539abe35ca27fc4330e0a3c12219c3df0e063bba1efc3df0e023b6a1efc3490dfe3b121a4c3250c7e3aba192c2e70bc63a62173c3df05ce0c941a48e4487bf175c74242e787be0b9c37e8e0a87bf0d4437d8df486a30d1437c8de0868b0ccc37b8dca86670ccc37a8db486670c8c3798da086470bcc1998d8a85e70a541918d74852b04fc14a8d608067003c006823100aa0bcc0194343868a24c449983430b950c6e4a785e7047a1ec430584fe851b212c14689cf14ea2b84590431188660f7a164c43305910b1e2a982c685871574161429385260c6a155c29319da0aac2ec8d02827f0a4c188835119dd00e609f80388e5704fc39547198e321caa3c4cf8d1f451dae7c78fa08ecf3e347d047639ec23de23b0cf611eed1d6e791834e8eaf3bec78847559df23c423a8cefb1e1d1d3e77c8f0e8e9b3b3c77347419d463ae239fcea51d711cf67528eba8e730d0474742b99bfe0ae239ace0105711cce6eb8dea8e6337546f5472f9bae37b21a3cdab1b7d0cc66d68dc08017002c6cb431b99da0c42149c31b0526331218dccc119b10abe7fa82ae85cb3fd47fd42a3854635f2005c2a300163602152c2e51ac50a8e397831b068e0cc415282a31a591cbe1728d688e5b0b946b242af9ff20aba231cfeb08c500e67ed80388e573f6401c465d9fae1972394cfd50cb904fe7d8813e8e333ebc09f45f79f5a17da2edcfab0bed174e7d485d2869f3cd41a7434d9e660d32297cf310a5e176c79f452f8a5e3d32382ceeb0e073b5c380cec10dff3aac31fce950bc7175c74043419c9e0d0219ece4b06790cbe723832e8bbb390c19245d7869217742f18e410bae395a2f1c5e31ccd17762ee8e748573384415c43139c1e0c4a176ce0d05d917d670482e686931bf41a485f51c0e18fc70b45f58bea389237ecdf10df7377437ccdc70def36c437acd9d0de7361c199cd7106470a546ae43119a020aaa14ac5d9052a0ccc1918d2319fe0c4214ac2951aa1176667583519982335214ccc5305310bc66288298855f0d4415782f120090abe157900c86a30d442ec82f120051766157900a827f04fc7e285d91f7504fe09f8fce8bef17dc7e185d91f7117de09f8fcc8ba7174c7e085d91f6d174e09f8fca869f0d3c2ed8f42869f14bc7a8434d869a176c7a0434d8a5e3d3a1a5c34b0bb63cf21a5c52f1e950d061a0834b0bae397a1a5c5e31cdd0d062ee8e7c867b0cf41a085d71cb90d062f18e6c867b177473d432f865e0cf42eb8e5a867b178c735432f8bba39e2192c325065e175c72c432f8bc639a2192c5dd1ced0ae615c83250c7e387a192c5f51c590c4e1a783130c7e3872189c5f51c550bb61a682ed0c7e386a176c5f51c510b9e1a582e70c7e3862173c5f51c4d0b961728341054a34a419742e5852a3552155c2ab067a0c941898d2485570a546a9429985da174c15582e705320b942fb46f193f21b2c3d786a88863279c2188b3880632f5c01846ef86f608bc4798199123900be01783c68b230a042ac822b0b661642283c50716790d565a2853f06a918a677e8eff0af218a2376cb3f15ae1952375cb3f0bde26dc4bb45df847a17942ef4557851a2c34590406f847a01d403743a194da0e82214c3e90852155a2e4c7810b91025611e809500dd1b5e53386d70e91163e11e858e8dd308c42c8420d847e0832373c23d013201ba2adc23d0ab510d613e89b713dd046e11f8159026a046a004c009086914262848b3881fb2cdc31a80fc8ad7279c2964501847a13fa277c50116710dce1b98b4487770ee45d183ba884713bc00484230ad50ede0208063076d199659b866517ae0db236ec249170e0932288c511168902e612080b88db714445a2450b8a162d12289c513168912462488b428db31fc459e46d18fda2cf2362c7ef16791afe000888c850f0a1c54746bd941e2d02145c28b161515961468564819b033459b46638cc62cda330c661166d1aee3328b368c5b090431646b992f22cfa35bc975167d050609e8140854f) (q (ReplayFast.packedGroup 6 0x133449944e58a3a14520bcc431083e05e459c86030b6e239c33a44759252220a21ac0c501722a0c59e82590dba092439286e30efa1dda1f0c41f071703ac042836a8173240c05c843107c606bc0d8879112650ac614086c0848727ec4a740b9920602e41f181af03621e4449941cf9746125a0e5c15310060f6c21a8b50839337644068dda82f32cfc1bd822f11d224820abcefd039e3bfa060c169029e1ad205cc903083e2ce4400841f16722cfc59e890315e22bac0bc8a9115262b5c569853303922d0459e8aeb15e2107c59c82450396140c3f2824316822d0c2a683e1083a2cfc1ff840307ea055c27e80b902be0302121ca830b6e24043c387708397107c59c81cb168615341f0841d08060fd40ab84fd0b72146c0af816112cd072e54185b709c9072654185b7071624020bcc903167a2bac578841f16720ffc3c981790c12180c3f28963039206cc1ff8b3f12b22d0c2a683e1083a1e4c20183f502ae188c0e58b4309fa06cc4ac824304d2226446284991272060411886ad056e169c3418a6d147e0e54360822a8397146c0ae8161127229b43d988c50562226447a8573000e0adc2e083da83932a0c2db870d0edd05e620f8b390f26240c4b68b430a9a0f8420e83ff0f262cfc20183f502f22cf45a1854d15d62bc459f81d7039607240e581d71686153436989530a45072646f895107ee254c5a0417982f2096459e8b430a9a0f8420e8793167e100c1fa824512b2072427e85b90a36057449c87b305b22314158847108ea124429b813d0106256a0bcc95d1682055c27e81790a36057449c8a6d0f660ac41d085c692db2a0c2db89010cea1394473837a900325b44b78b3f12062b34569879b15062004492890092df2a0c2db89010b120dea4b6c1b30ff925ae36281750c491e6e53f800887170dec1ed8693038b180c33a40c182c21e6a05ccb4107e22d0c3c9851b04d222641e488c509320e2c49c81810d5a009406085a7017a08b453680b911da0714452848092cf29b452a4963967e29b42e3496192d223d2473c14d11cd139659e86e30a4e062c3b843a185d6054429b417987e22d0c1f0841d07fe1e4c59f840307ea090c1348899118a126449c812f03021ab40128a6d045a09042e341579686153420e840307ea0e840e4851b025e1294090826909ca12645a781790466055a4aec3ff0f2621d437681510cb1256e293880903f116e61f8824516862cf4121826911320f244628499074a0e2c49c813d0302149c3568809018202f401280b9045907265a1854d07e2107c59c83e1083a0ffc3c98b3f08060fd41d0851b04d222641e488c5074a0e2c16f8939122e16e435680c10b4e02f40128a6d11da08b445188a5017207140e4848092b32d044f888a314ca21b24a9c13d09ca254c134851b02ba0e8449c84fd12ab0b642484953968622645a782e907160e624a8cb3f14ca186c414494f912a1afa4a5c26b04fe2262130c26114da0b1249ec309060a083a49dc1bb037a083a49cc1af0362083a49bc91b17fa247249ac5ad12351e1e3c383da926729b4204454f8a9e2d0a497cf270f263ca2496ce3d114a38fa48ac91514ad200659e8a8301b61b8c36c88010316063c3c68b5114c20a1a44cc4a1113124663c980dc8743057c0b083a114da24565518a588da72d044f88a650da60ea212fc25f04ae2d3a360c6c10d51244e579860f071a05d43624911952e29623fec685181e1a6a089c1130eed1fde3fb87fc918b23145a14903968a240c285853f1685243e44e88f5034a0baa485c22f0b8e2274484cbcd11e5240e0d98b44920310c420f891b11fb16dc59c48e9913a067417548e78b021ad2471c77d15061dc246fcb3f0ff61fdc11785c7113a29a453082eb136a2d42148c8a305210e461c885f3019123761b580ee821733f467d8105021608b246bc6a90455231616c83c89183230459c44e389c6134426746c384561b0c35448c3845e0da4457899a918309e407247fd8ffa2d4245fcef51e1501c603886ae822b036405f81150b0d22f613c88bb82be091a050c0a1169d22e61bd822f115e248245bc89f11e104663a181190e9122d65318a6b16a122ce1408a54915729cc1bc48a9827a189218bc317114f2f843a24899893e2d3a449c115024e19d2447c7fb045d13962728b42911b09ec5a7488b84e62ce2444c309060a0702443c3e917520f92442c7070e1608aa43fcdb71b9921e643c8bfd10fd220e2d1887c910324a443c487f8b5e2a0c48e487d94da21ee4778bf711e121e62d78a83123521de3fd86c490eb0dec117889f052121ce2ce822a89cb127c272849890e32ce44f18b390c1e16dc33d486f8bce19fa436c53503061a82094c5a311de04a43a24867967a1b8c3fc86d890cb2994451886191da047447a40dd967e0dc41b485f101b921661b4822f113a1ae2429cb3f11462b8c29b483b8b4a29cc47644e189c2133a41ccb3713a2169459b85f31092198a177cb4111461b54177481584ae099c126457590822052299c5330ae920ce59e854b0272196a417cb3904e60392414cb3f15c61962412c50b0a862cf2411c22b0e360a7240fcb3d0db21b14371860306f5207629f854d0d1d206e24883b3027a140c1fb4817907a2056384883683c307845a8480782ca059c166478d86f6201c3c6451f95ae2d1428f81ad0a1d) (ReplayFast.packedGroup 6 0x3d72501c99d1ebd280631a86370455275e4eb869e914b229459f49ff8c6a18dc15b4137826e1aca4f7c4bf14de123a4f6c20f059a0b641d949eb907e276a4f4c15902ba083a4f3cb3f0456209444a85368e4718c4391881093c305940b3820e8f8b101c6f345c98b92167c3c087c493bb106c1f149db90c61c8441b42df85be2d0a4e3c6b717ee1ad2412c947129208aa3a5c74b0f8b2f8c3a243439d4e0d0c75443d38f6a1f1441243cd879a0f4c5a749c5962e1b7240ec81d0a96270e3db8b3c937f096436e47cf962e1f3a348ccfd0d2233ea4decb3d0a9604e410a49b782461b5410149b590c61de24cbc78f132e08aa4d9c15f04e2093a4d8c8490e8526be139824c819f0a644cd82f3081a19aa065cb3701962dac06749ad90be1ed414949ab918e232c11548b394da22ca4d4c2590db9269e4e88b37176619ba25bc4b71685269617e89a187fe0fee1fd83e6932f2d0456b889b0a69002e4cd8d5b132e002a4cecf5308ae3d524cdcd1f02463482178cfbf15050a6614c85a705e124b64968b3e9333276459b4997854a0a8a42cc859167d264e5a1849105d202ac44c499189d2133a4c7cb4305ba261e27484908093012401286ac853f0a7c5a1497f944e289411744fd89fa13ac52b497b89fa13ac52e497999fa03e467d497785ba106c1de490f921e2cfa4bac781062f1c3418b497384560a04363811892e31a04088867a92df2d1457987fc90ef2cf430188768cfb2ce434486030cf925b659f88a50be614da4b1cbd705d516b60d2819f0d6d15be59c822f0b5a15ba4aeca830b6e0a6c3f6495b96721a243018680808f009402386ac92a713ac2674951830e060424c40a79682120423f80a7113124663048500922f2d044ac8a6510ca20323cdcaf10f35240620d8a831201245653683ca92232944525868e9217057c484c2790a35240e53986d5078523a653788ee91cf29a42ab4211892e084424d48df950616dc48b48bb91de067c47645238e1a1e1a093c22b05361b7c291411d824e047433047719672183c213469582ea1dc2047c45b074d01c604780708d271a543498b50916f0c1c454c41b07c5227e3be86e30ef122461bd88b7045d219e3be86e3059d206e1bd890a901b0dec117889f11e9200648488f489db13b448d47e58a8214523c3c77d0d9a0b145e6874a8d8713445a7462384e222ea004c259001117063be822e8b731dfc3b9440991221afa004c00907ca240c2048249099a1c345418a6d091d16a60a681430ce9102600483e5120606bc0d88a6d0f2210222a7cf851f3113ee5a1812f094a0e9a1d8cdd91012376a155cb3d06f6170c1d842938c121892147c293051e0aaa263c5a70b4a032217dc2ff05f624e21dbce871d350b8e42482e2805b033406483b7005a08b21ebca5114961a0a052c0cd005a0322034cefd07ae3bfa004c903001201a4052841b07c61c342638a830a9d131e38685b904b2106c5a185a90a960b741ff8793167e2d0427d88650dda19641de89bb098d16e62dc8a830a9d16e659f825912b216a65a1854b102a100c1fa824d04ea22640bc81370ab624f22a7c30714da16e2291c2b70d8513ee1ff8793167e2d044ac886506d21bb221ac54f0a821ff20bccb4305d22e8424c40a5837606f40bc406980122cfc20183f5120601a456b8259034e1b74124824d102a09d4139870d15062ce42db876f027a2d045a1854b113229b424c84c5091d01a6004890300d2069c0044069902a096436e8249049a09d4139870d167216dc5a18a830ede04f40b9854b014a2a0c20183f50862220448b895d05be01a45a040a587c61334499406991320ba2033cb39007f026c07240099206002401f870d08360f8c1838a6d150616e201fc009167a0ffc3c98b3f1206019c0018865168200fc034870d014a1ff45a1853f09c90c46406822e85832cfc4528b2f058105e620d893d07c5044e453874681730b9415740a580062bcc5a1841b05ba15341d983bd00a2116c1748a83027a044c3b7406984b21b7201fc90308360f8c44487fd15e62d0c16e854d07660ef401f8051127a116c03482e880cf00243c983f5120605e412c86dd049216a45a184fb086a2d0c1fa806716862cf443387f915e6106c16e80b880cf246420d82dd07ba2cf459f83b3077a124424d881b00a2019c0398141014a022c3fd8310886b10d45a18b3f12b217045a18b3d15e6106c16e854d07c6124440d80671012148c49e45c18ffa14fc2724435886a2d0c59e8b3f15e6106c16e854d07660ef4248849b1036014403380730282029404580c1062110d63fe843508360b7429f83b30b8212422d4c1790e1a002448185a908360f8c1838a6d122916a63fe841b07c60c1c2d48a651682139429f8b428b83140c454452380ea195a1eec54d0a7e1ff2188c145045e0c444dd83dc886b2cf459f836905d62274117860701821b12184cdaf1b6d072e59e86e30eee062c29341798012106c1f18309060a24e205cc54d103500261ff8b3f001224a4441400982f2240c59f8259159a2b4c3c980b90dba09243928a83086a148c2e08a83167a10c420f890100122ce4493837b0396207a2e0c3e3099a24ca2dcc91114ad148e59e86e30db2062c3bb443595222a4c5368a5e82f32a0c1ff8b3f02f224a4441417984b202e41248903086a2cf43c9817907c6)))) (q (q (ReplayFast.packedGroup 6 0x261c274807380e6126a526c503042d0dc6526837096072cfc4cf8b02966b09cc1094987930e2d0a522c0af01661c1c36486e5165108364fc820c844f2d0c09c8a448443089c1108b4e966704f410b46cd8f5e1ec411545559d4e155475446b18d9a1fe43be86b090f309dc42e8380822b045443c457b843a088c2bd4b31966e158c5e487ca965f169453688f693d738141328e02854727ac1518b2d1aed0a8e1518d90965b360c6c28b891ad92cae75f83611d79204631b881096531e3c46b4b278d2e1a7411747a184ee094c28d81a70f412c961f7840307ea2d3a31dc6390c7608aa591c5e90cfd297646683e494a729745f48a529643057c1294b1f9672107c0154b1d96860a7c27c82dd1772124a47ec27704e623f43b941898312092a58dc93904912c6614d876e8fdf069c3f74b1584ee09c436247c7962e217c31987c6962318cc41b4b0b9e0e3c243228ee90ded2c2654183ca960f09641244b058efa1b3c3a44a2983262cfc5148ad7033a293429b4b0391421d6a57bc0b115ed2c062ac870a95ff0ff45a74afd84b2092257dc8250ae1158e59b85ef0d12158a57ccb3913c61dc257bc2810dd12bd66ec82351bb51cce56b8a048da32d1428e86d08e5f1ccc3978dd91bb637446e28b951b851aee5a08ad90a69053635d814d0cc529ae12c81b304a508260df89ae83c308240f045118a662b5c2884a05968a1a0c5f98686940718e431d82b68237047c08d476399ce32fc147476186b62772320cb39059a107c04286408087010c5a1434f869e1d8a197c34f0ec10bb6176832e93d70a8c6c9476394061d8a297ca031ee90d062978f031e390cf619e892d06823a424e3c33d1d19214619e8e8a8a5f14bc502434d9e420d32132c26510a22cda2b8c0b50ae10176234846d00b9265e12c8939049925364cb8b408faf18cc4f543eb84b2057c3f741cf88ae1f5a0c3c41b05ea0faa0c0cb430302061c0e789509227244c59e4243919e090a3c5c94d0f151eae3d585eb0f29187e5a185410c3d1c8e46887228b2b16c453544b38b3a1652256cf911f2612b425947d1889e1f424d6c9c7167d258e0de835f0dcd16b64d68b3c833f067c59f81a512c616b2156c43d06b60b6415642bd914a2cbc15e455d8e5a157254cca9916792bb61398b3c95cf29b445d4ae5914629944764ae195ba1a1256fc44d089e083a56dc7ad0d052b4656b8b4495971e3c34d4ac790ba1edc2ba4ac59e3e0d32561c5b70edd2b060ae8abf80ae1ab2557caaf16892a365368a8d10f52af64f88ad70d0d2abe4a08add0f5225ba556c6e50d512a8e4a08b448d531b2c35447238b621c8a54fca9f11bd14062f485008ffb1ff45a24a9f9162257254ec7810ee92a6613983528ef3015407546df824a04443bc46c18dbe1b023f2c1bf0fc9165e2cb829c9077228c41d4a97967203a45b380ea84bb097412c83c30b4a2cda2e9c5d30ec10afe45282be952b3c1c548ca051e3614ba50eca1d1f25039e59c805901cd141e0108019167a09cc28345c18f021702547c85f106d1afe0c6822e81f7008400f8cfd19f6042c07d8b370d222ce22b8c57111361afa546c17b06f52a2e7538bab1d511bee37d834a950b2ce4216805901d51b465a2850d176a1b6a100c5b7123503e607c86a7166d07ee3628be50da1042659c827301d1040e44c81030212116a02ec45b03f601741004a81967a370c3268dcd1bc526c62d289b094fb2d0c2758497174628fa505cb3719a6282a27ac22309e929ee5a086cf0a6929e63be86e30eed14465a28541035a1442181c167001a0c0c01d8a70895303d407b84a906d51b0e26a86c28c7b37a431e8dc31b9929de22687b294e31ab4107470b8b6a1c2c2ccc59905390ec61d881c9045d12ce2598b4e8b2b1c2c2ca4a6b8e161ba22afcb3d0a96157a531c0970d5d29865018f72949b17bc1174a45968613ac2484a3f968613ac24c44b5896a2d0a3e8c15b0fa128ce2f4889b045528c613e8b508d7b1af45a04a2f8d9a08ba150c83f0be6198a041c08305411af635e8be30d4128b600183d1045928ae08f81fa94532cfc44d8ad705d528965368a5e943f0aec02080e49437216c0158085045928563158eb090c323d443081a5045d216e59c80f1012203a22dcc85b0b71138626884e094272d140df8356942310b4507c09b076515b6344856c941b03d407b8b4e8117022c11648178daa299c3a141f990c6205a0f1c06100b607e20efc1e303be11fa505c28f027e25e46734a098a3a1f9238ac63b0e2a16cc3f4499d848a08ba4b6cb3f15ba25b2497ca7d124e24da3adcb3f12c61ada2e9c92f0eb50d2e4ce892f06950bc617885d28a5f24bc297472d93361cb22eec92d0bb90cbe496832e86a3266c14c83511bf10cf6496833c8e7324b439c42a593360a92151c99b05450c964cd892d05320c92173c299133624b417345d993360a642ec434593360a641a24433853224b44cd843286930a644cd892d06923b0a14ac29913360a52503c29913360d446f9432393360a6419142f393360a64179413f93360a6409f428f93360a64147433393360a641998dce868f002c1a3433180160cc21efc99b125a0a641ef471985e21c6201cc2f100711cae178872a8bef0bc42fb45db85e2176a3b1c99d0ec51d864ce8760869b24bc1a6434f925e3c941a74a05933a) (q (ReplayFast.packedGroup 6 0x1f2e2f786890f962f0412c8b17158e19cc59e480584e6146a33ec70d178e2ce42db8b2f06c2252440281b5034e2cf4434867d172a1c2c41282b70d822f6c5464805978e2cbc4a4836116721c345eb8be317ae2f1c5978c0712920d8459c85b70e1a2924527855913b62d0c26184c5151213ac26f84e716be15f459e853b0a360f8c12d82770862104c11089f5100a2cca5f1c70b104a0adc3608bdb0ada2a342f785a50cd92e5626084b9098613145448559172a15f2546c22f0b3e1a2c4d28a8c97b72d0c26184e907c610c4480819b11bd2f5e5e38b2f0e1a2a245588ab714492cbe59c85b7178e1c345448b2f036a069c5eb8b3d10d215f433e8b89160217045d6855904560adc2044b2f978e2ce438684c517b62c5c5278a3915fa2efc5988bcf06f608bc44e8b2e97c32b343fe4bdf845e1026456840897b72f1c59c870d098a2a245ef89db15fa2f6a5efcbc70e1a13145448bdf15fa1f0c25982b714492f7e3868bc715122f6e2598a2516b617a415b468b8b3e1a2c3324bd98b4a198a3f9c35d07fe1fca5ebc4b90982130c262895316852f565e9822a944b232451247c78f6e1f1a5e9c2310b212f4658b8ac6979f1694536817a979b1c345338b04890f121c5a04bcb8bde2d6a580c0ad16010d5e1ae8356978f2d140d98b4509820d74285853f1685093e1348255049d2f162b686649787228c1d04bc1847209641244bbf8f02167c3a2437588622ce414d85b710d213bc2be86030ab2257208bc11706e92eee20b83f307cd1c764ec83e48d531c7437286a897732d1429f87b3176f07042854bb593b20f9a382c89b0e091a062f98680976302e42e98766975f04f409186b29367069c4d9495b94ca232452f456f92b615ba05cce931d12173474d8b9f142a3b8405c4a2d9dfa3bfc0348a2d02ad2eb62f489189757228c29b4ba996060dc25d3c89b0a6d08d66ec82351bb5165e1808597045502e677a8ba51e163b7405c452186ba148201fc41f007d2e665248a4f0d051a564ec834a8317062c34a4b81859a0f8a4eec36113b92cae19d80c1045d279e39189e6940f27444f3404596ba2d0a012c025008a1ab24f5c02517310b9e17386f4924324745e889208f4f1e9c48c499b84d2092a14cc2991da502e67788ac51e0e29845488f891ede3e747c2872b1f32118c2fb80b90e531ca40b6492d8a662b5c23f44ff86ba22da1a5c41f07cd0a665958cbf170227ac1a5892d0532266c27f8f16819f2e0465f80ce8deb2cac37a4351997e2e041a8474d96561d3226dcb2b09b50b9e65f8b8105cd176665f8b810bb10d1665f8b81068910ce5958b81197e27ac2194295997e0a5231eccbf1702281a191ccbf17020c8a179ccbf05e50a3e65f828e881b2e042064333970232fc199434797020d1a005cb81001636ac6e043df96562e0465f89eb07bd118e31e846282db18f40b64ba596563b1a5d1cb811b4d2e865c08da2973f2cac76543ed933a2d3c20983ec82ff1c845328b1713e223240bf4853962e1f043e185590602297a340c9d110a50e8e1d18680973b0dec49b4b99808a1ab2447c42507c51fe63fc888e8907278c46f4349883e14b2051c3670a19028624180a108fe028c241432597022cac65f83250dea2a2c1a44b9788ae2e564a98b429727101c6e1497f896a09044bf4b91827a263a5c7cde51b5e175a52aca670e2e29525c6cad7167d089e2a582268a7b16dc29e87ec971316dc54187728bc7178c1764b87968a2b6456d4b8390be1e8c3e4421d967a04e410e49c38a7e152c4e18b4495172a2c749463d96863f942a68fe686632e046d3833086db374c31e423986ea2f2c1b64235847208d411646d183661b425c0cd99036a366a3e2cb3d1b8a37443e24b7f87fe0f925b9cb4516e6142a243c48716fe120a272c54309c92df65308f888a6329b42984a0b8c7e177209fccbf027e282a3a4cdb91b9a1d2259ac09b16692dee4288e9e96f3233c468822a96ef083c04c83b289cb11041ae84e496eb2d0453286a096e72eec287413f827e0a3c3488ce88fdf057c3f74b7181061ada519cb45049206240da8b3d15e61a6a2a3cb3f0eb628cc2a34b6f8bd208aa57fc5a70e95208613b88210a35105620a89bb87ea0f9a4cec3f315fd0f461e889bb13392db62a583dd08162cf2507c54b141d284616e854b14212dae1768de31bed2da601e80ea85db27ac17645dd93d61772189c9eb06251cd64f58734857327ac15c432593d60c92173c9eb05cd0d264f583488abf0b7423341bb8abe06ec59e499d933a08b2276c4e909d90b2e16582a696cf09c41234b6580a61ab25b1cb3916c3026c08446a58d4a063c1174051877a01441d94b5f8a7e153434c4b5d859a083c3c887b296b72cdc4e885a50cc52d665a28add12821a6a5abc9ab10f52c6659c8059118127d605b80b30b6e2c62354c9f50d510d960dc8365012e01ba5aacb41024212942424b538c8a3ba2184cde70c7a1934184496996720164076496586f6171c2d1887a82a305444b4896510c12d3628e853f06ba06cc28a44b5896a12dc1164a9d8b5e2a725a5c5b710c605ca3a4c4071bc51afe08c86bf0e91191e32486470e9521c6438886916712206440881a90b303640708858969316bc3c0877286e30dc459f4b478f5a07e2069c07b01a501b659e8273043201b41094b3b9686) (ReplayFast.packedGroup 6 0x9dc43381af0362139c26f834b11922d74012823109860d2c34a82d709d61c3413b8867098a2a244f88ad70f3210242a3869b16262c340f280b90c92196205cc5c9021e17a419d86e90dd6122c3b98aff017100965a084870942267453689650482009422d40b98b761ab203cc2b70aed01166ad82a505460cc45d18b4309d635b46bb866b1b1a2e846de872f1bde0ae401881a7167a370c6e883091bf60c4c19e870d098a00ac28d827709d2219c0d98fd11d26130425c84c315122ce467387630d2218bc2db8b890aa63c4c7be857d15f22e543c0840d0b1a3ba40ab8db900ee373402284eb0e1a2a2431885b70afa0db42c6404596823d9c2438489094a01e41528d771b1a2e846dc8dcd1e260a8c1988ba31b7a1cbc15c833d1d26212432586530e7636bc66883950bae18f41a18de50bba1d047698df709b60bb43a7804480f304340958cd10802176403c8de51bb237dc31f82ed0bba271c7448e9f0b9a1cf45cf874d0e9e174c3b380b91da504ae261802b00ee29b4327848c821b2d0426084b90a5611fc09182f8808b271c5d84031898a146c13b8b4309d61c3426084b909860924132825504b609640b5886708021a540188a6709861a5456b855709d61c342e489f104e600ac16b827710ce13042628a890692107c50283e3149e2c4c1af810d008a1ee41b6840a808b1a6c57584090a8e043c2f4812b06761ba437580c102aa122c1fb86610ee61b5c09e85a70b761acc356804480632d04243894b0832130c01582d70e1a130425c84c517760f8c1af85a514da0be40868bbf024600c40d0892d135905ae262824904b2096c12a82650a3609dc5a184eb0e1a139c26f84c315122cf413988fd16721e042db838f027a152c29d816b06c20f8c20984ef044229320b5c02b098a146c59e827316722d0c13b824909d61c3454488fd0c5e16dc1c78631056e2894261802b00ee299c3be8781149e1754514858d02d609722eaca67005618c42b8858d02d6097229dc4c3005601dc31884e709be130425c8b41090e128444c84130b4a29b41f383c7133a00c2204c0b71489043e1b6822a821b08c4087810d16ba0e3c5d783c288032d0c275870d10ce139c01584c10972130c5448b390c5e18c42db8b890afa1e042c6855900ee0db45a084871132104c1f383f310361694017436d904a2bec5144109967216dc5ee89e3021218bc54f41098c0a19d2055cb17168d00ae261802b0e3a130c0158bb3176901de38e8bb3176900ae5e384c10972130c2628a8900ee0d844a489470056069c59e82d713ba0f8c1ba8953168500ae015884104ca131412440778a7600ac4208265178e130425c84c3098a2a2403b8b9713e2292451b8a4b16862d0424384df09ce128438582b70bd2163c12481a7167a24642ff8b390a3609dc1358a7912ca26741a54077968600ac4208def1ab60a941518331174621246d78dbb0e5e0ae433e8d6d1aee19ac6c68ba11b6e0db46fd8313067a1a9c0d38dc31b9a1024674828f0aa610342eb8de51bee0bb44e38bc70a761efc7498e9f0e7a2ce4262851b11921c2c0558b3d035e06c40d9870d109e211c5e48265098212e42618a8909be2d740848f7d162628e41a58ed309b6175412084010a662b5c4f58076880317bc3fe86eb135a2bac5a88155080210aa2eaced31e26146c13b8a7904d63a4c6f78965177626741fe84ad0baa18fc2ee8e890b9a3a6c5cf8a151dc22e9476e8ef70eae1ba406c8157100a2b5c3e58b40900b3b4c74485cd173e3b847498e9b142a2e9476e8ef71fa228cc7748703158a0d3c3b3833b0bd202e47b387ff148a08aa3e5c94b090d1ba613b85c1045e16bc3b94409805614ec33e86a7034e2cf43868bc9151221a45d685b717122e542be86e90e7608ac1ca89a5166210242e047bf898212e426184c513222d0a353c02b1082099426282488cfb130425c84c3098a254c5a1453b8056210413284c5036a0922283c11f0d6512364d28394814309cc123402b8e1a2f1c26084b90986131433e802b036a069c59e82d717a2242c28d827710ce232438580a1146e0adc5df85e90b1e17fc117833b0b4a141c49640a196862f1c33e802b036a13140d38b3d17a2146c464870d121609dc433826b0156130c16b84c10972137c0848a3906962efc0508ad7178612344d285c681432d0424384a1133a171c2d282f9029a048c050450782461d0a050c3f508060282084ca89144900ae5e3870d098a0424464870b0056291c15b853b0bd209645ad402b96861c3454484c5097213045e3867d0212130c16b88c900562f4445e851b04ee219c124825b15fa141c51c8bbf091a2d04243894b17762f2c2e345078e1a2a24512448d8e162b5c5e1822f0ffe2f645228b6e8057107c59e809b04e6146c58b89db0f2e12340158b41090e116c5a1448d81222cf43df850682132f1c33e84c10972130c402870b05ae04244f889fb15422d0c243840b16da12345464109978e130c33e82d7098a20842f787cb10a617bc20f809b04e604243dd86a70471214e59e87b71782214c0aa8a9b0d692086262867d178e208426182d7100a1c2c3868ac70f6e102c45e886710a628e45df8bde958f2f1c33e84c50e1a2a2459e82730a362c5c5124a8d966a2cf2429c70d15122892402c4c51512292451d88d311aa214c20588051679))) (q (ReplayFast.packedGroup 6 0x2dde5ba8b1716892c3e1418b3c947f2d0c09c8a3e95c3057c26740818112020229acb4114ce27c429a440f939e103a040c08109252af63ac874491d72d143d68ae08d3f16944e88b4115ae29cc35e8a7b11d606dc2b6440f961e2b4c34f42c793a22dda160cabd1689023659b89d1011a0b04163840e8a9f08b419c804f066d11c65a18f7d0912153a1ccc471093508ce1198398846f058c5c74233846e08cc116443781ee10da5d0c12f147d287650e8f90837306e4037441180f60342163c2c708212e7e2258520972b169407e40878102021c19b4179968604bc2528178971f056c1074b778b4a29b45bc88ec96eb0c1c31c466980ae19a25b7c059084a24ac19b4a6b82be09e45354b6d86c222a250dcb390506026c20f8a1a96bf378c18945bd8ff616f218cc319065a0f92563c851158d0a8659b863705412cce09f8b3287eb0fd420983e896bb24e45904b4d9d6a1d325a3ca0b0c9a292a59ac6030c592cce2ae864e9663228c4764305914623da16ac30505a904ae749862b02551fce17e87f2965f0fd444c493780ea24da585c9d10b361192246cb73091a142a1b8cb0b06e12c8e13b851a961722743ad4b07883e0fa247cc939160d15be47c856e8a571e3c502416b8a5605aa580c6030a4d2bfe04880ea8e77178c39d82ec95f716d44084af9967220a448c410d8be2043257bc5810b5226b24d1c3a110c20baa0c5c18b0db124de5318790869b3c1c1a648b9938e3a7a233c3db08cd16be1bd88b90b5e24da46bc71b11ad1e8e2f789a312f91a5634a8b388a1b1e8c3fc87d485cb14cc56b850c855f0b941574a8195020ef2576ccfd164e33ea150cb3713a2166c15049f3977a1432382c9f30e092b6e1478552958f3a7c550ceb514512a6e1ae8a9a86df0d9c1b74a9f919a0fea54dc53f0a152a5e59c85b710d22be22face7f0be91a5604b80ea8b9736bc6db85cb0d292a36458824294d33bdc7854a4d8096116a2fac5f50c5618fa525cdaf068a282c5c985dc8843140c2104a4781b602fc1b8452d883614b22d5c5ab0ee5291605880b715f51f1e42087c6946f06cc57e4735816e1ee4522411b887e06bc08d43038022003c181433d8e6a0cf215cc2b906791ce639a873888c70ae439c42e588c60b923a6cb9f0e9928ce5cf8ee294532e7c77042a385462e8a189cdfd0625275e6c78ba092e315345a1457b8af62cf249fc195145123f64eb8b4487a71f0c1e941278d9a049a410c821167d155e2ab8b3e8983130459c468b8d162cda015c7ad0055106620c8b3e8e0b24fc3824859815e2c02113c227168513960d684e48f4f038c42c47a588762d3238ac0ad15ed15c605885708e0f09c447e43eb834e0faa22ec45708b91aa63d286a88bcf179c3d346818d022cfa11cc239166d1b0638386c0874f0e9c5a1454791961c52121c94704850d461a8854687df0fbc59f4331967228341988b4e812b01d404a473399fa33ec399810a8b2f048c4f34111940204442cb463d90be25c22eec63d0bb9285642e87a3106d24661ae86f28e93378c2f1435192321d22176c35105d927d6409822e85430a8459b49e796822994451853493b710342e5456985ea15a24ebc6cd16b127061b58a9693770d742e649a1968a0adc3cb499d88ae10ec3cb49198e76378a479c16912f922f633e89e6909b2c34534884d13ad2226434800886eb18241ba453b85ba14ea33ec8690cf9214e59c886909dd03fe67e80ff19f520862f889c11359201630487aa8f97227449188f28e4f1c9c1808b79129d1efe591822a8f2f2d1458b80448ec7106c444852c8eaf2d141ae8b7285c30b8459c473b8c9a3712399c005164d1c2e5a281bf16e51bd604d828301c91bce20f83e88cc714bc7c4425d88360bd412e4117822e198a375ca1517491ba674d863e8daf09ac368c93904a51a9e02982cc8d2b151c2038de28cfb1b944fa43b3883e0eca1eacb45087619ca1e7cefd1dfe0f3c1ea8b4e8ce71b445a24521968a14fc2904107820e040a2fcc9fb08162eb415b426d967a09b42fc465d9bf60c4a32cc1af12720b343d94653883e0b3430a464f9b1a2e82325c2cd16ed19265a289f10e6518fe7588ba485c30a0c17045ff85ea26822efc5ff0bbd18e61ae88a88c63156c59e462f9dba3bc21d9c097076508565c5821482672cf40d481330cb5182e20f86148bfb10346dc45d590c62b0a1e8c40d0bad01a677e8eff00d20f422e6c41f0c2905b632e816c87a327041e8457d95223a1c7838e9b1de215967588ba51db9155e56b8baa8763228c5ba4235846a00141d845479b72370c5408dcd171d0ef66fb82ec811710346dc8dcc80a30ef4028808a80db026c03642d585aa0a9a29dc0510671130604b80e4891b115c2c58b4088ff2174433441991462b5c1d044098efa1b3c3a34401962e27c43cb43ef9dbe3bc45858ed2871f024454b436d8e2e28921a1c6390bf90cc613782ba84bb0d741ff83ee8443096433941e58c161eaa0d0cb4111462994571853482d7100c2b2412b8de61bd2087c19d03320baa086c9a3135902e620989ba808b2d1456e8ada8063243c1174025804a2d140d98025168a13041ae850b0a7e2d0a015c1b50f522bb4123402580562a24386802513fe2c5c51240258986011434a84b9098200c40d981a7167a06d45a1802b098a146c13584eb0e1a) (q (ReplayFast.packedGroup 6 0x196615b8a6d161118e65a1822d08b62e82300cf09152117ee09c8283043d178e36a86ba87170e2c59c43b9967203c457f406385d204f446b404180c601041dc43099b6e1f146e983088bbb10c41f445cb8a960efa2a8c2cd141d0ec61d88b4086a304fc3968d770c9e36e41998351032d15365a182d9089a089a29dc2d9141d14ae1b083ff04dd13ce384878689ab2ce42128b18896f156c3c8445f8286052c4d6444593a6268a211c41f059a0f8a206c3450e750e3e59c80f1071d10166e285dc867f083c3c88b6481fb2cdc4e880fc8663200c3c6412b9cfe04aa193cb370bde05aa176c6010cfd0b8622b843b13cd0b46202899885771edc3474289836226fa0f6c1b5137d07460f681d1049109be20f83e884c709640d389ae832f04fc3968d770c9e154c20685cb1b5e0d141768b930bc506064f0822082f704f416f849082f32de42b8822a825b168c3a540e795ea1cca01ec3070079021e5398b30807b021c31c803d01ce115c4ee804481cf039c5a18639007a04b404384f3107205e401e80e7010e2e0c3388b3c82f32ce402c8279085a2db4475854d02f22ce45a18a1f057603cc1b5845b05a2126a073c0e7166e18e45a2803d010e27744ff804482d72cdc4e885a50cc1039e5a18639007a04b404380e70c722d1401e808716da280c02240e79672277421288eb0a9a05e41f8836b01cd04965a28ad708bd013e15b836c807b1c5c01e8125009e2ce413c8425025a015c42d816b12d104960968327166e21045ad85a513a217bc332812509e62b820b5c0f300b213cc5a1843905ba116c27d870109360cdc1b58545067e2832092ca6f09ae05ec3a28125045e2274232407d967a04e42fd404f825a2d0c21c8671009d0176431857480af1354131816a809f04b45a18439007a18e45a2808700fa13cc59e885f0f6e057c570811b0e2e1f1c26b8837166e099416a8197009e015c32c805d03022c820cbc41b0cde0b7419b88c9125622a4474835f0b4e29c201ec12d064e111459c805905c200f20b7c5a50e8900f6222803c82b727442d2816f112a056a0b7c63510821fac500816f0e85056e0cb88ec807b2d0c31c8b45167a1edc59c842500b204b404384f3007a2d0c31c8b45167a1edc096808700fa13cc4ee879902b6133c5a18b39084a016409684f309a2135420a82dd0e020cc4144826e807b2cdc4ff88c101ce15dc020854d02f20fc416e822d007a0cda137c5450845056e59c842500b2058c0ad84bf090e127c25184a509420dac15d826f05120b345924445888a2db445b835f00fa0b545a182dd083613cc5368633166e18e45a28087140620744c78135041e015c33483370d5a2324295445f8f1e1a0a222c15b02c6106c16683e284a323241284081968202042c1412d9682117c31c812d168a2b5c043844516720d842e64445896e115c5028444896f021c3388649167904b620d8639168a2d0456b84b708ae021c29d8687140a2cf42a88683036a117c2798b4305ba113c226813904e2089459e812d04260ce404c833700ae083a29dc68b08be18e45a284b706c225040438949128e1fac34f8b3d034e09c40968b43083613cc16e844f089a152c325853b00ae0cda34fc85f0f6e2c4225bcb410c7212dc31c8b451292251c3f58ba48d171a2c59b42d586b60b52345c9a508bd153e26d874e88bf2d044518a7308be2cdc4e885a508c912de04386710c922cf222fcb411146117c5a188a906b6113c5bb445f915218e45a08361010e19243388b3c881f210c207445d84d2223218ec5c10e89021e0438b1716890b0e3c0874682e305c43a340dd95ba037215fc8a315ae2cc4430859d0f1e29ea0c3c9cb091504ce4e8883a82332f345d44087962e2e7c5a1407f966e18cc420817b00fd020608c897e80ff2cdc4208bc480fb0c1c27980811672016403e845716ea2d1403f8b75162e2d1203fc32716822b5c03f8445140a0d845a1842d05ba0cdc18e818680ff2d145a08ad7167210b402c808700fe115c15f8133168a252459c8b41171e20945ab82dd168504ce1618687140a1a0c22f8971036a04cc419845c888b2ce402c82e116790c9e21c8b42810301f40408445083612dc0af83e307f60b341938abe896f12dc59b88a513a216945368464896f2e541f58b3c8103106c5ca8b3d00fa115c5ba8b45114a13cc5a08ad70d7a02045ca83eb1679020659b88410c661a2c34f8b430a960b7409c8493010212dc4bf80190a9d2e565a18b75168a1edc03e845708722d0456b8b9516ea2c5c5a24b9593ba1a0a34fcb370d3e16943324b77915217fc1fd835f059a101411b80570d5a29b42d3846480fb19c438b807c950b27445ca469593a21694232452b8b4e24ac43d408d968a2b5c295407d967a27745d58b7516ee19245a084f309f62ce402c842d010e023459c805909e610b45a1808706d622a434a8a8500fa02441cf8237045a263c4f58bae811b2b8413c834b09aa2e6c3b0808d05752ebe09a82cc97572ddc5ba8b3d13ba13cc3248b4117562e6c5704bab96ea2d1459e8b7713ba1edc42f8b11166e19245a0841b16860b745bb8b75168a22942798ae114da11ac3378a7d093615cc09e881d12e216b415b4b1190822c425abca730b3a2dbc5ab4ba5928e25245c788250c7616cc5bc87e897471f1c59b4b8f968229cc36489f90751) (ReplayFast.packedGroup 6 0xec20eac5810b5215fa0e9c53f06ed071e29f852882931b640a48624836f2ce42db858082f3048c1e140e180c6228c07087ad0f621ebc3d48b3d058e2cdc0bc80e10f5a1ec43d788a3036a1ea459e82c7166e228c56c86d513e2285c16f89e7036e2bf20bcc1790ae609644e9818907f6133449941b79686129c499818f968610e426287c481c323244518ad90daa27c450b806302662cdc0f780e113a6273c4e4818f01c22b6403181ef114627c41bc88a30daa285c0ed88e5036e273c0f081c70daa17c43ea88450cbe26b20e3c22f1442171442284f6831f21ec44181d315b2018c59b81ef11461b544f88a1703d6063c0ea818f1146018c56c8813045e071c12c8b71098d07565a88a19045e17c40b489ac83a7169c45186d504b20e4426387d503aa2dc441e884515fa07a45a881d30a6213341fd41e183b606dc0f5818f13ea1712070cad900c604cc0f788a30daa27c450b8865166220040db80e1031e08bc2f888f281c3228c56c86d513e2285c03180e101062cdc0f081f5039a19520fac259098d078656c81e111461b544f88a17036e018c07085f1045e28840ed8b5111462b6436a89f1142e06dc422870d0d7d07be4f88b13159207d41e541e1851a07bc47340e183b625f43ea81e9039a0df2031c063128e252414089f114ce232452c8a8280fb09c403e408792722bf2031c6d500c6269459b88490be62b640438b3901c20d645a1894706c2252444281e1134a2cdc05782310b210786412878f16522ab409e8b3d0a96069c10b88e90a0613bc30a40e1934a2cdc4a389490d9a1ebc118859080c7021c59c894714e607140318ab10d9a2adc4658b0880c7228c5398b43128e0d844a486d500c60c3416c844d14ee0fec16884650b3a20943c78b8f08ee22145568b29167a04f42a582e880c7018c07089e1128e25240f082590311078659e8735045608c412c8b1a838b2cdc41c88490be62f740b540e186c2228c53980871672251c4a480e1161616cc2ce88cb08ca21ec4e98429110a10240f08b3910d207141c141e18ab62cf2070c82512921e3c4a38885155a18c2043cb431282251c1b08949083e17341f183e9119a0c3c18682d114e6228c1bc80870b3a20943c786cd047e083c04b83bb0b0a20343604063928e0d844a486d515b21eb441e87eb13e226c40318b390de614ac16b82d1119a0c3c1868a7311460de40438801142e16744918825165208fc0bb820f0c3602542868b3c80c70d844d888b713e225244a387eb0f5a2d0c36a8ad911e229cc45181ab0a8e0ea450b8825165210e4253813d02ee0e9c53e8a8910c62ab42db87f116922cf42dc854b00c60b7c1d5833513be10a41f181e1119a038440649b1966e2c5c1b089b10f5a01724d8cb390b9a0b5c466813289cb167404340e18f5a26c436a8a73075220f456c85f101c202fc2868b3d156613944648a5493632c5c2bb49038b4a240a4d4c0d9017e17042d18744933306cc4d4497f8f6e2a3a4b4ca831691044e38685c10225092e13b885d04950716491837b164e0712092cb45128e04924b3c30f13d5253e15b8b448b8721ec2e186d8926b2d0c21c84eb09f62ce41f8863906d624a602580ec91ef0bf457048f185fa2dfa2f1ca730bc507060e08b44885f10bc33348ed860e14b20e0c44b061a0c3c0e088d08d6f24a449a455f85be157a047cb430872023a064c6b70eb6020c06448e984ee21a410d47058a06183c10b42159356253a109c2150425178e2f18b408ce7234c382450f968a27cc287430593a21694539830488832d14220867291b7227447b48d98fd61d0a345cb17056e1a2a325c54b0c95235e3ee850691172d142258520895f10742574823968a209402247d796860b7437f4519967a008400c81a70a310ed616e83b48c170b34305470b81c2036c4bc8aed1671072620381c9167919b631985ef13a21a242d288410cd91b5e3678a27142d16c611585b110450cd62188335075503962dd85b71116039232cc2a31ab60a92108c0f1042111161ff8444857f0afc5a0431d91b2227446d831c881b232432c4197881a065a027cb17009d0dc659f89d106e10d4612a86d6867f06b450442b181660ac2191c32306a108de11b833e8cf31eb43eb4331908219e2083c0b7020d02b6056870a8417082c198426f86c209ba02ec63300b91c7e38f8afa821b043459f48d195362d12207c0e1148d07ee0fd8b3c835729d4207409583560252426cad5109907964a181e488530b4421443b58a960ed20bec13d02fa1dd2460c70d0b2522a659c8283107522365a1854b07e1218616982e884232d0c22d8211074e217e169813106d5210e536870d091d20ee59c809b163d17864f88b8685db178417646df8dbe08ba15dc2bb1689205e1328841049920465418a248faf2c5c3eb45879672109c30285868f8b2d0c24d8b85092d141653685a50a090c06180822b16f218ec3f4467984ca26ca083c28114da1d1a081cb390ada08bc30286788203040c083810108b51d2e4248816833706640cd88f08e8f1b1c4d8473b860e223a370ca8317390ac637082b08e17234418088108dfb24ec12346bb84b22d72350c43b16851a7e5a2835d0e150ebe53d83af0d411a2e38b896680e701cc248468791f623da0c1c18d03060aca341c97115e6142a334cb4305ba2cea178c6fd05e1))))) (q (q (q (ReplayFast.packedGroup 6 0x175413b804d097e11ac16a80450df901365a184e908720c1c26783070836201c1f14049967210b4026809b0c6101160b380488033024c5a1854b0872263c09e891505ba13a43eb8b3f0836006402f83b5077e0b3420d830700b6011416e805f077e2514041870d04820f9c4e987a70b820b3c13b88690a3101163bc8b3880332d0c2a5870d0836024c27484390fae1a7c00c8b39105e1cec02a82cc8033069c20d8307167e2d0c27482dd08721c04504854b131e07a4054841b16860c1c2a589150b6e2cfc1208439131e04f416e8a0909d22c5c43189b50ede28f4521833712c60f9c3b089dd13c217044e9804505ee0e0c00c40a992c61d844f080a913c206241f384cf048e031c234846d040e07140fe40a983120f9c1238b37015202e42c2401980322cda19bc093168610e42a5835d1232172c23482a700be133c4b189e0853f2ce40798928826b2d0421c848680b32cf404d8833171626f201dcb43007609e41ad835f13d2146a01dc4f905ba2cfc1ae836100b210b401d8279026a2d1458b89f1053e14fc4e18ad110c90a7e3248799036a196a09acb41026a0cdc01d835d06c204d41ae8b45167e0d841af835b08ae0a7c338839f167a13542fc82310236083a19bc457166e13ec24b8b1d09460e7c46e4135968a2c5c40e8b1c80770d7c09a893d05ba016427c842d066e04d41668139167a04bc1ae8b4504f22b04327833900762e8c50f464f826a0b3416e8b3f158213e45b788c90b4e21f209fc13f0c9e275c596820a943309e4123459396e6142c5a084570b25285e505866b07a1283e4ed8b6b077a283620389f494132d0c27487c4940f01643b741ef94e607ba481c849120507be2ce81ee85b7016416d49f59b860f424f9cb3d10ba1892240c4851736120248ac915168527b65038b3e851f0a3c32789d7165a2b6a4f5c7150b210d1e6ad866b16650ae61a382b893cf3adc51449c79d6e28ca3a6ceb70e99235e75a8a328aa7271c2a948cb938e3a82428c8510aa50c4e6f28312877b37941de46598cb236f2005c65900150a8e1518dba8e5b0a8c6de45d78546002a067c0cf0bad15760678db8827f04fc2ae4657827e1cb2147c28f0ab90846079821083ff195c0ff47b3802a1eca1bec43906f9085605b82148b63004c46b43238c7616c20cbc323032d221e0d988868d7f2cf404d8a988c331afc5a24357826a18620d4c357168904de0d48136885f09fc21745e38bc62d02092c0b502490ac605b82b0867f10ec19f45e18bc22d121d1c3a3167120261af8a628f6b252440447958c121ed43ca40ad816202b2083c0b3020d1c7e465871e86672ce46748979066507be41e81ee92ff2c5c501897e8bc32c5c2f046f5883e1bd215cc72f05711ac650180aa85731ac415c49b99506162a4d8c2fd07cd25f645888de8b6723542d949558076057417f8b648e2b0a3c396461d962e27c430e45b38b661c5248ac1391639143659e8dc30c9a14323d9c4550f6510162028b8f0f4a2d0a202c94915722acc2ac8a8312290d161a2840492330d743f248f38f260332472c3ff05fa0f9a202cb470809238647081d48c4f189c037414f85a20fa20a1c143029e1b12178c9d3123105b6178816c8033008400c825909ea01ec0d386568c7b2ce431d863c91b30d740e94399976e2d12153c399054d224659b85a50299221e0da81a712de2cf2436c86d134504ce52782fd061a0c3c2668133162e222c5a1413392722bf40998b3690cb25c429f869a9027112c28a480d967a21a4372838c90131ef45d647f595b2143a3f5cb4315be263a3efcb4917ca2a723d8c265107a0932114c80904522cf23c6cefd13723bfa39fcb45128223aa159ca6705651cf64e883828e2327ec15b89fd17a51bce49c806e8d7709e435d46e9883e0d6c1f146c19132121a35fcaeb17c1034e07880d28b2335b433585908d630c2432e46a58442370a2c1c6a50b0506360c681770ee9086e59e81a70452086a34ec9e916cd030619d80c10b811a6616888868d2f2ce425184a506d6107c076885b1499137e26f84e7169d1a36223805c8c632da419b4453802e00445a2845306a9186609e86190edd0146028849a8c0f143c5a145538e7a1cfc5458e9e841704fc2a94027924e249410580270f1916be46485ae8be30dac19a82d307910246078809101dd165e3c883e28b2335dc327406d80da2cf2064cb3f05d6274c064458584ce09d45a7453188062cba174ca3f0f8a0ba409e85308b03069c12c824c8aff2ce420f8b608a632a24561452b8ee61f7c3ba4529968a2c5c15d43838b4a2b9a17bc2f7070514366e88de682df29b40b744f78efa0aca11ac0ff0469131e37186b089633a4c31586e889572a0c56144a98f6e1a620e3c1c71689129e1ae8361167e2d1458b864888ef0d5c5a24409962e2d121e1c22f0ff2181c3fa436f86de2d120ffc1ff040614cc2cb43bb959e2ba43fe439393a20e4a1d8c5ed04710ea6094822e8707135c4c8437d89ae254a1bcc7110e8d0b2e26b8025099d01fe59b88410b4a03f44e88695072a22743f5807e85530aa41654137823e04da1bbca730d190cd625484ab09622832163c22b13561c7a146c955168507d609e8a7c83df1b5446c41eb8a9627b20f4cb4309be127c3e241e18d2e1a7444841db968608b41f882d31682126c56b89f1096a) (q (ReplayFast.packedGroup 6 0x115c1774475919211d22e1ca6d022516c65a28ae90e7d16be54185ae8aab3bc42aa85648a9b3dbc2a645999d2618ac3a0458f8ba62b14258c76716fa12c47ce82af0bb6125a1a0cf07068114be2978f8a8abb29843b5454d94c23e2a2a4cef71e1914ee77a87548a433bd478645138bae1cc2273c5d70e5d002e005872e89633f4438c44af9fa21caa24bcfd10e511206041867e88e70b441f4405180a22d0a141c54905050b6e27382da83df07bc59f443f88e62cf214bc297168910de3868810866f0cdc59f436386c61eca17bc43905ed038653380e0842b02d410a430b801e16c2022c30b008904de2408b40824b10fc09b40b1816204920f2c13f0ab9074e21b81d3168a010c59f894103ca151c4d04437886e2d0c02c8b38886f074c0218aaf167d0f3621c839189d60f321bfc8c9045e0dec44141d383a611fc5a042d589b61d4210ec2d107fe139210dce7f0435019e50e82d5146212b2021c04300ce2d0c21c8b4108962d1422b85e311462cfa033c043086e2694033839115b21eb436a883d166e0dfc59f8b3d0be609c40d38359043a2d0a1bfcb3707221eb403386d5167e0b8c21b89f106fd10de0338a730722038459f43918086222c5a14285861a1ba2033c04302be0a1413887bb0722010c1428b41166e18cc033439180860a14138815f0f7620e459f40679686152c446854d167222a42bf8067013618e40298061127617ea142c285167d0b6e2a28666812f025c16d4285967a0a143d6804315ba10dc24b89a514da12bc2a3876d107a2b743d68b170e2e23244d082b7128e20942bb89730d8e0ac41c2874304b21f6c2d387d50c360e42257cb41168629b459c8279083e1a5c1c7893512e22c5c1ee860d129209bc16b82b70f2612f42b988a5090d125e0218b41166e2d0c27583cd107216944e88a6d1062196a21bcb410f4a2d0a1e6c4d711ed0a16021844116810a0e14284ae844739fc749862b158d014611682d300a1086e74384b084270f3421b4059961e0162108c923115a2472054cee90e0602a477a40e99dd21d5477a8ed3018d02a646b80a9138d02b667e8cfb01fe1aac034404380862d145a18b3f015a1e945a040ad968a2d0c36a8ae305c21482025ce9311721bc2021c5c31686152c09c87ad167e02b402187c704e216cc02588250d8e086c17140ad967e084c4a480ad1192151c34540ad96722cdc10985c301360d8420f8b430a761bd4029854b1436088c49d85fa80971eb43e3861d16822d0c2d9804b06ba0cfa025c9a10a02140c3c540438cc22c5c0218949092e1e72021cb390e2e2c5c2e1883d0a26012c20f809b050618745a08b430a9604e4330899d0b4a29b43ce88c9015a03f427e858f01d2084402144978e2e27fc2cc42138e2e20f459f85c31686152c09c8b17092e09c43ce88c90a8e25fc34587ab0a06084a24bc5c30c3a2d0459f8b43133a223459b8717162e2ce404d8a6d119213f427d84968f1709c42a58139042502b6056868a8b872cf43308b430b8618745a0878b0b1e2cfa3c5cb170f39163e38b89ff0b322c5c3d687c90f4a163c4a487e111d516664fe82b70ab216621bfcb170f5a2b7430687c716721c5c41f87d90fb620dc1bf89bb0c6e208a2e1cb3d162e170c41e871712fe1e723bcc35d06c228123b6c9491009170e59f8add0eda232459c8b3716862cf433087ad162e107c1c7861d168209e414f86970e2e29b43ce84fd08ae27f427d83a703b604f44b883dd104a1fa42ce88270b851db659c8b37083e18744aa8b410c2a2d0c08d82cc8e8f3a2474d86ea85cf18ac1734661919219843b6472796860b4c25184928dfb376c1148dd88aab02fc06285548de318ac55041d383a62d142f08063167d187e09586f685530aa454841d38366074a239c7fb1601074e0e98b4283df17ac4a189ac83a7299429f835d11921bf421d81d316e611cc58b89f112f6187c1ae853f16e627c45328b1712f62cfc20281d308e610ec24d849905be04f452287470e4e1bc40f7822a8c3f187c59e46fd8dfa27c459f88a30bc51d1e59f85eb100a2be237ec35d11a2143c22b82ef167d1bd637a8b3880cf2ce420f8b390506019a1b7cb4508960dba34fc63f138d19c64e6892511dd037659f894101b9198638b8a6d162e295a063ce87018d197e2fe89da8a272ce420f809b105d0a5e29f843b0a25031e46580c6840b081414b465b872a1d1c500464f968a14fc225851288ab2d0c29f845509350ce646383388c632d0422d81348c1b15dc2028ac88bf3101c5b545f18b4625d2096ca73160a1704096822e88232cdc07884108b9719147748ef081bb037459f459b968613ac04745198c1a034447985a7166113e62868daf06110ea639e83a889e729b45df44dd8b76281a1bbc377168113562f88b42828f19840a381fa81f32cdc07c85ed0cc100fe01f8b38892f2ce420f89c088ff1e945a1446d8e1211fa235c83d09e511a616883e6885b057c4a943ef912213721dfc45d0a350ed63ad865f045d0e7e29987f48673225c3c5433793a2155a16acf9114463e4a154cee907dd081e5a680a90e9907f63358adb07a1031e55089e701532a2c74d40938b3627b202fc2a913c1016e40383e2809b09dc431824680932d142a1869e80332d0c16e84e9060e10e4504801908b601242a5898f027a24543868a830956) (ReplayFast.packedGroup 6 0xd7454181cf1182234c4dd83750c29045601c8b45167a03fc0d98a8308ee115c386858b11162d0a07fc03916820f545a140fb96be283418940e593a218bc40d831d14761a52056c9d1083204b201cc039162e2cdc59f88410e3e2a14206406795061c343ef4041813603943f387e307b100e6499817100822ce401c886904a21c3459b8b3f01f6010459c80390f6a21a439a85b702e2219c3f885b715ae2a0c4f88b13161a293c2d985b9104a08ac44d87ff076900e659b80fb00721c342e482650f022cf40d38a830e0e093201cc70d166e2cfc07d869705fa00e407f86cf0efa0aca01ccf7d1dd22cdc76980fb02e2010459c8b430b6e2a0c5898b0d147216e40568cd10cae36bc15185fb061237bc32e8db71ada356c105866b141e012c7498b37167e1a5c59c869119ce0d143a38edd1b8a2cf420382e70df215247898ac50572166426d853b069e1bdc30086630f120bf40ab86fb1ee23e147cf811504ea099c01c806707fa0fea01ccf990bee00e4157849702da1e947b24115966e2cfc34b82fd07f604c41ad832914ed03fe56b894100ee2ea2056c6cf09ed010659b8b3f01f605c410d804110d209443da88690b6e1a5c17e873500ee02b437188e2815b293c2d9822b127e2912020cb3f01f605c459b8697008203fc59f8041166e03ec34b82fd043601dc05640ff8b9a201c28d82771506293c5288114815b2b5c34b82fd05ae2ea42e688070a3609dc3868866808333a459f80fb02e22cdc34b8b431e263b4c66886571b5e0a8c2fd83091bde19746db8d6d1ab6082c3358a0f00960ae42cc84db1d263ba402085cd015a14ec4038ac50a360d3c13b8251167e03ec0b88b370d2e086c5a185cd100e146c13582fd07f60ff45dd827f095a09dc3358d6d19a2356c1058daf1b860f441a48f130bf636dc6f78a0f1da63a4c11a87471dba3bc47be876714a2219c0ab8a950cc63e7425782af092e17dc7cc8f851ede3d9421c80fe84a329444b4404184e605e4020421b967e2cdc07d8697167a09cc2b081790ca5077e20e82da80832ce42b0804082f3059c28d417181f627c421b4131967a069c126824713c2258c04c81d906a5010659c8273034e152c20f8b63026a026c1668041010a13d410f81310c8103ee07d8932826b2ce4139883a815b33a459c8cd1166e22fc2908ef11dba1d1c056834482133df40258e9311723c4c7b38e7f0436187476e86450ea229a42e98ac516821e940e940fb968605e459e81a70e1a356c2038dc501f62ce42db8b4108722a0c7698def167e2cdc2d28a6d02e2042426b82fd07f60ab419483fd07e60b2c09a880713c2128424f80990dce16140ef8352821323245368b370b4a2cfc4e8862b19a2195c6d782a30bf60c2432e8db71b9a2dac0258ce716721a446b682950d12282c7448e931d361bac33582e71dbe1be42a485b709122a0c78982b90b32136c73f847511761bbc21981570ada158c1a08327102e09dc08487a5053105e659b80fb16721a446738b411e263b4c6f78b3f1b5e334454b8ee90f4a21a45a0848915063d9c32b82a30bf60ae4184865d0b32136c7498d6d1ab619ac3868197068a1f7c53c8f7d00963a240ab853b1d3622fc2e986eb158a1d9c76e8b7d1de22a5430d40fb968210e459f81791e263d9c07d8ee919a2195c6d782a30bf637bc15c83090cba166476984db1b6e19ac6b68d5b0416283c025853b0ba63a4c45c8b410f4a122421c8b3f166e03fc73f821b1d0e02a476e8ac51de215741288a951ede14bc30d4179967a069c13980a1049a1c9426684bf04ca0b5c59b89d10b4a29b44648bcf09e605e42e785ef064e05544d686b9114a24b2128ca6d0b4a2744541870d0fbe15e40ab8bcf10ce211c427886b04a103ee5418b3f166e03ec2d9867d0f6a278c2ac897d045503ee6748b3f168210e459b80ff167e191407d45cf86f6236c11740ff85fa17341a5880706520b2a07dcb4109123c4c7b38cd10cae36bc15185fb1bde0ae4184865d0b323b4c26d8db70cd635b46ad820b141e012c3a885d31efa1d9c4648a6d166e2cfc4e88a830e1a1f7c1c186950436229476e8a69158a2df43d2861b152a1be40958345046a03ec07f85cf07a218c45e78dc3097e079a374c40b12dd18767898b4109123d9c3d2861c8d57232448b461b96823d9c244861a8d2f228c53986948d1729b434a43258d220c92344c66b07a119fe24582ce8797299c1e5453d94ce1c3452d437596722a0c1ba885285cf3a4c17344718a7a2ce211cc68904710a667be8ac50cc63e7477480e905320d3c7b8876708e105a60b481fa82e31df40b887748ccf3c4c2c746618e3e2a0c58b804f0c6a15d2317cb49146a2efa11acdaf141608d41a245fb8cae1642258c21b0c5d0bee07b8b3883a73df45a18b411ece1224258418583a62d045a18185087217ec5a2893283a7074c2fd8b45167e0bec0704185830a17ec5a28b4103a62cfc17d80e08c373dbc7ce847188e212bc2fb8497055d06165a181d30c3617ec5a2893304ae13ac08d82890a361e4413d818507f614c41d3465b909205ba1c7cb39083e0e3a038c939041e0b3403842fb87fe0fec17d89be84af095c4cd461d9d0e03a4054858e8c372324536816102be17ec5a2848f150517ee0e9899887bf0f7c54a45e3875a3ba22edc9d31035175e4b8849085df))) (q (ReplayFast.packedGroup 6 0x16e09880a90322041c02d81c5167d016e59c80a1083e133402d4107968a10dc5898b370b4a2324536867102de1c3432d87830c2e21244268b3d0f520e243fb869b03f60d8409d81a1167a21242918a83119216dc08388690556065448e41a19672107c239813f029904265418b3f0be62b740844191815224cc5a24131966e1694424813101522d14536852312ea056a098c093026202a45a28019150623244214131967e071459c8def1cfe334432b83470e5a139c231850d0cba214476984db166e21242f9816b01522d1456e8b3d0f5219ac2d28d5b1dd206847b38f13109a00ec3868a6d0a4625d46b6865b02ae082c3c1874f0bfa174c54080c7117e2b140e98fa5060e1cec16b87790c3226b4589819082532cdc42485a505321cf409f8130812f2d0c7be84890ece186a01dcb37109200ec4648a1904361a640b08159179e24f4094809683ff16ac1b441a192062cda049cb3701522d145a089f1012504b60ff8b3681272d0456c8b3f0d0217cc4e881a112921b2c5bc809315c9045e59b8b3f02b617cc4e88116825329b459b8849025204b208ecb3710922cfc2f9816b05c626b408e8155145d07fe2f68238825b2cdc2d28849070604b2054c0a9168507662ca822a82b72cfc4e880dc81531e940544109967e27443da88bc81532d040ad8b37015204220c1cb3712460dec2b683b0820f041c5ea4109967e17cc084415b82b61d5c29f8b4282b72cdc5a08697167d05362d283830b85051e3198622827f2cf459b85ed0ff6051a098c11d045d04b611785ed078d0446114831082132cfc20283368153026459b8697167d028e6ad866b149502660018b450366000c5a28b410a3a0d74303407f92c602640ec821e80f313c41414059823e06bc3594003966e169403f805901522d044648a6d00f214143e38717167a2d0c13884fd0272152c0d387270af6000c0518b3e80f3016459b807f004e02a45a08b3f00f20bf40af837d168501e65a182ad00f208f43da89e9167a09c428d40a393a219b42e7407993a21694388807880ff2d0403f893308722d0a03fc02701522d0458b8b4302360ab403f8939059a271430a831904aa096c209841d1132121c194831507f501fe5a082ff02ba0fec28d83f307fa0ca4196827b04d21b0202cc059166e1694420807f01461e74464850514da27f44fd89ff167e274407e8665029a04442e740a38152009c5a18b4108720e4203fcb1700b101e653688c914a622cc03c824280b302a40138059168501e644a868680b32ce45a0811b12120574305402796822d0c1ea802700b22cfc536807e804f334432b8daf025a39fc6f784630546356c09f83090cba21445a080a9168601640138b3f1b6e3b4c26d8b370f4a2324132868b053216cc44a8131109e211c03c8b3d1b8a101c09c89b30a9637345b58fa5163a042203cc40b013a01e2013cb37167e274466886571b5e04b473f8def08c601645a08b43091202a47b382a31ab6169409f83090cba21440518ee90f4a056c5a08b4300b22cdc3d285a5167e27440548a6d11921a5443d83950f9609945898b0d181e16cc09889b3108e2cf41ed87b5004e102c11586190562255c4af89650ada2cd20adcfa511922c4c58685b314da099c09882990856211c31483db02b625241408ed3091e136c4828f7d0e9e088c45f866682b71e940ad8b3d04e2069c40b415b88161862051cb370b4a2cfc4e88059128223241328b13161a303c23a8a6d151a04c414c842b0ce2211c30983c107b62b341b889ad110e020c2f481ff050208a40c1828a80b32d0c5a080590f4a2d1202cc05901462c5c4648b370a0a16944208a6d0f3a27fc1f789d1167d016602c888b1685016659b8b3f13a2028c59c8b430152169442081ab11922c5c282868b0e2e29b421583a90ce20fbc44a815b064e1a8c31b8a5f088e29fc5a88acd00b20e2430642a98f6e217433040a3967202a45a080a3126602a44858b3884cb232459b82650262225434540a3968a14740d9890902ba056435080a2844b2cf42a582248533169443e42979682135c31842959b5e356c09f8db705e636bc507866a84cf233c1c94131966e27442d283c70bd217bc1408130843700ec44741719de218ac2b2413194da2f3c1d44097967209e404b412d8546139a08ac5c10ee502a60988b41088202a45a087a5168502a613380a9167e0a645a0813116860a5459b87b510d200e42db82970ee200644ca821b022902a60988b4300720a647748f1304ce2cdc3488ed319a2195c6d782a30bf60c24273866b1ada2d046ad820b1b6e276c07d833d052a39fc42884db09122cfc7b387c7052e37bc6738f7d0032283c5258dc31d0e03a42fa88cb0ba63b7405487671de22b145be861b152a0aa4096817085332cfc0988b3916822d0c14a829780722cdc39d85a513a20c1c3b088070e1a10941838a6d15062324477892b120e00dc02a82cd12720c2c09e835716460f6214ac039168204c45a1825184a20bda133cb3d026200e400c8b4084a30c1c20d880707c508d621282dd0aa1086e3dc880c82df1c34423877f02dd05c66688b371672339c192416d9b5e04b450b40798f6a01e2098cb4112662d1428e835d052e2d0a096c6fd15ea28b208ac723048608aa07fc37b060900e608a8b37167e00e407f8697025a222c5a1412d968a) (q (ReplayFast.packedGroup 6 0x2cdc59c8b4515ae25042d986730dd101565a28b430102000c02a8b3d034e0284139824d03ba1afa050cb39167e2d1404081c5000502060128b45004e0bd40508b370ad227644478361167e2b5c2078b0300aa2cf4139870d0b820acc3678ba9034e0202050cb45004a2cdc59f894115ae1c3458189d101d20cdc056898d1306142202ecad71282274445189590f46232407f4055804a2d1459f8055155e000a02acb3f004a2d144a08ad715e61ff40da80551672017459b8027160615a44ec840f0b821c3415986cf00ce08ba040c8170b91015659b8025167e2d1456b8af312821ff43dc87bd00a901763868a67004e0bd459b842504f22ed440b89a9023101563398bd4809b013459f8099004a2cdc5a289410582274445180a0806f120c4588036809b2cfc0128b45166e2b742f9894113a229b42d2810d0676044a01bc31b03b100965a28025126500ce541870d0e6a15642d04025809a2cfc5a18b45004e2cdc17e82d700ee009401382fd009a107c5a1805d167a284404d8273100e06ec11a8055006600dc19089b0804b020459e809b04e601f40dd896d004a037c0408b3d0136152c01382fd168a0b5c03e82730bc202a206fcb4109ae10e426781670c15020601382fd168a0b5c06f802705fa2cdc03b8b4505ae107c4b68615100e039420f802705fa2d1416b8615100e2b743d483d7150619242f08a3901f210e45a289f101022cda07ccb4513e22cdc01382fd05960202072cb4108720b2a06fc0990072192458b890a8103242c040405d804e0bf45a28b3f009a0b5c20f8b431506017416e802705fa2cdc03b8b4505ae2b744b687a907ba037c01382fd168a0b5c56e87a907ae2cdc4f886491472094410d808081bf2d0421c82ad0596201c1d989e080bb02643248a51162e26c439d8bbb06be201c28d827704d609fc02e8b43063e0cac2b38037006614e426e813d0fd501764c8844f15be01740198321006d02063d48add10921b543ef85bd0b060b8a026c0f901322ce45a28b3701be2cf40d3804d01f22cfc59c8b4501be00bc04c404d80722a0c2d98623162e1a344698400808b2d0c216822709a613641cd83ec805f2cf40d380e5004e0bf45a1841b0b6e006427482dd0a961c3453389f115ae2cdc54180fd089e1134265864b00ee011402681e712d22e242558173027a089424984b501021af439b88a1005e08ba07ecb4309d20b742a589870dfe04f425585d504ee05e404940e5807a188a06fcb43167e03e4386809914ce009c17e8b4513e22b5c59c8b370f6a21a439a80e501f22cdc59c8b43167e2d1404c802704a216dc06f40e5807216dc2d98559079a2094115894d11361ffc2b886cf0ada01dc29b83a1127e17042cf86470ade174206fc735167221a43da8a6713e22b5c2d98559104a08ac4a6857111361ffc367890d11fe1d6c35e856d084e06dc06f85c101c903e659c81c5167d03962cf85d0803f007c00d8b43025e166a054cb3d034e08640ee824c80fb2cf401c81a700f901fe36e854b027209c403f869c810b09ec0ef404392120564329815d1211009e01381b3168a2cfc59b89d1004e23240d3804280db277c1004061967221a430184ef07c5010e59b85a508562cf40218849004e06d4536884d02de0534338813a80bb0154049404381322cdc34b8b3e80772d14083868e804f009c0548b451265009e01d80a9168a2c5c59b80a9168a00ec03680fd00862cdc0548b450076047401387ad00ba1c242d2846b168604a441f806110ba15fc59f89d101f20392036c2a9167901862a5809b083e2d142bf81350d7e01b4030822d167e02141cb89d115ba17cc1b086b481fb02a45a2803b166e1c7c08e8027081a2cdc0548b45007611ac41f8635022d010e59b80a9168a00ec38485a5023a009c235804301fa1eb441f812d027e18d4579885d026104fe5a18833025104c64648a6d06f22efc3a282c70ea61d743af8211078504b638485a50aea29b455e412981522d1401d811d004e2cdc59c867881fb04740548b450076009c094812d084a21741838b37107e11ac2d2870907c60f1459f836115ba17cc150803d01fa26b419d816b13da055437286de825b04a4054803b166e2ce43e38b448253047459e80191681047659b8697167d041e6068684807700ec59b80990d2e2cfa074cb3f15ae1942050cb4515ae25044c582ea8127106c5c0405b8a8a1b0a01dc05b01522d144fe89fb0076024c49980a1166e21242918a6d0b4a2324541858d025a060c098811281432ce413980a1020e0932049c8c901522d1459b884d167a05bc42485a50e1a29b429187450ce20be43c18389167a2d1459b87a911922cfc3e989d1025100ee0548b45166e00ec424870d0a4613cc0ad403b81522d14049803b003224ca01dc0930152016c6f78e7f19a2195c59b8b3d1b86193428984631ab60d1c424866b0e1a1cb429184f30a1a197442880e9166e21243868a6d0b4a1d140548b4500b61d643a9813f00762ce2074cd6d041617f45408e871196081c0c88b39167e39fc0748b4309122d1459e87a91dd23c4c0ab8b4515ba2cdc4e885f31efa27c47b38e7f1da6031c45f858f1f4a0c1c52482d705321cf4595811c8323071459f413f967a1ea439182b70bce1824554862482770e2409f413183362482083cb39050a201c4f081f114c5) (ReplayFast.packedGroup 6 0x3d9c7be8e930cd63c4c4d283fb0ba639fc11182d114da18ac08488bf0b8e334c562870b023317645be87490159037e5a287a9030a04d42618b3f15ba040408c80df168104d65a287a9030a2a0c59f8add02322ce420f82d700821ff208ccb45150619f42db81190ffa25244a38301034e2bf206fcb390afe04d407880de824b049425b413180c62cf41108063167a2d1459c825903122c5c358843682032694070407f968a2354469807e80c72d0c541870d00c60404098835d0a7e23240d985928263018c499408991921ea443480890011040603189331689037654f85a0813704e45a240898d621f3a031cb43030a059c0b284cb099a131404d836700c604c429f83551772193c1cc81c305b20a344d28455054e01cc0a08089028a0b2415e4063813613345a187a500c5026e2668b45100e232404d8b3d134a0fec1f182d1167e10c4480841f11022b7449380dd1096239a04dc807098a13342658b43030a2a0c386854b07f602e404d83e300c6100c2db8431083a0eac16f818f03d21c0424885310202097c2c2813d02fa17543c28205102904e63d68b1703f2280c3cb407f8d9a2e62018c07f006104c65a281bf06dd03262d380c8825b16ec2db83e1167104a646683fa82071e1c081886681f31a94030408181022ce43a486a501f1045e6f78b6b0252018206ecb390b6e21a43d487fb036e16a430188770c5a2bc408b4063934a018c1fd40bb8d32037204dcb3902ce201c2bf828501362c1c4f0893b01761aba031c793167e2b745a08b8f14e6018c4148655083217ac4d582be8187026c20f856102ce04b40f581bd12c6030c4d7412d900e1e7a094c2631b8504762e0822f02ee0b3a08cc8690fce0f6208bcaeb0d25011659e87a9008a08ba089c60f15e6230a086cd5b03f9041e7748ed302e21482081c2770f6103f64348a7903fd03e659c8ce912f21762074c5bb0b6e0bec07540df9686116c21c808f10be1f12063c13d011d02b62be809681433b4c06383b71da62cfc45f85210aaa055a03fc5a30f02229c03f409995b600ca022c43f008a21da045cb4309d2188203fc5a3058501f659e8869052501e6434886680ef215c24e406193d635b46ad866b15b6022a02aca690b96152201ccce71ab62b6c01c404592e22e4201cc3d10cd500de2e085a30ba1002e32c800a8067197c2fc89f5077900be6e28b3d080e144a015c0df16a603a2001cb43000600cc59e8037089606fc0d4803700062cfc02a809915ae101459b802f160623b40018033167a06b404c803700562ce459b80390b6e278c050402f806e00cc02a8099167e00ac59c802f00062d0c01b844b00662cf41ae87e50a2e009c17e81ad0a8200e403e813904da01e40224055806e000c5a18033167a15040df835d1026009c17e8b37167e101403b896d00aa01844f081f712c5018659b802b167219e40198b3d03e6062202eca83169500de386803300060d7459e81bf1686150401b8a83091900de0018b43006e1e945a0403793e2017456c8003166e0d745418033167a2d0c3a58a670daa14f42cf82b316262c345598ab5167e17cc171833f006e160a02ecb37000600cc59e802b037e2d0c01380610132299c019802b1672000c5a18b3713e22a0c2df85a115662ad459f80fd007201f428185010ab21b2402e820c80c3114c1ae86150862106c01c807d084201fa021c62b015900ce019800316861e945a0403381fa2cdc59f8033020600e407c802b167221a4001835d004e0bf43da84050d5201842ac8b3f0be61c742b5804312b9040e001835d168614fc01382fd01f2112c59b802b167213ac0af88f709b2134c3e381b3049e204c28b83ed04f6091a019cb3f01f22cdc0158b390f6a00ca07dc65f01f503fe1d782ea81fb000c01382f50a5903e65a1888b1686000c29f8a8306ba1c340d9848c81d31d3429d40e589b614ea06fc74d0ea102b631f8ede812f025c5a040a9962e2422040c333167233a44bc81e480ab00441b1404d85721662021cb3f15c62e9a01fc1c70b2500ae00189bb004d009650087be80072d140018b17168a00ac04c8b3f004a000c4a089f10f321f043e18a670ab22c2201bc819167e061c060402b80062d140128b17167e250439f85b10f2e2cdc41f87ad0e422c5c4ff883710aa2bbc59f894115ba17cc5418859056e21bc17689890eb61ad44e589d5116a2d4424582c5177e08bc0cf81a3050d00a61dd8b448007009c02a80030052010c01c4029967e2d0c0018055168a00940138b37155e2cf4139804d0f5e00ac01b809b007e06ec014860a809b2cfc012804d168a303c56e8b370be625045ac898b135900de18d8559006d01763a982b280072ce459f8b4500ba000c56e8b370be62124012831b1682250404081a700aa278c0268b43181e16cc0568b430152009a056c70d0b6e037c469855911fa1b341c286c712e202b206fcb390b6e2a0c386884913c6120c01b8201115e1ebc1c286c70b0e0d6421a813d11d1017659f8b4515ae02040d3802500aa2ce44f1804d166e303c2d9867301be01740408b430152009a02ecb37167e009402e8b4481bf00e438685b70636212436a85f311fa1b344b88b29015b0d6409e870511d2109a054c1a7055a01fa050c70d14ce2ce41988147179a2efc0814081804a2cf45a28b3f01022abc0014081804a)))) (q (q (ReplayFast.packedGroup 6 0x2ce420f80031686128424f8061027a0a3402c835101822c92030c49f09422ce420f83d90b7603b4135894b164a09f418680bb010d013e24c849b027a0b6403b877707b2021c3c185b5025a2c5c1b685c5009e140c5548a9312ca1794031405180a2090442d83b904ee09ac2dd88670a560f640308029045e1e1409e8b4112620e9c23e85310426252a028c70d12e22bcc5a1800316722cfc20f8259045a014416988070936092c251886701fd041e13f81de8207115c26584c90872113416b8b4114ce02040618231010d04067b38e931da601245798ee91efa39fc1db85651de20d345be80971e262a5207ccb39000603cc4b88af3009602b43868a8316862cfc20f825915e22bac403835b0496259c43382cd010e24e41a880291682141c09e83570b7603ac1cd849b113209f405d40ad9672107c0018259168613ac13c838f01f22c8414f80ed035e1a9c028404b80062cfc122804b003e03fa025c24500062cfc0148af31dd209144b8800316722cfc03381571da619a40058ce9014e2bd46d78d5b051e19ac6b68adb0cbe107c54180411b8601143a4804b117e0a94151830909ce0cf42cc854f1d2601247be8f67065e3c4c4d28ac51cfe2df431580ac81ff2d04014ca671146232456b89f10e1a10dc0148aa5088a0fea07dc4bb09720e9a07cc4d50005039e37e80e681c31bf40e4881a81bb2d0456b8a7301b9037e1868a7681bb2d04451886c81872d0456b89a507f60b445c788a308ca20942d1841901fd0306187830d12721e44166807514c502ee0d587090cfd02ae023822c814f36bc38a82a313d60c246b68d5b0cd62b6c07d409b87d6370a044c8250f31020658b8798808f0c3c0b1804680ff144c273864d1b5e0a8a030c76f027a263c030406381820fda030c91d02f61dba02fcee9152a18040b6861e80932aac5538b430f4a2d04541870d12b501166b6810c807f0edc0834035848a05cc0e585bb0a060e2a018c3ff05fa1e7a014ca8313e226e4099895a804b16dc100844911c21fb200cc8c9150605cc370400b830a002c386826114da006426382451506040c03c88671192063413b824b0b7600940d98b3915062d1424784cb099a107c07684c1100e017c1b540258016061400c870d020600940d98b4480330614005877d0e1a2cf400c8b45037e11ac130824d135e09dc5c48b3880332cf40c2800b0efa1c3400c81bf08d60984104824d167209dc5c440258da62cfa00ccb3d167e24cc005818508d61c3413081890da62d0c2a5877d003210e42668167098a00940618a8316721c1c01a824d027a0a3449d402580161df4012859d0a462114425894115ba2a3403f86cd024e00a43fe81ef15de26044c284668017002c5a1803106ba232412e853f167e00fc59f8a6d0be21c3456e84050176012201fc7630eae143c177850a80632d144998045167201845a2800b0bfe106c59f80e116822b7401f87a914da17c45a182dd0e1a0c1c27488b708720b5c20a866f0e02201c1ee8b9909c210bc248890f0062097c09e87f908be092c293404580c22d1400585ff08362cfc0708b4114da17c401f87a910d224cc5a28b3f15ba2d0c1838439008a19bc5b68b99121d01865a2800b0bfe2cfc0708b41003224ca01fc00b16862cf401f8b3f0bfe03845a08019126501264bb88210d3200c201fcb4500920d740df8b4114260e7c36a82e1167d009653683168017002c0d9800b06ba23245a1853f15061c3401f808100c22d0c005853f0e1a2a0c1ae88c9007e018c1ff802515061c3447880dc804b2d0421d88d9167e14cc202802505fa02244dd8b3881032cfc07087a5168101860058b4315061c3459e81bf0a820d74464803f00c22cf45a181bf0a821c34541835d119200fc59f810108fe2d02030c5a10f4a2d02012cb3f080a23240c28a830e1a0d2459c83f90b6e15ac57b87ec80172d1449981850e1a2a0c09887df0c9a2d140318f7d1d2635b46ad82a50b22002c32c866b01be143401288cd0992130c17e830d061e39fc31587390e82018404d8ce901f22d7c59f8ed3155e04040ab82231dd23d9c16a88bf065e3c4c5628b7d012e2a547788565076e045c040883d162e285466989ff086d026e5a287a9030a1c3443484ab027a026c33b80ab010d018674981851ada356c15285910cb2018c09880df0a1a002c01282fd1cfe1ce43158741098613244668dc3168a1ea43868a830fbe19347be8b430cd62ce4673886900c212ac5af813d074e026c4f18ee91e262cfc76981090202055c1118cd316823d9c2a788bf094a174c56287330231026e54188df04020b7c2eb82aa804b06146b68d5b054a164432c80630262037c2868b450f521c3454187df0c9a3df45a18e93001619ac04d8b3919d2107c07c8b5f167e3b4c19e8599155e2b74080815711920b5c7748b411ece153c21c8f13134a0fec14283e30ba639fc11182d106be29b431588bf0b8e268c56282590ff6117c44a8b7d0496025c1fb8a95027a1b9477880590aca083c1db8231022e02040128cd281372d140318b43167e2b740808b410872232409a82d7013626941fd80b905a229b44d181d10a362bf4452827f04d6075c0534135830a1c3454181310fbe2cfc0ab8aaf1dd23b4c6b68d5b054a164432c806301be1434005864d1b86339c0308b5f067a16642a78b450202) (q (ReplayFast.packedGroup 6 0xf943c8823d00ea06e44a6822b0f1e26dc28187ff02222c52031cb410f4a2d0a030cb3f0006036405f80c5134a0dfa028c003004e2ce4028404f809e2d043d28b42809f013c59f405184ee218c1c0404f8006269434b4027809e26ec013404f80a20d740278b41039e1c344dc405186921fcc0278b4114e629ac028835d03662334187830d00c22cf443c886700c60d9422c8b430a7e145459f85331146101417889a280c707045a14061812a0602028c7250e1228da027c7a5168501362d380ca80972d1400382ba808301045a24045905a02c431d403d82ca06bc01e8afc8083001c254403d968a05fa01ac1af11462b5c08d87d1024614d2018cb4515ae20945654029927228ac107401f851e35b43358098800f24cc01888c9000e27c4014803d006a0c3c118801f000e299c4f8800301862cfa01eca830b6e1c3443483cb0b721fc445b8b0d071202740364035967e007c0af800714ce27c400188c9006201245f98b8f006a0c3409980870a8e022201ac3fb043a030a00fcb43010a057c014800714ce27c400188c9006209640248bf312e210e402b83cd167e0fd434b8ad7006a2d0c21c815f0006002c12c830f003e254c03d847b08f2078c28c4035806a0c340998045010e281413487170a8e209444c81f5041900d60018b43023610e40af83e312a611bc46283c9041e24e41d280750d5d00a60038a6713e2000c464803104b201245a18af115d62fcc4b88361100e0d6c25387a1010e2cfc28d8231061e2b5c3cc80c307f626941eb8b0d08720b4432a82910aae2b940e688a302a2169c02586d712a21ab2003c003119200c45f98971168226945368b3f000e08fc4fe82b100520d7c1668791134e2594120801f150619f2014c97115e600c45a08003167e001c389803d134a11d45f989fd0562055c05b80b3015e29b43158f13119200a40248ee9006a0fec1f182d11da603844b2870b008237bc58b840c803f2d0c21c801f07e202aa020cf670006002c6d78d5b054a0a8c673828f0612139c73f87391d261d042a785d31efa197411188bf158a2df404b8a951de215941db829516d6334c43f809b06e900d60018b3f000e02cc057830f061a13340438b170819001e0018af3168226943158e7f1e262d0c21c8f671192002c6d78d5b054a0a8c0148ce7051e0c24018825900923ba47be8af115d62fcc4b88475000e2c5c5868a51154a37bc01e865d1d26013401a8807111100d63d08afd031200240d781b11b862ecc166879110fe3b4c337822301c203945b585d3076e00fc2b28ac51de22df404b8a950f1a01a4023804a800f000c5a089a5168610e4464803117e6001c1188547006a29b41ad80df061a22941fd82d10ae500d60438997100e09dc0048aa9086d001e386800316822d0c21c803104b22bc45758971000e0b444e489d1139e0fec187830d099a1e84025811b07e21e44038804f0c71001e4128003168226945368b43087223240188bf3006a08ac028800702be201c0208888800f08f40018b41134a23240188b4317e6001c187830d0f22021c08d8040800f2a4c01887b519a6000c0058af31682269423a88c90c5636bc6ad82a5054600a4673828f0612139c73f873912e200f4749874114da3c4c7b38ee91da6243c030800316822bcc76980310f6a334c00589a508ea2324070862b1b5e356c15282a30052339c147830909ce39fc39c8e930e8229b47898057168610e47b380491dd23df44b883eb010a007c1f88b971b86042c268887f019e0bcc5af874904460edc072803f0aca174c5628ef116fa025c54a805f1dfe0f3c6f7800703561e5404e896080c335b405380790cd6088c0ab8aed01ca22fc0cb85d30201014653688c91611013e03a80a48097122c5c4403d8006015c5a1843904b20b7418388b7082a13a44c7808b0e02201c09e849f0f4212ac01e83be806b27ec52f8215032623ec47a4029800601245a18bf3167e040c5f98003167e09640248029008a0b5c01a804b005225c45f98b4300062cfc464841f0062096416b80350a36094c0d781b1134a0a141a5820f05a2259c02084eb003e014c04881da8097146c0408b40808b0c3c18684cd0da101062a38a6d162e11b4584840d12ca280c2ef4035883e201c1f1402992e2000c59f841f006209dc13c8a830b6e1c34561889f027a00a45a080350082201c1f14041800609dc13c870d15062b0c09e803504d62d0c08380590006015c20f8b4301720f8c44c8993059a1264169838712ce137c2928232806b133402c80c080632d0c59c803117e62d0c0018b39167e0124081403180622fcc0018b39167e0124201805704de2d043cc8133069500c6083897115e62d0c0018b391da62cfc464841f001636bc6ad82a5054633a4147830909ce0964774804b015a35b40538067150619ac3868adb067a010432f8dc3008a00c427484c3098a16641258867145a00a42a78f670c5600d44d28002806b088c33788bf01c20cbc3a48100806325c4579804b015a1c3454180671686000c59c8b3f1192107c0288b3912e22bcc02580ad083e000c54180410e1a2fcc59f80f301f200c44b880350efa027c2dd852a806300a45a08b3901f2107c01884cd07c500c60018b3915e603e40188a6d01e625c402580ad083e2a0c020870d16862cfc464825915e22bac1258967009e) (ReplayFast.packedGroup 6 0xb6013802c804b009c0128b4480c3009c030403d804e00f2035c02700d500c6013803080a3009c0284041804e0102034c02700d1001e01380068177009c05d40cb804e032a01dc0270075025e01380968153009c054407f804e01fa025c02700950236013808c81e3009c32440c3804e030a05bc027016d02c601380b0815f009c05740ed804e2442056c027015902ae01380aa813f009c04f40e7804e1ff204dc02701350266013809881cb009c2bb4095804e0252045c0270115038e013894e8113009c0444081804e020203dc02700f5037e013839c80f3009c03c4077804e01da06ec02715a1028e013869a811f009c34240339b5e00cc335405580aa2cfa01ccdc31b5e00e4047404d94da21ec14c804c811f339c59c8a0b01ce028a015c69f0055016e5a1843909721c0402d849a80cb2d0c00180f301ea0dac07880f7011e019429c84de81b7009c4998b4481972a8c4f180ca80cb008400e8064802b0054379405d8e420172014c00b005101c64c5807081a70964069406b967a01ac5a240418812010203fc0070a5100be03f802e814b232453680a48167001c059401f9ab6007a067c9e115f902ce05985288017002c00140cd968a1f0c1a1402d805a2d12030c061168901460288b4480d301a45a24007800e2d1205dc0bb1689032e0898b44815302a45a240c9881a2d12061c419168903060bf8b44816f1cd45a240b394062d12058c9ef168902be4e28b44815b1e6c5a240ab92262d12052c48f1689027e1218b44813b24cc5a2409b871a2d1204cc6ed168902562058b44812327ec5a2408b93ee2d12044cacd168902065698b4480f71ee45a240798f7a2d1203bc9f9168901d64fe8b44805308f430484810051011641a804480db2cf459c860300da1b12039cb39167a180c3e686c480e326344b5836880df2cf4371818a80bf2a54322805e80db054c1d1406b8f6e001c4f94041968a27c4025402d805a23244a3894905362a0c536848e807f01d4404402d8082000c12c802d0fde2cf4003802505ae2ce40af87a103da0d841f18949128e23241408431167216dc4808a830b12248c40f85c106f605d43bd402d9282000c1b088b71d2623c43158e7f05ae339c38a800b1b5e0a8c27380251bde118c3a083e308622ce41fd89d31da63c4c7748405180e25244a389eb0612197411180e51ab6007c1db803f0aca2b14778834f005a09dc4348581167900b659c8a8311921adc14d85b712ba05cc0ea815711462a547b3854d012d009616b836107c610c445b8c071292251c012800305ae2ce412c840512921fbc59e80070f6e2c5c2bb8547056d009638d8b3910c62c5c4648a83005a00945018a5e808301045a0817f06c2000c4788b4111460c3c1868939119a096460389bf0492265c0b289e104ee2e3c53986971156030403a806f00d6209428c8b390a0616d42ce84e503c210a433a4041899a010455b8aa9061e0c3449c800304b2094c13b8087119a0d844a489470e362d0c0928b3d00da209401a85b5167203041858a8306ad0106187830d1272000c12c825304ee021c1b08405180e2d0c0928b3d000e1edc020883500da12cc412406d847e1b94313879080d32c5c57e406588ae2d0c22d886080c7052c0b44051800e0142030c7b7000e1a12028c40b0d09013e387870904910126006801511f100d64398322804f0d740138b410f4a2d0a013c0270e1a073c4dc402d950611c2013cb3f004e1e945a1402780c2014400181b3004e2ce45a0835d006a01941728b43038e1014034822f114200b4218856b08522394466830705d6043c48781a5146a2482016cb41006a0184013800300a201241ae81b300ca0b945a181c7080a01a411788a10a7e2ce42db804f04b201b427f802d05a221d2016c923000a04a42af891f09da01cc0ce8063005901b6001835d11e101a659c85b715ee10a420c406588962d0a01ac027167200d42db80510e1a2a0c0b94049968201241ae8027000606cc0288061006a01b40328b390b6e01a451b870f150605ca035c0e301b62d0438786cf023a0dda032c027167201840278003001606cc12c836900d6140c30281b9045e00144508065036610141b98b4280cb150c28f865516e2029427a8705040601943c883e480d706cc035840506e62d0a035c06106d2000c0138b3913c6150c28f865500d6009c59c89e30b6e018402881b31686112c28886110d062bdc461406b8b6e014433a804f001606cc12c806b167216dc57b406b845e00144508b71014a033427a8105040608b4175806b029e0eb410b406d9672278c2db8b3d0c1e2d0c225868312d616244618405038d01a659c8a830e1a2d2a031cb710a662e3436d40498092112c5a1404986ba012459e8b410a86147c001855b004e2ce44f185b700c2014450984051576228c19c8af700c60d740138b3913c6000c12c882b105a0f4c3e084470cf626ac14e898d0191018e51b81650f2229cc1d786ed07c901260138b3913c62d0400180350b6e018402881b310e22d0c416844b146e05940b3870f06ce227c17281c7080a2bdc0894035809200d43d28b4280932d043d28b42806b000c01a83ff05a20d740d98b431192071c20281cf01b900d6031800302520d741f58b3d04b206cc590899900c2009c59c854714e62d0c0e387a5080a01243db8b8f006a))) (q (q (ReplayFast.packedGroup 6 0x260c4cf800516722cf4307809b00e21d94449800c80372cfc0088022801b125401b4001800a2ce42db870d000600a44d2862b1d26370c0028ce70e2a00bc73f800b1b5e0a8c00d89eb09f21ce43a08d6d167a00047be86e31e2600b40338a6d11922a0c59f8ed3001a055c2a780df002237bc266801f0cba356c1fd80a115b60b445628033003a0d3c3318096803700040af87690022003600189a511922cf4003802d01ce2d0c371813d001a001459c8869167e03745a0843900820024059801b00da0dfa00dc003167a2d0c372813d134a00a400680051672248c108891b124200d40cc823d10022b7c020842880032d0c0028b39167a21a40258003134a001459c8b3d10d2001c000835b061a29dc59f83fb14da229416884650b3a025403e80311682232406480f30035012e2558003001a24e40028b39167a001c4df85ad0a8e012607980c8808f110c01f804107c500ce0058dc3006612c402f40418006201c166803d00b22d02014c00d060e00a40b280928053000c59f8307001a001459c8b3d04b200b40038011009a14cc06e8b41008201fc03a80b30ec20244524802900690106183800d0026024a008c003167a06d406f8afc801b001459c85b700062cf4006801101ea2cfc020804b167a003400880f5167e008c5a08003008e0c3c1fd840301722cf4006801101ea059c0028b3910d200b40038b4309d6021421c80e70166232457084e30a6605e412b800908ba226402d853905a60e1c1194041861e0fec16889a50082001459c8b3d10d2001c541806f005a01242c48603028627944ef81fb1656200c405808116a203b43f8404d805a2cf400380e68097000c187823102ce2cf4006801101ea2cfc1fd840305a2269405c8005167221a4016800700da012c0118b41168613ac0428a6d08722324570896512d61824071807f0562095c115889900b60b7c04f404b800600141878b3d001a004407a8b3f134a2ce4434800700da0fec16880410093001459e8b3910d2001c5368a8300de23242e34041967e00ee0068011167a03d40b38005167221a4016800701ce03b406e8b4116860c3c01d837d12d100ee06c80bf018a0dfa011c02d167a001c06e80e6804305940b38022800b001459f401b800600b41ad843d00110016001804b000a09140168b3d00ce010401088c914da0274009804900360374451844507f5006e001804b0076027459e80670082001401680071682006c025809d167a019c020801302ce008a00dcafd036a039c5a185330872006c5aa403b818e0272010c09d018e2d0c21b809108ae027459e802d01e22d04002800700362d54299808f00a208c401d401b8006107c025809d14da232459e806700821c3454180050036091412c80b1097a12e457e824b08d206d401085c68083001400d8245005a2cf406f804101e601fc030885d16822d0c22b85330242129409b84851192027425e84b9069600842ed404b800a00b459e804b01e22d04090804d00fe01845a184570a66129438b848514de232427e84fa809b242c04e404b800600140168259167a001c07980af0152242c14481b502ba058407380dd168202945448b43094a04bc3ee83a6803b037445189a2802f2cf46ec8ddb101e2cf432185c501c1001604e8003134a000c002801d0d76005c011403f861a1e444f08058803b000c002801d004600f200ec005003a000c01181af02ca01a201dcb3d01be004c011401d800a2cf400e80df0026008a00ec005003a0594011c003083e0a1416684230b2e24e449b401d850a000c59e82590496001c59f80e508ae00b404780890a66002c5a0800512720d44043825304fe00740118003127200fa011c20f00b2047c09e846100d61b64281823b0d8609f420b80e901762a1c1ec401d80062d0c12c8939009e0d4459e824b000e039422b802d011e14cc5a0805710ce007400188c904b2094c13f8b41167a001c02c811f027a12140a483350a620dec026401d807e083a007c4e500390016002802300060044007800d061e08dc05e834a8047000c0028167061e008c00280d502f203cc0018005061e035c1f3840302ce096406a81790b762cf4125800d002203d401680070076012c5a08a8307b204f403240238d5a02f41a5401d81ba00b459e808d016a0142002cb3f167a003400880f5005a001c00280dd01cd001600180eb00462d0c0b38967000a0ffc00e80d30459001600180eb00a62cf40b38259049616ec59f830f083e2a0c1ec813d001a004407a800700de008c4b3802d08d229b4002816712ce229444e806304820dfa031cb431682116c07d8630800b1a5423280d10822168c041822d0d720014031822e81d7000c0b38259167a092c0018303167e107c187846902ce1ab42d38a6d08ca228c0068b3d000e0e5444e88a512ce004407a8a8301d625ac5a18b4106fe090401084b90c6103ae59e850301d603bc30486030b6e09e44428114806300b459e800701ba00c403b80a281eb000c0da80df019d012600180f3099a01243c840138006004c00b81af019d00b60168b3e818f2694001407581e601d40724021967a001c12080c702910076010801d16820ad414b40cd804e0332052c027014903ce0138408808b009c0224075804e01d2048c027012102ce01380b28183009c060409d804e0272064c0270191) (ReplayFast.packedGroup 4 0x42ad8b430a960b64003c00300022d0c221853105d100160008003034e156c0674001813a000c0058daf000a339c38a82a3167219ac6e18b3d10d2000477480091ece00344f18007036a037c03d8079002226fc6f7870f1ab635b44f580a7003e0ae42a98f13134a22dc59f8e7f1d2619147be862b13562dec1db85b7152e24bc34f802b19a6174c01c812b008601545628b7d00ce02b400c8097002e1c2c1ef4007800a2ce40008ee913c62cfc0008ee9000a2ce459e88690156003400380bf116e16ba003c0011dd2001459c8b3d10d202ac307802d000e230c2c485b6801b001459c8b3d00023ba43078869005a001c1ad835f01ea2cfc05589e3001a0004774800516722ecc0048b4106be2cf4434835b01ea026c09e804700762cfa006c8c30b1216da004c003001a00241af803d0f220fea004c00d00120c3c1fd4009800600340008b3d0012037c00983fb07d21e442f1801480132cfc001800d005a2cf40038a5d000a2ce42ee886901ba028c22b808b00ee003c001800516722cf40008ee90c1e21a4016863d0011003e00780450011003e0028b39167a21a40008ee90156001c03980ca801b000c1ff8a73005a0b4459f88a300023ba404c899f0186001459c8b3d10d2006c387815f016e170407e800d00f226ac520800e801b)) (q (ReplayFast.packedGroup 2 0x3600280f308a1002e59c84510006000401082208013000c00083eb01b5001e4d28002800b000400181a704b2156c04e801304c62bf4126870f02ce00143c88b39102a201c13b827507f60f8c21880090006000459f89d3134a2ce42db855b01ba228c0ea8b430a960b6400380270d562d12004cb410006) (ReplayFast.packedGroup 1 0x140608009000a2a0c079800b0002000c0028b3f16861c84541855b168201742ea813d001a001c21c803f119229b42a3802507f601244e980cd12c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400400a0000000a0000000000004000000089000000820100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400400a0000000a0000000000004000000089000000820100004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400400a0000000a0000000000004000000089000000820100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 53, 59, 84, 87, 91, 122, 173, 175, 205, 207, 218, 230, 235] 0x8400400a0000000a0000000000004000000089000000820100004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
