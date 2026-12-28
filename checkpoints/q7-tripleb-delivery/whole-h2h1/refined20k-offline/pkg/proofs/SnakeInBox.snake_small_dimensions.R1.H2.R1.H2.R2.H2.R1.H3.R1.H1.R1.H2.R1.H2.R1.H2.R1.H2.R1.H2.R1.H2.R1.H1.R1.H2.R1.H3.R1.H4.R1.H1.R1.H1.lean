import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101e9)) (.fork (leaf 0x17e2844f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61d439863) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1161a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21b43284d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x102169) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x104139) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134838))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2b452825) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c237c6789f)) (.fork (leaf 0x13625449883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a631461883)) (.fork (leaf 0xe21a433849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e27c4d897) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56831) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61cc31853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d22c454889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0x1ba2744d895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b634c6589b)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1ee2dc59837) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x104a07) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5602c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb4561234)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba36c668cb)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10e1b1) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a839) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1161ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e43a869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1d239c728e3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762cc4d83b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61d439863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x139842))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17e2844f88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0xf61dc39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x10d1c7)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c678c7)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61b435863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1e22c456831) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f22e45a899) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622bc4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2544681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1422644a889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x10716d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a29451825) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c71867)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2ec5583b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x16a2744c895) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3583b) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d632c5586b)) (.fork (leaf 0x17e27c4781f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20230440841)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e42c839) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10ea1b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1ea3cc728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae31c61847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d)) (.fork (leaf 0x16e29c4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1be2844f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15629c51883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114621440))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b448831) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x13e2744d893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1da394568a5)) (.fork (leaf 0x1722d454839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2d452825) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a625449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b897) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1d21c434867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e26c4781f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4578a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22e454889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc5a899) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0x10616d) (leaf 0x121892))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61ac2582b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c234448851)) (.fork (leaf 0xfa1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61dc3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c32849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1be2fc5089f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c4578ad) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133836))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x10f1c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d63346588b)) (.fork (leaf 0x1021c437851) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744681d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x1021e434839) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5388f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1da3ac728e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ea1d439855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc53897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x6704e)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61dc39853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1151c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10d18f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xf61b43582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x10e1d9)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722d44c839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1121ef)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625c49883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x106a0b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ba2844e895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762cc5583b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b42682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0x130830))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x112a23)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac678cb)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0xf21d439865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021c434831) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c698c7)) (.fork (leaf 0x102a03) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x11a804)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45a839) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba15426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc51833) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xea1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1111a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x6d05a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14227c4d897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66c7c4435395fe25441a943838ba61774313437d8c422e5c311437395f207bc12441c5838a2bca1a9caff0b5225ac49b410f821e06121a8c83711250d1e1e48b63079509361268af88493092457c425395f209ec129434384a62be219cc4a516050ca616b82d302f50c9657d818505fe20cc44c432396020f141e6808b0816060a18bcaf30272116c11242e785b60b9a0a1c8fd0286240a18acaf715861e02188c13907f10c2e41d88fc8613094c5ac824c860306fc57942ff9146227c0c242ef873e0bb626684a085d713445668af685d32434488818485cf0b640bd42e595ee1334047820085c719cc4ce864885bb1334267878681df03b40778182859f22dc45d8180859b225c57d42cb89761d52164c671099a2bda163c335066605ea115caff116a08aa162c319063e060a161c18906a20cfc03d42c19f523ee2113c2271c090afe1138e02857b089c70042bb844e37fa15ac2271bf906960d28d16855f069468a42ad834a344a150c1a51a210a6e0d28d0e827b04f46844299827a341a14ac13d1a090a4e09e8d02852304f468041a7834e33aa147c1a719d10a360d38ce68513069c6724287834e338a133c00b19b509961098c8884c7084c64342618426321212fc213190509660ec8c6683fb07f462b423f83fa31520ffc1ff189108560ff8c46835330e410a81a9185508e610a8c26827f2bb409f411f95d2047a048caed012102165748084846f0ab44128b00845f2bfc463822b92c624ca114c63d0c7e2c3a02ac05500a2014c310880115e5089e6fc80011bf508960dd8af28417295c52a8af300ae2bea0efc08100f500b6179802d05f5077662f8c6103ab15ec57a41a799be0634670413d99fa33fc09dc13b0cf204f457b413b82762bca0b4cd191a3605a457841a59a16064468641a1999a332c59e8ca281a7034c65b400b8016331c65b81a30016083c1098cc7034231e46448c9b0016084c0ec8cc7034233246578cb11946325c643822518ed068e6468b3b191d068665b8c6f166631c2005c227034a084c645820f18fa082c63681fd18ba077c0d181a703aa07740d0800b1f6e3ed45f6400b80162fea0d0c1a1181107760ee8c1283ab075461041a7834e30c20d1c1a31881077e0ef8c4e834b084c10781d903fa07fc64f8ca1191e322463c8c7b18e231a462b8c49045206a40d28c291856309460c80eb182d08a661c860f1869089e109820f03b232cc65a8ca3043a326c6448c7b044b319c62f8b2f18c108766518c8d166e323a10ac215182a061c60b4215834a3062109cc7f031e3202107c1d9041631aa0ecc20f042607640d481a5187630f461a8c291856309460c80e5182d084e0ff8c4a841f07f462c420b841607fc0ef8c4c841707f462d41ff9886000c62241fd98a2062462941df8346076461f41a3834e068c61741a783aa069c60f41d583ba075460841dd83ba077c7da8fb317d5077e0058bf883bb068460341d9834606a461641a3834e068c60e41a783aa069c60741d583aa07647d98fb117d107660058bf683ab068460241a98346069460d41a3834e068c60641a7834e06a47d88faf17cd06a60058bf4834f068460141a58346302c0d281a71f5a3eac5f141a780162fc20d2c1a117fd068e0d181a51f5e3eb45f241a580162fca0d1cc0103432bb45fe400b95d22fba004c00916fe002a0cec00916fa002a0cdc00916f6002a0ccc00916f2002a0cbc00916de002a003c00916ba002a002c005163e001a0c8c005163a001a0c7c0051636001a001c0051632001a000c001162e000a0c6c001162a000a0c4c0011626000a0c3c0011622000a0c2caef15d62c2a0c1caed15d22c220c0caeb15de2c1a0bdcae915da2c120bccae10015055e56c800a82ab2b5c005415394e6002a0a8ca6f0015053e4be800a829b25dc005414b90b6001a0a4c857000d051e42a8006828b214c0034143909a001a094c84b000d049e349800682471a1400341218d06001a08ec645000504563218002821f1674003410d8b1e001a085c569000504262ae8006820f156c00341058aa6001a081c551000d04062a6800681fb145400140f18a26000a075c51100050396287800281c7001c286800481c3001c285800481bb001c283800481b7001c282800481b3001c281800481af000c280800081ab000c27f800081a3000c27e8000819b000c27d80008197000c27c80008193000c27b8000818f137400440c589b60022060c387001102fe1678004817b0b3400240bb85960012053c2c900090296163800481470b1400240a18586001204fc2c10009027615f800481370a540004099851a000204bc155000902560a880048117053c002407d8296001203cc147000901de0a2800480eb050c0024073821e0002038c10d000101be053800480d70294002406981420012033c09f0009019604e800480c7026c00240618132001202fc0970009017603c800080b701dc000404780e60002022c071000101060378000807701ac002403180d20012016c065000900ae02f8004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x24f2252cb0309562d6425240a9831e02a2254c4a9160512862508b028aef12ac58145718f122bda2b6c78515ed15ae3ab8af48ad31d7457a45678f0e2bda2b2c78315ed158e3818af286ab0d5457e45618002205a0ccc19914e9066e0cd8ada89e7224c57d419d833a13ca2afc7c115f115763de8af88ab7063c2d0413f827604fa048c58d0121156600082968aaf226c57d455591322bea2a9c89515f5154649e8afe8a9f24d457f454d926e2bfa1e2c3c516010e260c6811086af0d5c57e435986b22bf21aec35d15f9065e0cb838886b70d6c57e454b83221a522a4c18900f5151e0c3802e83830704579454592762bfa168c00505a10f361e68b00878f0f1c5804471833211c20dec1bd15e506ce0d98af0835b06b4578406d800601b20d7c1af15e106c60d88af0851706343244205840a2bda103c20715ed080e1018af6800f001c145420984122bda297c93315fd0c3e1878afa8a5b26fc580452b93822c02294c9c3160114960ce8ae2861b0c3457d452395162c0a004c00915cd147e5428b028a371f0c57c45178eaa2bd228aca8d1605144e5438b028947128c581424f849e2be2128c25115f10c261848af88a0b06242b544f58f8a2be220ac7bf15f110463dd8af8851b002427a42618822105458641ff831a1cfc0f786490ce22bda058c28d0162335466586371999068e6468c8f0b8e2bfa058c50504c232dc0d18261196e141405881ff1952324412f81bf03ba08fc10a84bd0472308c5918c248347328c65381a303fd02c664680b1191d144675e84291d7d0b8657c87bd17661f020d5c1ab15e10b7e16f82e102f5143e3e785790bed143657f89328a172bcc09681c90389142652b8a1e897b12f461b426184c232fa1c3c3871ef9141e1c38f7a8a0b098466041dd83ba318a0dfc1bf18e5140e0e8871d15e5140601e803b05e913fe57a87930eb113f67ab84651eb10c8673583211cd913ee6d087971b4513e675e89131d7d029617980a505e913de38d81e7030a00140c144eb9bbe09e46ee44e59b5e36c46d08da31b2a2d6c6c644df9cd6229473644dd8f022bda26dc7f90f7513662e187ba89af04e420044d385f62c8417b44d185520d52267caf70412080420080630751070e0e18af285db0bb458144cb96020aa425b83c4898f11740af843884f31ffc57c8279100e2bda25fcaf904b60faa125caf904b6092c189c1f903ee05ea133c58b0c41098e1b3891315f909661898afa843b1aec35e81808427061c28b420f8d6e1abc0c041d995ea1d745d28758834f194c3aa41a5918222f40c0413d946a263c23f40d395fe24dc5e98932801712fc26381a5027a07f467d81a704c6096400581d9041e084c66d8ccb19ba323410e80d3191e33342e68c6081a7319c63d80d3191e33342ff8c7081a7322463b8c87193a32bc0698cc284b3096464b8267034232aa131c2670342098c6578cc500163372263c1691a4912fe69b8d28851f05a469141fd851e12fc1308cc503fa098c65844bf99b2098465f8cb719ae333459f8cca84c307f46568cab043a07fe0d48c9283fb06a412c8c988353098425f84c703fa07fc25e81a8898f077463244bf837e31d225ec4bd1866150c61a44bd95f612f461a8541186512f65798c3500b230ca25dcdeb000e37b225cce25000a389a253caff1dde25a4776447d95e23d342278f4e870f0e1c7bc846d1eed0e1e58083871ef211f47bb4387870e2c0a24fcf99033a3e6a132cfa100123e8a131c259193a09940df820f18f10966131849f03ba096224fc1bf18ed05a668c816915f21afc68d449d893a386415c8e16893b2bec70b88411c3108061008af6893704bc0e481c2837f31bc2c68c708377399473c8e7b1cd639b472f8b6b1ca901de57981bb00ee06fa24cc185031e060a24acafb1126226c29a8495030a22a45874495914e125224bc75b15e912564568184891f168c2d28180882728d451241219e62104c799410995e61c0409081090309123658089bf17862702244c8e115f910ce3a98af482432bcc21981210e01121619883270305120e57988010ce210ca240cda11b461ea457a447f94422ed4514447d897211b45804477894e2c0a23ac5c30ff21882237c98b131a060220fcb01000a27ec20f446d955e2bd2086c625021a11ae3188184805b0bec0168b01079a0f1405e808b0305102e09b82008753102c2068182874f02cc05a817a818f0ea41d3817a818b001406380c505a1115657e88e7178623a2086c625021a1882229c9bb1601114649c8afe88973cc44f78f328727287c2258393143d112e4c78b00888f28d4510434782320d1a219c6ff15e50f2e580840d02320f2a218caf904f610b60ad8308870f3ddc7bc8387153e2bf2214c923123a0612213cb450381108e4cc89970301105e6aa8d6a880b2e2431543ef86fe2c321dac38d07690fae1258af887c72bcc0e28b4706010f867b081991ec50dce57c827306e50f267478ea487873be40cb8efa876f3e0c1db43c196da12a21dfc78b15ed0ef61ca84a287732be42da87c0870b0e147c643b7870a3e2a1ccc39915f90ed625b84aa87630ec431343b38ba2175c1d783b1970e18a20fdcaf703f62bd43c8878a875f17442eb8626875b1cd432443ab95fe16d449c439986b22d8c1ad43979e62103c79943879eee13047bc43859f0e) (ReplayFast.packedGroup 6 0x354236ccd771afd048e2b3812309b91b5e2338af28dab09b413f869c83db07ac0f6817a8153023405446d395f6154c5e282cc8da314d42a946cf95f2096c0ad824c8d9b353c38b8d508d973c8c1cb86171e523ce434f469d88121a72363cda10f46368a340c78f0d8d11c657b87910d01076e0ed84708d93061c18946c78f2a2c3a362ceb51d911b0e7648ed88d83381c11b8e088d7f05cc12446b195f620cc48381490aad1aae57d82ff030a20cc2ab46a99e361a9e7948f388d4b20fc52a85568d47098c0c146a19eae119c7ac469f8b46129c1c28507051e0edc157469b8d362be234ec40716191a6e12d843083f707bc57b868f172a07ea34cc837103a262c2b046978f2606122adc7930ab51a566bf8d948ae715cc282410f8b16240c0a1810f0c4d1a4e4b7858b0a7e1882348c56f0a09093e57c8249169a093a28ec51d04251a3e57b866b0f2215c22fcc5270c6217e2346c62f0b02189a0fdc1ef03f62bda2c3c5870a091a2e35c84bf15e107ee33581fa8d132bdc33b858b15961372343cab108da2bf232fc62f0aea17da155c65f15ed08de11b82ab15f91a165268a2d14511a0e21f803f05e51a0633785708cff2bc40d68b41036519f62bf862f0c5919ee29082128cf31ac435681808cdb206c4168560821313cc2a9812902110e964d183a51605199e3598a5d143d199632d8184828f14ac0a384528cc7196c2b54661930a261c0c0465f8afe1e4c1df8bab0acd19764f589ed030919660af8af08caf09e4139855e884f2bcc21383008cab0a742ac43b5876a2c0a328c55d0f8e07bc3fa8af68c9f07d40f9817a8c9700dc260464984f209cc208464782660e22322c3a3074205ea321c1c9039a060a260c2a908920bca256c4b7095911b623684c11601190601a81770a8d18fe41b85608c7b25341bc8afc8b9b3c5479242ad9e123b9415645a19d823b4a2cfce991d65167674c8eac8b3739c474345998472396a2cbce451cb512ee7228e60897312ec25c45959b4e36f22c9cda71b85164623e8d908b1f35ec6c844f79af6365a14dc29b1ad513c66968d4682d305a46a044ef9a5a3502275c49d0b423b0a24ec49d0b3e3aba24ec49d0b3a3a6a24ec2b50b363a2215ac2890b3239ca144c23909d6397211cc49d04720a2415a8e0e893b12747234239897a08e42cb8dd4897b127c2ca8dbe893f12642c98da8893311f42c88d9288fb11f42c78d7c88fb0a6c25e8d6c85370a4414d8d56852305a41488d4283bf062400982c703bd05a614381691a5d00be007800d030e0144194802e88d30cc445588b1064e1262210c71703c213da1d6c6ad130e06343398653075904962348124844313c411043e189de10820d4c1a90b9907760d48cbb03ba127c669428783520a1c23e8cbc870f0f841c345b187c216c22d1c5a30b61187e7978f3e8c373cb479f46199e5e3cf230bcf2d1e7918567878f208c273c3c78f46119dba0af2307cebb1d9d183675c8ece8c173aec76646099d723b32302ce8f1d4d180e7488ea48c03399c73e45ff9cd239f22f8ce691cfd17ae1508e50844f372411345e59b96089a2efcd9f1b6517566ce8db28ba7367c6da45d19ae6361a005c00b1ac5173e0058d608b9b32ec14341a98b9a06a464a45cd992232a2132cf9104c90abe7c7826485333e447ca428f9f1e3e52058c0b11a9508560588d48801702c40058d4c83fb085469840b18b9a0a3c1578299016207f467c45cd842a34d22dbc2151a6509967c98264870b3e141c243879eea0e1a2d8cf73070d141e7b7850687c33d2c1f045a39e920f8215fcf47057d129e7a282be857b3bac15e42bb9dd20aea1e1cee70786129c77943c387863bfa2d0ceab0b3f3a5c2cece850b3739bc2ccce5909d7127472142a19c2a0a8214ace1305290a4e708829289733834144449d856a13ac25c8e0b093a386a25cc4b91c5113ae71a8e36844f376c113425f9bb2097a11fcdd7047d12ee6e98238856b165c15a84bb1ba213ac6f044bb897637ba2cbcdbb0b2b36942c9cd8f0b2335e42c7cd69097b354c14dcd3f052305a4695428799a207720b4c49f02d20a6c1488cf1199e0a1a0b4c1691a39127e65c847d992232920dfcc25037d0b0661181be84cb0b04132849f1f3d09961328fa685830b0423e849f1f3911f61328fa487c30f847af847d1ea90f861f08f68857f0afc7ae847d1ea50afe1f08f66857b0af42538ef6857b0f0c78142bb8576129c77a42bb87863c02156c2ad094e3bc2156c3c31df90a8615082ad093a388a156c4b91c610a8671a8e3e852b0a54150849d1c410a8625c8e2e852b38d471e429385260a5424e8e1e852b12e471642939c6a38ea144c2890526127470e4293897238aa144ce351c71089e113828909d637a2144c4bb1bed097e15f825f09d6379a12fc4bb1be908fe15e823f09d6379211fc4bb1be508e615d823909d6378a11cc4bb1be1085610a82ad016233d414a421582d234820eec1dd05420a4c1448cf283bb05a468f41bf84be06fc0ee823f042a08e425e457d8cc62bd21c8c9930ca61cf41454111831a05bc0998110871f2be40b384be868f2be43fc84d8815706341c88117022101ee0c480ab011e01ea14fcb01081a0d1a14bc001053e0e3c14b457b831a05b409a811083f707bc0fd42e3831a0b8a177c2ef160512ae57f8935173e))) (q (ReplayFast.packedGroup 6 0x3b1442cc7ad1daa0f0a42bc9f51e651dc675e836d1d7d1d665808f111e2e3cac30f85a3070a1d641db85070ee2129a42acaff1196259c297485395fe25ac2974851882a2ef42ae46c39d6a1b0c15d484f846e1582197ce6b065e39b2330c66110361582426c46f103e1582425ce6d065639aa424ce6b16d639b22d0c5a10559211e57f88cb0a5d211657d896b0a7e154a421c6bb1332287a0d9c94b127d06c657881b3164a06c2420c567174e15b2343c68715e91036206813107f920f6413852e8d231cbc2c486908b7316e464781a1196e1ddc0578ca3050d14162d7856f0e5e14122ebc16302ca05ea2b9ca57041e287a167c2cf0ae511b657a846d0bba175c1658839976e10ca05dc0bb03051c3675e870d1d7d20b657b8d8b09f620ae6ca8daa8d531ea435447619e72129a0ddc1bb0ec1126e24d8af281df03bc57f47d995fe16e43ec40ef8aa22e6c29740a981de02a2414c3f901461002413c8c511920602412c8c50a9d141646485890a091c46199829d05a61c420bec17d001a0b6c01a8818903b2bfc2e1881c89cb36c42728d8b1b2920861288b350491207657f88c712ce143240cc17b074e151a20cc4191619205e4a5854e8a0336843c28da289a32bc412d81ac85ef0bdc5af82f483cb18f44a584d115f9078e0f181e51619046e08d8af0814b02942808182902b18f422848139d923ce4408ced91e520aec407c7a91e3520365af83588b97172c2e4818090172bf415388069013258c47e480795fa0d7459683568fff1fd426e47f18c7a153a3f3caf1087e1f7a3f0c7510006060a3efc03f03551f760248182840b2bdc1048b3104091f6e57981c1164e070a3ecc9510a9d1f5e11b881f06a91f5614082248fa7260c55f8a8e835f2bc408d81ae8afb046420683ce8237046c2be8b008e67395457d8e751cee137c72085968b0f16f42c341f18e6607c457b41e19a9e35440f081e7030511ae317846a8fa306ac03e81ac8f9b18945c886288f8b2bfc3e1c9510a991f0615182fa8f7f14fc3124543817e060a1decb03096e0ef202cc0590a862bea15cc84105722bea3dec2f116d20be23ddc96b0b8614ba382caf3025e07240e0469f83220612160c69f05821c1234fcb0105823cac30f87710d3d1d6e2d384f483fb13f469e8af315e234a437481fd1a8a3562365c2c10d951a86160869e8c231d6c30842ad8d421d6c15643c38eb60f0a2dbc4fd0b6d12e636084b8847313f436081bf04723982149c6c10525127e27e81bf093e370a14ac6c1052917ae36085ea8f7313f40fe40b189fa02c2144c4fd0d8206fc1444599837e13f436085988b2313f40df8590893313f40df8498893b06fc36084fd09390ad60df84fd0d820ad47434169837e13f40b444bd89fa06fc25e47b5837e13f424f8dbc853713f40df829a852313f40df8290850f13f40df8286834313f40df81a088fb13f40df847d1b2d174600585d08b470b042d1438785820e1a2d8c2c10b610afe16082be894f0b0425346158d421852309c6a10c250aee3ad82ba857b1d6c76f82bc8f5b1a8478547a98d423c323d2c13707111df63e7877c8f4705b40b8817a89b7136c57c479b827208222d2c5a50d6e084a3ccc5a50d6e19ea3c5c4e51aea35fa3c4ca2d14662c3a3c3c0dd0a6604323c2c7a70f4606123c1caf50e561e063c981d88eff1da40cb8b0c8efb1fe435987c68ef739ac2348e6c8ef32bec29f8a6109e51dde666863719951dd657c81730ee709cc12847719e723cec2258f231e4d1dbe41181848edb3cc43a88f328ed7252c2d9854e8ed30c6c18e8b0c8ecf258c49f476595e609cc3b1c13903851d8657d83211cf11d7e1908e748ebb0e1428383b70eb11d5e2b28bb709b91cce3998af480ab01542a345cf92e625ac1864215946a28a2005c4fd0b9e085469d87250eae002a10ac21500151c963748d268d433c141d28f0689fb33b427e8ced19de046c57844fd960215f467742c189fa2bec7ac86a10e4906fe57882c1008606fa3adcee306f23b823accf9704c91d5e0fe80b08b0b16f42c285048eab2be4057827b0d9d1d4e0b3845988b210e23a8c9fd13f606121bdc37106f62c3234dcaf9015e1a6a3a7c181041e1d362e085390425119e233845b145107fe0c08653041e2bd40c0846f03fd114e580865b103a114a3a5c5bd0b8206020a4c149025223fa028c05100651d264c48a8e8ab32b0c5668576856f156438882b715f61d1e52e84f2806700cc2a340eb81d6039431041018c4e040431045f983aa15e41ad45278c62149c2fc8b8b0be91d163198635161d198e3918b8b0cc51d060c2853502191cfe57d8af314ba14fc10781088e5318bc2bf86268e4f116c21c472594ba2bca331caf50f22198a391caf50f22196c24b4721907e279238fcafb14ba14fc279471d95e6014c5798463027205c4112471995f21f94126815b15e11c46159855886f30de44ab8afc8e1f00dc2a3470d817e0db40c1463b8b160df231cc63b0c722c3a385c58b0f191afe57c82730d7d1c2656187078b1623f2382cf2b0c3e1a7c381c3971e711c0619882f083bb3c9c79a41a9837219fa0d0c1a90342077237fc0830c851bde73a86f39c92397a377cf3113fa3cca374cd4f03a23542373caf10306190c01c867e8d4b1a9457d43fd87fa2d9420046e59e2e3c9a36dcd4f0e36) (q (ReplayFast.packedGroup 6 0x259c43642c1924a249c30142ad924e0a8416086cb113d068e48d81a30ee1097e492891b0346097a0dfc9250346246c3d482ad0d8206fc27e84eb1da5089e4928927044d1d6649387588d43249c350459b924a166a11cc91b03461ea411c449f8346246c24f4605924a18121e4c925079116660d1891b0b3116460d1891b0b2112660d1891b09311276492891b03461ea424e4169834605a225ec1a3123612f23dac1a312361ed214dc1a312360a6a148c1a3052106860d181a0882f246c20b447d9236068c23e45d192361742005c91b001635cc6c44385924e0e121dbc927076d25664928e8a92af246c6b84955923635ba4a7c9251d1910162028626929b2bec4b7853b09e52526581857716ae128a34bc7910d2d250e57f894b0b6a153a4a0c037005d24f608b8388927725bc38f4939929616d43b342b58b6a1f1a144c91b124a068c144859b12520ad23aec9270b621d723a8c8b3031e1d423efc44f0fbe2bc249bc96b0a9924d62c785938b2608fa496caf1007e24b2499c44f144124c602c8224925f2d9c178492d95e2045c0d5c44903551efe4b587be80d7025c0c1403180d600c405d412b8256044c1c4492b88920bc2494ce551092395a493cf7f09aa3e02492ce8115fe232c74144e59b36139210dc79704362bda48fc6b902c22bca323c1170c8d246e6b281f11acd1e2e57b8d8d1b321e2a48bc6250bb2084a489cafb0a7a1b4a474cb0311d21282488c2a907360094179490d901e3ca2485c3290c95242658089eb0a51241e2cb89058b2a12e247dcb01055223ea021c04315e1240657c827510c6093a47dc4b70799085e6d082171b4523d610d8d751b4635fc41548f392022f5447f45618302209c2b048ed834632dc3bb8290850f068c14345bf9b02365445641f183e216fc57c41a5834a12aa475c6d71cc523a65b9847691cf1cd439b8180850f1ddc14347ab8fca1eac1f548e58c8a15ea145c6bb05151a2657b88010d11238e29e867b8b6619ea470caf90f9e0b8246fc11b1071237657c873905c1236e73584851cd9236611f8dab1b811a7e735869f1cd9025604a818289972c041c684ca90f7252c43d48d78cee279246ac117078901a61aa806906b921ee2bc88ec878704dc055425f8f520f0c27e86c1037e13ac76b423f8f5208fa113c7a90ba6366c1138daf0bd63714300825f07921b5c3048e6310be39e430b8e8d10f61a8225cc7a90971234e3d4825e8bcb1ea42f248d18f52089a144c7a9051116663d48598856b1ea415a48cf960212dc1c683cc919b196c23548c394aa28a237fc35d06b20a8c37f48c1896212d4440419d896a06723bacaf909da1dd245fc04700b60802354c0590a720892301ce491cca06ec2f88e8d0c063a843048eb510be3b2430b886b0d521a820ddce65037522f658188c70a3d22ee2d387cf0f8d22e64c688668db336bc27284fb0db122ce20d841d03051e163c28af48eeb2be43ba8b350d7d1b1e3638af4916339ac4588e6c915b36b46ba858e913f3c4478b4207883a081a349c8010d25226e29e84f28fc307542b5420788361f8203ccaf704ea081c03c82008117022c1e645178fca145a44ccaff12c624ea44bcaf902ea0dca44ac01700222bfc2d4885c91272bec23180570619223e2318310889f113c578488b95e609cc0b983168f53373c3f28dcc81631ea4058811d1a8902c60588d5c823b353c6a88d3d16aa34ea085c10b023a0602444c989160122162c5810081430274050835a817f02fc053835a8e770ae415984f28623133418845bf8e762bd22ddc5bb0b7e0602440c1cf03962c3243ec8fd17a223fa43dcea11e723ad47948ec910d6203a43ccd2909e22bc46ac8d5b0dd234ec277481795fe069440b487784f209cc2b348758086084a434c20b044918ee4b7863a8bbf2bfc46389670a5d0fae57c83eb167209420cdcaa30335174e2ef85d31b42368c6cc8d8d16b6362a30ac39b096e1292309ccb703460682308c6110c290af615e861485270af4309423f847e0a4a3d4c0b11abd18563d4861485431ea478e4295852a1b041508e528f5b0a5472746d7852a39321e1c3c30f590aee76d82ba89ab2b3426a8af688cb119457d8a630dad1f963f28af4907b20f457f483188de21a2330c8310cc1213606a884c90e703340648572859f034416740a9804202a23bec5a70ef907ee0f881fa904b209457f47bb8f762bfa438c7bb15fd1d6e57c87f90eb520865618af709aa1e6a3c3c0db0f0d014605680508ed71dac57f46638cc62bd238cc7cf0e311a2e359868a8c830b6c32044d7899a135a0efc00d03bd00ce02780328e230e8438845879192161a34fc8ab090a22c434f44199e623ccc0908418817b208457c409f813e02f41fd408583aa0212278c5b709e121be13c87f5061121b657f894b0b5211423abc75715ed145655f851483ff07fc57a486b9db20aea2a3c0530a8d21a60c0820f0ce21cb443344439602110c20383cc90cf194c14547998a721e622d2c5390b491cfe5798afb0e3e20dc39f439b87360e740bd483995ea20e428b4865959a2b0c252838d1605218e05b80b902f52186237847e90bf1844309484b9c823922019c0ad02ba00ca197c84b065e2c323b8c2910536105c3748d3a8a831dc427c8afc80b301642a08af290bb2bfc46582c715fa259c4a5845090b7) (ReplayFast.packedGroup 6 0x1cd43e781a68c7f262c31f475b8f9e1d6a12ac25b02b6095250ec1a109dd281e73c895693e33aa42ce49d1811e15223b9caf902b61dca156ce631cf2181430482ac93731cac45d48b1936a256445885970a0224124dbc53f100218ea156ce5f12ae26d475a82ac933b2bd46ba84fb1339173678885cc81f703ec3bf44b389662c024c1cac9124922b60fa88ac8d3b001c34e4331866219a22e5c5cb15fd22b657b828105c91cbe6c68af713a21cbc456494f936e353a472c5d70611081e79882071e651d2656187488eb3353c38b8d508dff3a744dc461f85421d6479483971e72187c4c1466195fa0ddc37f45e583ee004c47240d181920342145c9990e6a0a2a06ac0cd01aa19820bec011001e05f214ac5e50529234646882948bd717942f5438591a217aa14cc38505310a3e1c2828e8c0b253c30249ef929e3a8a4abc94f1d4102c6058895691a7371c46949559ab6255249dca1d160511c62388af88c2b1854581465183e2194245bc9ef15f1136626c8af8817702ec57c44db89b62be231fc8b70c7d13f627e8afe913724ec57d484d91362bea3d5c0cd10990b3e06482ce8153007c054467193e22be2323c39d0c8d19364c3864c815b1cb4338402f815a00ba275c4eb15fd047e0f887aa8217046c08f40fd81fa042a4a0c16512810f361e183cd0f4912e650384b887370e6c50e4a3f9b1a1e2c2df82c19b8a370446982c08fff19d457b858b0ffd1c0601e8700945728ac42c4a3d82ba05640bd47b58f6a12e24dccec91d6226e251dcf391eda260a51ccdb7132128de39587c6946308040318208945f36ac2c949e593ca16fa515cec513473aa475848139d52204a315c0dd0c55127e4a789a2847f127c11f4a2592ce114250ec4b7058e252250ccaf70cea1cb42b64a1792c61a924a6cafb107e2532509c5af0b660602508caf70eae188433a879f81e20602370caff12c603ba339c54b0dc207ea1c8c673072112066d08da309021e7a353c6170d4d283e20b84f6941b258c44d4a0b955a21ea504caf904ea07bc1274a079aea1ed2471c94b0b52238a501c2c505f1280657d883f127527fe57b8acb0b16200433b875693fb13ac57f41fd83fa255243cc87912a927d625d89b492b339dc4ac49f18b4e1fd405d49ef8b4e136a259c69d096524b6578825b02c624b24b6c6b312d927964f08daa8eab2bcc69e86e90511184e30982870eaa328a4f1c03d05e123d657d896b0e3d12ce25983c68e5f105c00288f503c10f3608d852a878f0f1c58040d181a21cba1e3c3cd16820f1a4a0c0b912811fb63f6855e84ab09ec12a44718b6a02ea111c2ab08e206120d4caf102b6088c0d449e189f636324eeca351302289a4edc53d084516562ca84b893b300f44954665994634a45788cb70eee068a323c1590c8d1236332848c93a336346d588ad13a2140226cc7f509b1275e1508f2893ab1a040ec432791560c9c25c89930b2b241c2ca45178b8e16bc2d985168c9b1cb432649d39c822bec72b832112f51dc67358e6d11621dc24e8c6db082d273e29a87cc939711ac1d84105820a17ca4e4caf31a7a1ba424c49c78c260a1c34d8ca2902f34a45788af31a7a1ba440b41ab95e2096c0d5484995f20e9c25f473392b2212439949c59cbe26d20d5caf1007e06aa028c613050e014465149c384da0d0a156cec91d3a21ac75882bd10b60ab24e0cdc511a522ce79888b31e6502ee39587cf0abd00ee01d80ba937f35644aa49bd94462f6c50f4889889e11244448a269377058c1e147c186321f024dcc86b1d8a203c42c8758936f10846a849b59cea25624d6c03f09a11fc63f882f2902f13bc20b42c18dae08fc160472f95fe16bc40b45858e5e16124d3c31905a12696435897c93473a84409c6171d6a204a4d0c4171b01241e20b858e8b37241c2cd499f9c96397a4cec58f1209266e73a89591d391d7e3af89589327353c6a881e1031e1c5a409c8130d4126164078f6d130926466e0823e931f060c16282d08b23328c65b87770b2126167948f391307129c3ae40fb81f62c3210ac98104291bde37b895885f70bec59282f8897b12f425c497f8b1a0ec24bec617101e1a9e35386a08ea30e942098b008cd33cc43a88f328b97172c115464d8cea219a320c04f015a19022ddc5bb030214ec109428b8c9a19a4145464783e6191a017c035005d1476298851c89b71fe426d8bb9082925ee2cb859a92f320ec10749778b8e214a4bac72d0e5e060210dcda10436368a4b8c96f0b16189a3cfc79f161d25b63f987c692d309e405e495d83e207bc2ae451795ea20c40c08af30e5a194c28b8430820b04142fb41a78af22ab40d346f79cae2bec72083210ded19c63578671117124e629e88308c7f207c31f49279a52068a3afce5715f6392c72f875e924b25c40044741916a24e2394c7290e81246e06e874092132c0441189088e2f1c5c38d81848c5711ac3c38533172618aa471c967127d22a66d08daa8f531ea457c45998b32166a44fc6b711c521f62d985210be50b3657d82cd1712155a436caad0cc51ea612b826b04a11dc645581848d972be412b826b0499180e57f88b512c615122bbc83f0c0512be58184af098615da360c7930f221a0445481848c0725bc2c58acb10f9141e29e8874876f141c1db44b3895e12cc58644fd8b52259c2a244eb916a)))) (q (q (ReplayFast.packedGroup 6 0x116621f8458960b135456183c0926b1a5c57a445985aa1162289caf71b1613ec49a40899536144a03fc07f01121522577c29f054d2bb65268a590d012bae581831314191e0e21f82e70ab906d657a85750f0504660e481190369228e4e68f228da32bec45186d095d314e448b4acf960612dc1c68a94958b2be43d1837294872a043bd46a19d3a188e75b860f10be185c56786a08c4309e413986230c41147e52a8a1e87db0fb41124515957e14545dd851e915726d445888ab1cd527c642c89f11d8d03ae2c580ea941b2c0c521847693cb2c041c682a79602060c1d482a691c71ce43e78656912f0a0402b81c68ec72bcc22d87628bf7010c2fd455d82be1c9a0d1c1a315e10b86170855d0abe2bcc13c8057044a05845784797941a2bea35fc5a912ce0ec22ddc6bf112d151e05887b91a51087e57a8af70f2e087a1fec98b0b7508fe11f8af4814f029c579429b916a238a102c29b13c904c60088546812f2bdc0988205012e0ff2557c29b158923a64a388e88e93231c3a44a998e721df20eec1dd15e529f654c8af2861b29541864a25944a2bfa523c167155d26e653e8af88eb71d6c57c44c785aa131a401c72b100522263fa89b88f4b10fc4444523874607cc3d243c196060f0425045139606148c5eb85129083210457b441188222be203dc33500f50a5e16982968ae32bdc5238570911b25cc446485190a22be228dc51b15f1260e40289828bcb003c2f246a38d463af228ac51516052b9e00e801903c12a06011801f03c1298e579815b0ec9249e13c87f50401225e44b8a1e8f3f18cc53142eb83e20bac54084a08e0f2b2c38342038322144204ac92715e101be0e1802b0129019e08a879e80bf019c02f820280cb01bc0328202854f0a9c1e346a39d7e15043514ae588d606142c0862889ff13fc57a494d809a0c0227fc57509fd09c657d8a55129902ee05d8af8800f09c4079800695c72be43e788e70a3500ae0e1802b04492ac657f85c312d6034a208c41517721042511cab114452b863788adf969606f256ec03f15e12ace57d846300ae2acc4494adb95e210fc4d6407b810201ea56cc17b0f46014c0e3429785660a5a56bc64515ab0ac44474ad395fe23243704ad19d6e183c42f86170b4609941db84a7159f3ce4794880f10d62b364d18eca924328d423f4919923224845874aab93022aaa4ecc31f13b1149e1758ac309410c8e4a88526854b2c040c182a506452b164f2899086a3258c1a8430b92ce0c2a106c13905020832560c05909e50d5e0338356957b078c0364abb95fe231c57f896701dd235646a8b00956f18f44a8864a805b01a401647d395361f4a054c0a90422086458647d3918e1f4a55acaf70fea1d5a54aca9516050c3657d846504160c34559cb67061d2ac65ef8a208be71f9412d85f2955f056c48f8af31557295c5134aa795f20e9c12781f911c9069657f81a4885b2be412d842c951b05ec19485478f46151a406caf302b62a321abcafd00de20341ab46d99afe1e2c6cd86d88f872bfc3e148e595f2096c47245f78af2252c2fb4aa595f6258c41f84f286af01bc0338356944b16a451249e5850e16dc6a289bf1b0211f44f28af48ebb3ce4253875c95432bcc0e188290c8508fe24c823e953f36343da490392ce240a0f0c1e115e12a7616282f6953307340268426952f2be413a81ed049d187e791861e8b9b10fc3a9410f92ce0bac2668af70b16043a0bbc1770b9a3cda51bc5c3146d2a5626683388117022c1e24a9382861a5a446c2b9111a0c32378c2790de128de3fa8a3695230f24304410f8202043a546c88103852a2e32181c68c47162c57b416f8c522e7431140a782de05ec0298316813b029c04e83fa83a7074c58642c18bd60b020eec281062d05de791839703b905be0bb816e8de304ec378822495132bdc1408a82950f04bc0e3485790ae3cc2542c05900ae1882541caf7099a04e4100479b95ee13343cd482b9afe20ac4c844c7887e131a53fc7f504cd05be0b7817a855f35d46bf82af15e9146e2ae8b9d0a3529f63e785b50ab929ee6d588d294f30e9450f47ff95ee2b2c3ff4a778d66292205dc5a7017516ee10e898d08de1fd42dd4a75843a26f249bc93715fd29ce73c86048b231644538c90509f62bd2537c4df1c8106c60e481b0935b26b457848e98fca096c2bc887c914f2be40fc80b7049d1b0645386c08ea323a43a884a08d931b240ff46ff9e22255c75a860d10be1bfa536c01b116529ae6bf882c9207162c481496595f6395c19089c490071fcc3598a66801325945648803001129a620788ce933b362c4ce8af6853315fc1df426585320992533c7cf05690956189825489eb2be43e785b509e9299657f894b0b52180a524c75b15f127860f983c28ef307e4524459395f620fc4b78778847f164c4f0823e8c57036c31542bb9d8a0aea12ac0af04a9298e3e585f683372adc0cd4a5f8f5a398a528cec7057505fe0bf800680f707d403d4a4595ee19ac3c88a44949307dc17342ff95f60bfc35585370da5291e5ca83be855f13dc4f2428f851e0aba454c417115113d657c872b0fe613d2454c58f0b350c9e72089b512b239ac73683270b2d1cbe39788a8948b0efc5ca868e8e2b20b44c847138e261c5458745bb8b1625bc07585ba94872dd42514a4192821c4418941a795ea) (q (ReplayFast.packedGroup 6 0x11242be8aff0b5629743708ad304562c845a088c5159e129431e81e5041e130c1ae8069008a030c04289bd13ca021c1e3803d04420bc410f8031018200ec34e400f95f6395c19085230c02004c0078117127a27841e78af71b160f7427d8d990c2a2c7c6d788790c7a252c4e08d7f1d2a1b5c41683c91cc6264473c86f70c3d148e581838d096e1c4443189670a46017446583d3058d148e56784a515ee1354164cab505922d5a1e9c329102a192a06fcaff01be259c07740df96022be45818aff09da2314464820f0b9e2c0c57c87d907a602e405b864515fe23144648bd511962d6411982410b562bec3888863031a209c51f818d0b56037c3a785390bd217642f1852315ee162c400862c8b9f29744de45239606133454a81370a461a1c46f820087a72be45818aff118a232410788b51d2a151c0058d751b06174c6dc8e41070a2c042dc8ed109da3d042d58f231eda21e436c89c10dae2d044de8a5d15f6395c38883211cc6180473c83c907a61bdc4c882af0cca0e9c2f6818d0e9d0f4e4ab8f111d3a2b447988f33083a3aa437f43d19e623ccc37783d307aa0f444fd82010b9e224a5abc8010b161d5a566cd991b5d27ce4f989f7161d26967318e790c0a397c4da89ef1d6a183c42f8f23055a3a745848acd0dde269258cc5d90c5928fe57f8b408c3f255c75a860f1e463a7437f8eb1159a2c6443586a3057a216c30f47d995fe16ac3ec8bd50f8516fe1908e410f16270436b8d8d0b7e26447248e650be23c8c3db8a3f055a3cc479986ef1cae27ec29f8ae496ab29744298ad30726257e462820e8dff3c4458089571d3a1bfc4af8b0896a31bbc5844ab5900213542668b508acb162c2b242f3946a0bca49ac8c9041d159626684d512ce099c29c88010eae02b455a41438b8e2bdc57c80af017a043c13c858b0286036c33589350ac92d464b3858b04ce1d5c29c8ab58cd6209c08748b1956a22c25a2cb0303de2d2258ecb0316262d244164add8eda0b02133c80104cd1fa64b388010b1611ac299862c821f200408747c78fd21f1a513c69f13690fb606c83ec92370a7434145fd8af217f21f6c0db12350f9e1f383ec94070014235892691af295c46b497f92fe08024e5c9fd15f9249e31286290b1a249a45ec94508a1226616a89bc912716344e5412d825a07240e1482593d627b439442f395ba113c17945c5809a07340e3406395ee04e4015879b1506018c03741ad807a07340d6452d827201645a183171379145628a8b02846b2bfc11a4247889e10fc5134235846a2bdc2968247047a17144b389fd15fa2d24463852e87572bec1598892846b08d457f896715fa22d44a583aa84872d145794235846a2bec12186e08aaf2bfc4a8889884872bfc4628556846b2c745a8823d048e14b4582882515fe22f405b80b9048608d4388817b169a2bfc4018af4904b2d442c587f50b8a2bfc4b38a030f8e0e0c4128556963b2bfc58e8b011316155e5a887f516a62bd2081c1030aad050e2c58967028506d63e781b496a7141410e8a6696a31cac57a4b4f95fe252c5a04b4d95e6015c5798135168b118c11242f3925e0bca410caf309aa2afc4108b4504011c2e3fa870a96932c0c26683c0968b018c5504a0395fe1af45014b3d9d7a0d8c75f4a4f88d61afa212c3a5084a24ca516c21d16550be618c82f89407259c35d883c85e7113c56e82f292bf1bbc5684917949e28b4513452d8a5a2bd23dbcebd0a82144419b819114051ece31a895f0c4d14b62e28b3d0f661edc39c8735160614b457983a30742218c48b4b4380b2119437e82248a5b2cf439a8aff168617144b3883c8a5314a45d2852c968708d411e8b3d0e561ce45818187008d2d062a68bd50a9d245e57f8967107a14e448b854c967f28d45114b3d963a2c040448b3d074a090c11e8235073e1df44448af315ee011c09c8027044a119450f4b3d95fe171435d86bd12ce20f2563c2c5158d2cee41386e0966f35d411f464d8d76193259ac6bb16671af441e4b31840208240318642965f194c4134b2d8bb2084a563c2a305f5249656387fd14a62492044c089160521a62328868808f19140238a82963b2c74596838d1605244657e82a916e6244402e8355808a0d5248cc9191d7d2cb62e285de9657295450f409b813600a40bd45698bc615a2594c6b314ae287a593c84701a60ef457e4b2588d6189a591c43b0e4d2c8657f88cb0dc12c7e57f88cb0a9d075e0eb8b0c963b27f457e8247047a171440e8b03096e2bfc25188cb12ce14ba58dc377007e13024a6c43b08ba10e203ac07d00ea070a2c3caf3039a25322b7c56f0b0d133e57b8139099d11661cf8458884335446a78da11b46086c3d384208073060c321803909a12c6615489d8956b24a44da48ab9cbe1d764da88ab1cd91c3e10d8ab48aa33ca430c875c85f30a8c17c43bf8c7a15420b5c16b05b61c3a175c3bf05d6159255ac4fb0a022bdc0018217030525a655a89690ead1a260f881ef0d1104c658184d5159612a40f78af6806b02d401a813083872bcc0e18b2b03890c2e2c58acb06152c5e4cb8a28962b162c4b387f50b86189a589c1ef14d72bd46ba8a6a86a30d4457d4b11830220dc2b042ed83e21ce4176408993120222585caf102b626b2584c51100061a8a037c06f025e060a583c2790fe6093249ec1f71279) (ReplayFast.packedGroup 6 0x6344658afb12c6114457c8b4515ee2bd4282805a81bf2c0c2a3800b1aea360c2e98db9070a2bec4b18e5515f216e457a85ab1e463db4349853f11362bdc6c6883303de13345a2839f0746191404d8f41074e009c43c86650db20abc2c789c113221b5c7248e630376397c2f889570c0a1d7474e86230dde0f4413c810c8183087c4c8405b95f6258c52e853f1002162c1a8862d0bb21d3a00ac0451e222c0457c85b9001e2c0c2a3800b1aea360c2e98af50b563db46dc805b002a000400b83a10e220a745a28afb1caa2bdc6c58ea914ba258c27d80ad0a0a36647688daf0302083c4e0889f0a7a244c14a8e4110f2084c15b86d71afe14641738e63105a3d042f889911c92021c74a83311d7a3afc2a085111246064434f89a480b7030402d8687008a3c445808af90b72003c5818547001635d46c185d315ea16ac7918f6d1b720384060805b008a2c040078af516062be40568505020e2d141d283a3120203ac2c58831104e1afc06188cd01bd041e57a80451602141405684fb01822c0c02d868715f216e40078547001635d46c185d30b56362c6cc8daf0442061c07580b71672218c2eb864504a2128412b810f15ea0114580879115f2003c0568505044203ac05b8b030cd6061c3228106821f1f9408785210086039443c8d7f105a08040958b091d522c0c26486b7096a12c47b68db915f2046c2bd838902760f7479881e51e82116421f8afb035e297448987970ac611a441981e903ce1c5c586818f06de0b240c141e59da23c4419789c1052a390436b85ff132239240dd86050c12217c79186a703ca203c74a886b12963b243018eb50dee27ba100c8390bc62d02087c0c11606061c57c804516022bd4056850501d602dc322812b1612003c59c82510fca3b4475484a10992016c25a84b104ae0cbc35b8547001635d46c185d309f6362c6cc8daf1b72270414a86871e2216e42d58f231eda084c29e853115f6395c22c86011e821f6472086d71cc639e4302860910be08ac41c85f310f2046c4a58d7f07123a54116822681c32bdc6c684cd168a0bbc1d283a31e8224041d38ed112ce27f43328e9510f2163c15786d9132227043d6829501c23b447a08f1116023db407186c70dde241472581bb1cca255c2f883c90c463a744b282eb14ba39043a8810f126a155a070c2010f32169429c8e410a32392457281bb1cca03841a289570be21db474e8432840327f474a8ed11e820e945818af7099a3c447b68201074a2c041a083cf0689080674e820113fa3a547688f1116020374070876d06460f3c58043239c8239240dd8e6508a5080623586bf0b1a16040c2862b064609e472082011c920f540dd8e651e62114a156c9c1052a26443d685ff1e460b047248f311e661bbc15683d513f611ac72b87bf12d609e4400897e8663264472489c1052a1b5c73185f11e222c0479182ad05820cc4735445392ae17c4219c3c90c450f3e4a88a35144a2cbc0a3434596aa1bda1a0c777194632dc6c6846b0d7e16342c08759030a18ac19182791c821bdc5418e4905d634ec69487b485d712ec45841279602196c09387a10f3a1e2429542c985461ef2116c3dd1e6108ae7888b010aea15e43b68e95093d03ae06688010e9e259c075422195ea13ec58185471aea360c6c58d991b5e01145808505015a030402d84b509621a1c57c85b9001e002c2e98f6d1b7220c4413846f0442064437787910cb6198c06f80b9016e2ce476885d70c8a094408f84a104ae10cc75484c90af23a54087822b104e11643708afa84573d0410f81e4844301145808af5015a1414418846f0186030402d8687044201145808af5015a1414418846f018616ac3f442218d2e06142ba8583149e2bd4581800f15f202e405b8b3910c6175c32282510a4e1f94219811b071204ec4008756843f20b46bf887883cb390419789c1052a3c445808f2313221eb42ff8e490582269475e8ebf0a821a8c72a8341068a0d8c162803d161a1114178410f960228d422941079002162c17540df8b562c0c4b3858b0d7e11b42a240c180b61a1c0228b0115ea16ac5818af903de07dc57b850501822bd40f78af70a0a07c433185ab00021c440ff820f15f614f41098a5d12c614643cb88330d2e06142c184ff108217a447b854481830c4c43186c9030e262c06f405b808a2c0457c800f16062bd42d58a0d03ee016c06083a507421914431818701bf07bc57b8801015a14144b381fb0c561b243468185018720bc40d856081832c0c0f78af703ee07c457a85ab094a13542b2850510c60004388820f03fe2bec29e821314ba258c279851910661a5c420858311f20614228865b0bd215a2022caf9001e2c0c57a85ab071a12dc1548449168a2bdc02285ab1606232c19980c1062600a455b8a2481832c0c199805d0bae232c1c68b4515ee12dc1e08b0501820e3408b8031127903064318ab5021e2004396868e808b129443284a303ee00ec4318b03096e2bdc57c886503e20a5c57d8a5d0089021e4a58602810b254c5a0404595f6258c57b853f0b162004422862d10820524083869680770b2457b403187ba0f3a007cb030a8e002c6ba8d830ba62bd42d58f6d1b722be412084ed045a08cc5ac84e309d23d0457f8ed10b72037c1c684b7055211242be8ea90fb239041c2800f16060e3425b87d90552))) (q (ReplayFast.packedGroup 6 0x259c282858b006614e44188297160103a657981ef15020acc074813b027e05041f0889503de2bdc4008af516b207e40f8868913fa162c2b8831515fa137434b84d50ab2100c30a84b1083d03a615981ef15ea07e4074848b13fe0fe2074c329056627f432a8afc80a300940f88af915ea01440fe86b5149101466db8991004a2bc45358051004a2bd457f8af90d6a07c44dc405195e6015c231813905022b7a019caf31002120c31685db0e9d00be57881f1123e1362012caf503e2009457b81ef15f2169c3e7802f0abe09e43fc8af300ae041a017caff02a22bec4b5802f050e009457b81ef15f21f3c2d381f3194603e40088af103e2014457980330abe2ac4087885d0c3a03a2083c139048503a657e873b0ca9014657c86b30eb500be57f802515ee07bc57c802f15f607c44dc86bb0d7a209c438402f83e607d4194402583e205e4012812915fe05441438ca315e2096c057886f03f207dc0178afb020e07c4074824d06520144087800116a504a609481f903ee00bc1948afa804b2be42d38024835f34a43dc8af10242271c0fe8d3b0db603da094c15115fe16a41438ca3015e2bc412d81f903ee05e40178afb03e2014408783ab15e625b418480e7025105e60178afb02a20a1c6518af10fca1f3c57c81f703f202bc18480e702530a1c651803f0652206438889fd15f9041e5ac8670805f05441438ca315e207c457f85a912d604a40a8880115fe16a44b582870a7e19f40bc81211a521ee457889c71a7635144df87591946041c017810f0e22021c57e412995e6271c3fa812882f3200c57f415d83e22d642af415190f20484060881702a22bdc3f9819f15fd054643c80c1102e04840f881ef15ea1acc4dc8afe81f303e457b8af5099a11940088af102a22bdc0f78af915ea07c43598a4882a32bcc0fe805502720a040bc805704362bec52a8aa081f334a43dc8af103e205440ae81f1035e07f407c80010fea2bd45a98afe82a32be409081ef16b221e40fe86131a7620046a289bf1aa2054436e86e30b16137455c8ac915fe16a44b3862d0e8a2bfc04241b395fa020c1b0837106b506be3f98aff033f1acc0f88a6715e905760ae819f02ba34a43dc8af103e22be409081ef16b221e457a86131a7620042c58d45137e353c6a885030dba1b8c2b884dd0f2a2b2457f85a912ce18b40428744833f2bfc4018af482bb2bc40fe80c1102e0a1c6518af30066048416b8afb12de169c3fa81f115fe04a62a686e115a617bc462821d0569015657981390fa90046094801103fa04840608817034232dc1438ca315e22bcc2d3815d030e2bfc0178afb10a624dc2f786510d76209a008c129092634a43dc8af100222be409081ef10f22bdc0d08613196e34ec4008d45137e1b3436d8aff128216a457d81070a7e25ac33e818480230e7c09483a515e22bfc008800d03e2170c333819f12ce2bec0f785d7047a2bdc01b82d70b1601520cfc6b3068d05e657b8d8d03de35d46db882a82ab1cbc4c8414d904e155a0a1c1ef0abd04a60948af50f9e169c0f8810f00022bfc328856f043904a657c81f90c89048657c8db916262642087c1f1062603e457a8af914ee07f2086c8e115e9041e57d88f514ba04a442240f9862603e451c40fb916a06ca07cc64f14d503de6a289be81bf27044698b131b6d03762948b0081832bd46ba82af1322144c0f78db680b705e40a68155161d01163fb8680803b0084011801d160212dc4f2404383de1dca01dc26904ee2c32012caf90fea157a007c00f15e100564b1883711f9003e57f800f1606151c0058d751b06174c57a85ab1e463db46dc8af90b7201145808f11002a017446583330bae3b44754805b064211647a08025001e2be45818015066601742eb805b08b23d041908ea916da232c0228f11160216e42a3800b1aea360c2e98af50b563db46dc81f7074604ac2548b4509aa13242618af71b16050c01d84fb1b320fac6d789c1052a010c5818547001635d46c185d315f20e8c5a28d8b1b322bd457b84fb1b5e36e44e0829516da07dc25484c309aa00ec1f5825d0992095c28284591e820c847548ed111963c8c7b689630aae021c2288e411d2a18f436b85ff079234a443c8d7f163a264472481bb12ae030435b853d0a0e084c28c80dd033e06542bd83891a9e34ec1ee84ef1e62105c311899d01bd037672087691e460bd41788305066e3af41608121083219a407b877e8183258c57a8af7106220dc2c588fc8087395c30080c11cae2be457a8af70a0a2c041908ed11e2216ac3d680dd04ba095c3b487e506423b4435b80f91d2a0cec19f833d129615e447485f70a8a17cc4b9804305e2111407d40f99cc639e43028f1116023c8c4d289571c923ad4720860f12a219ec290851d10fa217c02c85f504563af475f86a306c600f407c8abc81bb20c406e894b0f56207c070854481bb3a544d28e491c8225445124025858e218c1d38329004a259c4fe8a251d2a18f44a888791c821b641c289c10dae17fc1e480dd1c82259c7a08267100214cc332868d0f6e0abc56e40dd95ee36340f784cd168a199415785bf0b1e264415680db01ba000c7248541068222cc0dd89ef0d4103864788a0a81bf27d474e405b960600547688af90666017446580451e222c0400785ab15f6155c0438e411d2a037c05c88630c8a) (q (ReplayFast.packedGroup 6 0x13b457f89b90b6a03c435d882712ce14ba016c65915fe0e7c01643cf81860612016c02d15f6131c578402d873e01645788ad30dc2231410e85b512c610fc01683cf085e1bc445c853b10790f3e2cb89b8805b2c041e78afb15fe2b4c370802d0c0b231410e402d8b6a1d044dc896316422c0457e84b705520e5421d854d045e0de459387790059075e75e8ebf02120dac1b181d68a5b2bf415484b70bfa01a429645f3934217ca25dc4bb051917ee01f85fa8c0704e423181fc8907114c24145f99aea241a165c5f9059517fe52a8842873b0e7446a45f782c217da21cc2e7087117f657e82a9096e0d722fbc15b13710fde4c3886685bf07e40fb82de87e70fcc1fb81fc846b36e411a8db68a9f153c4ec410d83e2043210bc97b042e086c46d459b8e1e166a293c5271e2d17d61908a068be7365419241e590d607922f8c4c909862c3217ec2a905f9136e57c85c309b517a64658afe8bb7295455245d18d7628822a7c63d0a9d16fe0e6804d00d916e619f8d770db1111672484448b6f1f3c2fe41b5836a2bd21e7c395079d165e0b987268b1f25bc383457b92a21d9a2b8ce4b097515b60f089a08ad309e43fa824887f70fec5ba83fe8acf259c2e187f5110915962318076845b1a1c11642f58ace210417a856c8ac73cc44fc8f328aaf1dc41908afa8aa729cc2a284688aa3169c3e587ec8a8f047469444a19a761282241ca07090615164948e5e8a872bfc2e185de8a6700d40bd44fd92a213f2143c46514ba2bcc1408139009207f208ec287137e255408e802e8a632be435984da854b0f2c15241fd83fa2bca192cd7515ea236421584fb1b1a241a05fc3251c81028605f80a107f514b611586428a531a1c54d84768a4f21645848ec480ef2bcc02b827b00ed148e65b877702d114864df87250341104e4838725082514761bb8ac680fb2b6c03e87e68a330a8c11582d08a272bdc3278a88837707cc0dd451192ce2a12283c7f50abd140e20b878a89ff2c0c2768b4489ef00bc48344f18d821a5a060c8c9018113be57f8963119214ba17fcafb12c60bfa045c8fb0116150a26ecd9514f506860d089bf12aa047450e44a1868a35144aa8d291439127e2058d2882f317440bc43818016105c2e9833f0701126600584170ba61e2c1c0448f95862082241ce7b12ad11b673d89ee88d339ec302445f9cf227ba019c7ad0065114e3d68e64889b1b5c01944458dae3992219cdad11a510ae6d68990883f151c6c240b18162360a20bc0b11b09002e058800a8347068c27b44138346163a205c1a31b010a1e14384f088070a1c2db41a1834213c21fcc52d15e50f864c08b288187030c0c040a381462bda1e8c72b16a5018e0318af28073056c01c4205840a2cda037c06f15e5097639a825c844f175c113420f801a083a03ac07515e50f3e16a894c87870e2c591423f840a08fa0deca57037908861108af6833b16a40ce423b84762bfa0d8c1b115f102160428afe86eb194c57a4087810e2bfa00ac8c50029010e0218af882632afc09842d784f6188201ac2d700690cc60ac833081cf016413c80e70c4901461ba805087572d0457f40e381b6038a1c4c967104e24fa0bcc5d302f10e064e088d082f305e4468437194ba104a1a3c6b30b9d0d160d085b686830e7c2ae433f95ee362c27d8acc81db03b404180ce835b17b40d6433d8b1a18dc35f41198892046219dc5b5169d0cde4b3883c81772be43fa80ba813f2654439409d813e02741784331826a02aa177c49905dd0c8e72a8e5f052d0c5657f89510b6a2d02182c07f030506f6105846515e606f45a5886885eb2bcc13c813b15c10bbe5388a9e84432bcc13981ef02e60882175caf308c604e4134828100ae2b7a0f4c1e916050b262c5896711f90b0639587c90f8d040e08184f2855f2d5c57b42ad9a9e3544573866915e21c6c3748af2852f259439989b4851b26d44ac89290b2d09de1c0845f051909a6579805708c6015212ec6ad1175094e159888e849b259c133423d82f600dc546423b92b622f2116ca9b141908ae1b2835f1101089e0f683c302f508865798af708b6028a071c0e30f09087e232845b1379083e0f689d084070de449b4201807a2af20fecadf044907a61cf8b4883cf395c57d83210c010796407855083772bdc266840a8363056c12941af914a154a0d6c6b70e990676400853f12d619f20bcc6d9138104b6579815b0259059631a89610c51054657b839f0145050606680c91459025604a858e80eb2bc403a81b0827f06b45784129889e10ac23f410f90761582084c2030d4503e657d883f14c22132051caf309ae0c44051806281d3246475e40c1907e2022039c44915e1014612e84e3089a0672019c5f10bfe24a47314011802232dc0d088790182048440b87f9033e2bfa012cd750db1004657881f1004a004457b81ef15ea00cc008802515ee2bd40f781f115f21ad44dc8afe80672bcc0b089b915fd00be14384ee80232bd40128af1002205940178afe802300440128af103e2043c57f802f02b62bcc000891f15f62974524853f02b6120c247896f15f62bcc29f88010cfa0422008c02500e6004469487b915e201440f781f90bae059411d815b15ea04845798d3b10f21ae46a28287035e26fc6518d4f1aa22bfc0f485a901d200cc16389ca8067119457b8af30002) (ReplayFast.packedGroup 6 0x17b42f085e715e217ec04c8aff0b6a0eac31e8af70272119414082eb066e06f457d821300ca1b74340409992ce249c016833704e61052032caf7099a04e40ad827303de028c03184250139005e04480a70c820be422d839f15e2057c00b805701322bc400b80a700ae0b5457f843f007e116c0328a1b0d761af441385b50d2203bc3f8821d111a213a04ccaf7027213341408ad504a6193c0ba406595e2005c31284ed0e5626e457f401785f22bfc578839f014e190422d8afb12c6123c07284e709c2005c0728aff15e22bec247896304aa10d450d821d0d761af458888c5077e08da00bcaf7062204e426682b9105201941d681110002005c37f8afd0e8e172c37a84da80cb116c1cf8af702721334414831105720a0421f815f0c82018c0ee8763154207d40f9864f00b2073c02f806505ce02642aa84d30151136e39a88b882232bdc14084cd0272057c22d85130c9e0234047817502221f72269c32b09a508de11b8682875b19e437586ed06a10c5e57e8829054608ac2398487100d095639580e509da26e457f40e585f22bfc578815f087e2bec1cf848f12c6029c320845b0aba0b640728655062e2bfc578872b014e19041cf843f0aba0b6412a89b8862f2bdc18882810c9e0ae43a380a2814f022418b8aff0b860be422d839f15e2057c312864909da136c20882790fea028c57b81f503e6094c053410795ee041c03180530c9d0c5e0448aff0b860eac1d68aff0b862bec17c839f15e2057c5588afd0bbe116c09c84cd09fe192418b43ad95ee178458a43179052170c26d841104f21fd403181f11371054613c815085f32bfc2db8b03075a0b5422e89670b862bc40af803f0c4a1924276841109b609e43fa8af7062e014c17c8afd01a50be657b83770e220be4327806284ab13b412a464995fe170c4b386bb0d7a209c29743ad95fe2bec438873315fe170c578815f0e6a0eb43ff8afb0d76176c32483f88e6709c4413472f8b8629fa2bdc57b0dba209a32acafb142a13cc41b821c8b5b2bdc0f7813904e6118c0ad805712820b9456b817489bb2bfc4b385b50fea222432a8b32873b0e7458042cf95ee362c27d84dc814316b4167404195ee133409c864f1506028c03186450082028238dcd3d0eaa12e46d08da301c625ec3d385568e2f014c3014639809e05aa114c8570ac608a431c46ff80f60ddc173891b02f512366c5859489132c0455689090cba1232089c823091104460bd80c702260442378c6b309b5151635a89c4888f262c223446d88be151423646e3874604aa36ec7350d7626e21a9c3531c811b6e3638e9c8daf0e341548449096e15f2366c04907c51b2672a8afb14be1ab2363c907120a0a5e7258e5f052d046612d803f02311b06537859881c7368c0718da08043008c01088da81b3036406d85568d6b006400d88da8d5b281c53783f481132c0c39c808886d308ac330435995fa2204460864301060da41ac46a7882e009406f46399e623ccc42b876d13f218e214cc79305311a86435869d9eda25f2347c39f0f051a2638885328cf7285c57d4665807e0ddc1548b1b16ce24aa312c39f098d181e21485fc8b1319946ca40c19596162406045c99eda204a247caff0b9213ba1dcc3a513120f021c9c08f0c890cde02c84650dfa07f20baca31151503960168aff01ca1cac53380f115fe1954413896701dd03964fe80e516021f3c0168aff0b6a2bdc0a181390caa2bf40ba846301ca2c043e7802d15fe16d457b81430272195402c833707260e941cf8af10cf607f45a186eb143d0e4e09c802d0f9e2d2439c83b913122a6c4638a67151e181c375848f15e105d657d8b2102ea1ce417681e915e219ec1c980f10d0105d657b813915fe16d401687cf00b2157c53386570dd605d45a1888b0c491a0657f88270dc10e4e208839304e62d0a072c02d15fe2bdc34080e515f91a061c687cf005a16d40a18139099a01645a484ad0e720ee4471833506662c8453387a315f61bac121467d8e2208f2072caff0caa03922a4ca0f064905360a68afe860b01dc182428d851a3a72290cd450a410d2e047834b0a9119ee0ad8161082117ce6c685f28ccb102c39289a08cb30d1428186590dd22bc20a1c1f10285181e0ad8af08b6f1ce43e941a58cb213ec53d40e595fe16d4069894b0c0e16dc07281a48cb32684219433795fe09cc20880f1066d195639a86bb14cd00b6016872b15ee04e43d887af0e7207c437c827900b22bfc1d5894b15fa195410f81fd15e1195657b8b0110aa2b3a099caf702f628f40998b31038903d64da846c80db03d4036402d862a00b2316c951071101a60348aee862f10dc18b402d805a2bfc2da8b030bbd188e6ba86d88c430f94467402d8fea00b437c827900b22bdc3108623027218b21aec2a304560d72316c62515e211940fe461d8c3a2162312caff0dc22b4c4628a748c472bdc37c827900b22bec3018af08c431be457b827900b22c043108af70f9e2bfc3708ad313fa16d459088c7118a2bf410e895d159d188657d860315e107967b681e48b371dec2cd44339b1a36542fc84328c3f2a6c3a4461d8d463b1230ac2a9096e01a2309cb0108922bf425b82a913b201a404545f594be17d2307cebd06d63afa1face490905086e10d8a2e87e30fc41fa8224885f390472f88ab136a290c483402d805a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc40ad8afb02322bfc27184e915fa0ddc4b78435022a171c1198977001e211c46281ab00b214d429d83e3107a25d411b818d0ca60e9c14e81b30c8600141af86970cc206841ad41ab8bda2bfc08a8afb12de171c49b858b0bc218a20d4cb01028e16a442341a18d0e1f8208acaf1007e005c57c825b02b6046427184e909da3c8c57f8afd06ee3a542f68cb715f610b443782730432176c0418d75022a3c441c6867f037206dc18b8642822b005c6dc83451a52068420b833f138239541c08363079210d45788af904b6056c7688afb0b7a25bc7548115118a03ba08ac3451a52068420b833f138235fc38a835908de362c57886e91e8213ec4188975030234f450e8907120a0a5c74e83ff040e22cc14c813f022a24ca0a3caf10a5a19fa08cc58b15f62bfc57e85ed12de005c57c8af102b6096c0a38e95002e36e42f68cb7068a2bc457c825b008634a40d08381082e0cfc4e083630792362c57e8051007e056c3748ed109f62bfc1bb8e5515f63aa400881f703f20d646ba84e10d1e3d040d485c7016a1a4c1638d3d143a241c48282971d3a3ac4273886b057a04645788afd086a133c788867f076a132429641199602007408c84750dcd06a6578803f002e2be412d815b15fe2bf41bb85ed15f621bc2ed8083059a2bfc57d85ed15fa0ddc00b8af915e2096c01f815b10de176c0ea85850d9e08640fb81f90d1e3d047548e951b7232dc1a280431a5206841c08417067e27041b183c91caa00441ac84e11aea362c3748ed109f610d43018375002e2be4578815b04b621bc367803f15fa0ddc1c681a9035619fc16b83bb036e122c20043759a7a3c4450e885f0db6133a166cb01003a04643734147897e09442e380b5016617ec13c82190c8a2c040808b05086a00541e0897505ba17d434b88c91196209c1ba8833029211bc11688ff059a051c48a8a3315d9180e57d896f0e3e20dc0ff45fb8b160e34582801512de005c57c85c7016a17ec0c6855304f208640808975104e17d22fdc22f09ad0b5e2c5896f05ae16a408045f5952621da2edc0cf0b5218dc4b8442994b2260a16bcafd096e07bc0f885fd076a219416e81230d2e10a42ed421992de170429d82d6841b119452e80a2811b0cbc0468219041917b600b869b15e116f657f85bd09dd161646485848bb720cc479455395f205b40fb80bc89af12dc1638a0c80d704e426684d7105201aa1c3ceb1070d137e22f84df08d91546539855309bf137c4254451899e216c78889d7072e11421c3c85b070d149e1cb855086cb0d944d344cf9d523c8c75884e710d6243430d841d099d0aee74e86c51d620a4c15d869c86cb0d7c1b28b0c8623248c1b381e10621114630b8554883b3c8c79c8f3b1e623ccc3778f27083a149a1c3cf13070d005e00b8aff12ce22d42e1894b08a1175636185079e262c0479183970a0d0a9658084490549075e37b81d6802f005c58085d5071a2c0c40e45d595e2005c57e8b010baa199418a45d595fe2bec2ea88c70f75175657d87cf002e2c0457e8b03096e2bfc4b385c3164217545818b21096e1fd42c580bb0ba60f422eacaf7099a2b3c2528651077e1af441e45d390ca00522e5c643150e060a17fca5d05fd15ee2da89b90d7a15ea2c7c83f0b1d16c639280f68b5b0c1413241d79d3a0ffa0e9c1d70006074a267c4db099d168e182828e841f1be4107459b9d520ffe2708eb110be139c1ff45658d4617221ffc61710d626121ccc3ff025e15921c3cf17070d0db657e808306da0e622b2c18306ce202a2aec6090d8a217c350455589b63ce4267c4cf051d15463b083048a0f144c4c244cf894e0c121c3cf131602141c38184a7060a0a3c1c383970a250dae78b850683db07b426743639caa2bec3008a6f0899074e75e8ebf0d460dac1b181d284bf1274763825e85430a8430c451d85423caa289c80f0c31141e4078f2a89cf3adc76544e19d6a1832005c00b0ba9137600585d289b73db42d143b79eda16c2182cf6d076d070e05b8304826704cc579406980d22bf2083c463020d029e0e180a689a716a4316410f821e0602213c50715f10196213806488fb16cc43a403980722bc2050c737014105660ac8af28233056c08c44758c2a2bf221ac7310c3d0a6614c8af68817180c579425d8aca2bca107c74715f503ae3fc825c819702dc10740c98192032c07543cd868e11f21dfc6dd15f10eb63788af8837706ec57b43698aa22be20d1c347034500d6006803486b317d43644347823a102a188c69f11510bf632289cd079a1a1c54a42f9853a0bca11bc23715f90a161e4860a84ef17843134255944e3a72129c3a104a508de1ac88c106d1077622482fc838b106c4fd841d0b3505660ac81350fb5070636886aa837b176c57d417584f209cc2084017862a005a088c4c9050a09da044c8270d320602032c1c1060204ec13c8756802f2bfc2e18aff002e019426e808913fa2bf2054c05715ee0a0405480e595ee04e445640a995ae02a2044caf1068e2bec359808912ce1bc43fc83e115ee07bc139815b027213342318a830b5a28c42c68475150a1bf40ba889900461472054caf7013204e4266846302b207cc0ba406580ca1aec35e8aff12ce170c41e40a78fb607142328ac081331914129817a80cb005c57f89bd09ba2bdc0448139099a16d43e783ab12ba) (q (ReplayFast.packedGroup 6 0xb366ca8154859309dc43542bf843a2222144c95105120eaa15cc6c51d6221ac15e81a0856719145a442ab941a12dc78884ce8343216c4eb861b09b6099418284a71e7206841cb8f1085331af451042898b5e218213ec59f13e109de4d184e684d73aa427042599a7600ba125c04f00a908de4b3868c8467279c4f48153104908be6518cb70382104a011c631139d007e00f80230b9508a657b813904e6133451841db880e11040ed422395f60acc169825882af2bfc4b38156843300f42df41ed8d4615720f0c0b109b9075e211850883ab36e448241cd8b020ec20d9cca3036506ae6518cb703550706651852283730c8453941b795fe22d437041b3996e1ddc04a41ab8eee0a220d4cf190a39068679c844b0839065e72a8afb0d820a220a2c5130c36112c791413f95fe231c3704133839a09ec366410195f625bc0e04005800a2bfc58188c712ce03ba07fca5f0aa100863648a070e2a00842b640f7827209cc231871d005607b205acebd1d7e15041b3891d03c202d206ec27b1699031e58188c7132a145205ac70f0b2902ce7a0855480eb09e4542405b92d616a439440398346236201ac5b10239002e7a084a6800b13ac00b8af915fe259c5788035000a09cc21685c7108d001657e8035000a005c57c8aff12ce17a40a383350666002c578825b02b62bdc2c58acb022a0684299818d107900d60a28b01002e2bc40058005006a00e457e8377007e2be4139842d016602d457f85c704b6010c27184e903de1dd44c0815b12ce0eac29785df119223142b9807500b6113c3ef82f3027e26b408d82a3053a08dc0c1831b06c203fc17b8661032e179c2f7868708e60c0c41c813280b707bc0ad8afd14520bf4344403995fe259c0ab4035828a2bc457e8005002e2be401a803909da131c06e80b3018d00e600b8af9000a002c57e8aff15e21a6c0ad825b028a2c0457b858b159604540d081a9007e04040d584e906ee01441d5805b089e1f7c17987d1135a046c151823700720d8433085e70bde1a1c41c405b802e36e457886e90d3632dc1a2800b13fe34f407b800515f22bf457f8af7022a0514580898102b6259c12d858b1596068429788c91a5228744d0871507563d047688e950702105c19f89c11c8211341e4843508963c447548a231452230c5088a53149604d43f7886f114602cc34489df0bca23cc08d805b0a5506ae57b858b12ce005c05e82790c4e178451f4101802e2bc457c8afd028a2d6408080dc83532bfc4b3815683432bdc2e3874b10de19d43ab414595e2001457e8aff0cca259c0ab41359c820fd40eb4115918a0c2a080c01715f202cc00281f70d1103760058b0113020ddc00b8af9000a00d412d804315ee2b2c2c5815b0d362bfc4b384bf10de092c0f8875700020a7433a874b05e604045808af71596162c15582230cba20d406e814511e5002e4fe801715f22bc40ad869b022a2c040058b5915fe259c002846315fa06842e38233016a02cc09a8139099a2b5c04c85c50dc628fc0c18a310b1610d4007840b00b21784314413595fe2bdc2828afd0342005c57f8af900162bdc05982330b8e2bc40ad869b12ce0014231852f07562314344818d026a17840c086a90f99068600b8af915e210b41398af70b1609e434d8aff12ce16a431385e10755055e2d487c282a71fbc4028b0e828f17042974119918e232c567411593fa2bfc4b3800515e22bf42d487c30cc9002e4fe8005002e2be40058af704e6094c2a98aa715e1002e57f8afd001617a408a801715f20cd419987a3017a162c13d827912ce16a413b8a24801704647888b0109f6005c57c8115028e02f41398d8b04f632dc1a2800b04f2162c7688e9515fa2bfc4b3800508c63c8c7548db9086a35d457880b10dd212fc19f85c7016a02cc00789c1020214443228d3d052a2c1407b80651afe073438a8669021200cc1e4860910be34a450e8907120a392c24185c908b23d02049c2bf0125046600b8af9022a051c05e826b04fa09cc2c58afd15fe259c0028463071a12dc2568b050946130c4b488c70e621c2409d85f50572000c1fd8119080e0dea0a3c01715f2056c57841258e96143208ccafd071a12dc2ac82c912060ae41b683a90731045600b8af903ee00140fc868913fa2bf2085cf110dc9030642b856304522c3c3f7840481270edc2d140919e46186c26784db1e22149c1474005800a2bec4b78aff116a03ba023cf231d520d64362886b057a3a747588450800b2bec4b7801715f22bf41bb8aff000a2bdc13981ef0eea2bc40ad825b007e014421680bd0b8e13a442384ef028e2c04023827114aa1a94211883d042a230c0c6844f074e2c2c14e80c1046d011e57e8377002e2be4578825b00a2056c0028af704e607bc05e84e9007e2bec4b78aff085a171c4238147160224dc277822f016602d42f6800f027213345418047014628c42c68091012604940858afb12de14ec2f08628821720f4237818d08ce113c3ef87d10215030619582f0800b2bec57f8afd12de005c57c858b08520014138883f14aa1a942c9858f159606f406088270206052446388cb11e601642118af10e5a19d434b814f0e421e3450c887702ae054c3f781ef02722b3c58781fd160228cc233400595f62bfc57e837712de005c57c811909d2138c578815b04b600fc0d4801715f2) (ReplayFast.packedGroup 6 0xa5406982eb06c6128c27b821716b2138c2748aff164206dc74a83c91aea1524364826b0272056c4b1827b0dc2122c72a8acf1e223b442768f4115ea3c8c25f8e411c92397c14382111b1a001c0c881c9014e23bc47c8ea9057226d41b08556800f328c2018d29023a105c5788af30dd234f401789a109ca01546dc89c109ba0a5406982eb06c6128c27b821716b2138c2748aff036e3a541e48e55097e390426680fd11b6023412b800681fb04e40ad896304f61b842458ed109da3d047918e491cbe26d41cc40d38632328c2018d29023a105c5788af30dd234f401789a109ca137402a8db913820a5427b815b04f604cc2518aff042e2c8476884ed1e8213a42718b5915ea3c8c57b8d8b0e2a13ec01981b70dc2258c4628e950792034c2e383fb01fa284c1b687e504ae06343298d751c960e1c135812f15e6085c2518711047a118c579805702b609ec0998217094607f418081c3039e0a8c158822b03320f5413083dd06720dbc165412f86463a7413b886b057a0b04097848b13460682160c6a31946100c08e8417005e268427289c109ba0a5438a8033079209ac72583231d3a09dc43582bd03423aa475840d39946100c694811d082e2bc457986e91a7a00bc4d084e500aa36e44e084dd052a2bd438a8033094613dc0db8e9507922bfc4b186e11b16056c13d821716423b442768f4109d2138c5ac8f2301a612fc5a384631c82122c72a8e49058206446ba842f07310c6625184f715fe2bc4579813304f6056c10f8ca3080634a408e84170dd234f401789a109ca137402a8db913820a542768f4109d2138c5ac83f90eca0bac1b18d750a9203fc0db85a906310fe657a84a309ee2bfc579821f00aa2c842768f4116b216a406943199da20bac72a8e9515e6126c25184cd039602343518aff12c63c8c3e28e411c92397c4da8398811b023446d428791563a7413b886b050d034e5788af302662bfc251821704f6056c24d89631da21f142a680d31c820de41608e550e22015c06e845910c60c040e181b105460c640ca819305e10b065788af302661a8c65184031a52047420b86e91a7a00bc4d084e51b72270426e82950e2a00cc74a83c91c92362c7918d75042222ac75482b8850f3c8c42f81a1121a167c30d81c51475015657884f715e6056c13d84a315fe13b457a87cf15a61b84462821d14ea087c16083f900aa013c24b80e50c8a0a1a160caf515e6128c27b8aff15a61b84462821d0b6a02142768a7514b229341d589450f9e2bdc39582c115da0f44587802d1546076224bca4d14b22b4c57f86e1118a08742da83ab128a02143e7872b05822bb45878aa303b32bfc1d581d9092e178c3298213167513de57a8af909ee1acc45b450990be13e42ea44f795ea2be43e78af10a222bd410b8b2109ee2bdc28a8af90a121aec35e850c8a2b2c0456781f109e1144657d82eb15ee1cac57f85b5084d143659d8afe8a132bcc27b8af702720a0425184cd01ca2bc457a8aff0dc213c41df882703e2087c0c3879b146207f4322804900d50a1e57b8139050213342da89bd043e2574143879b146201aa27bcaf515f21cac278caf915fe2b4c370860513710a2657f8a35051113be2568a6d026912fe57f8951168112b672086f7026a2d4415c448d89da2bfc56986e112be173a0bbcf231e323c9c79d817701250cee19d8afe865b0e7c23940399aea328c694811d1afe2bc401c8af483b7115c19681da887310ec1738596870f2bcc37486c909060bac2468e4a86eb01641a843659d520fd43058f2304be0dd42ae42f582ce10e212fcea911d6281c362886b057a0e1a111c5ab010d026657b827515e609a438e80e502da026210bc9fd15f90136754825e80572bcc231831f009a00ac11187a283a3395425c8217032d0666151836482973cc479986ef13f62b9203acaf308c61c1403a849a80cb2bcc17a815b0f2a1e3c34b84f100ca20cc0e888ff122a052c3c48b0f15da0662251cb0315fe16a42ef42278c96089a245caf31d7e2cf430788ef1102029a0e2cf311e661bbc0e2447385aa1732233c0b90c710a7e5808449053d1166579815b01ba218c11e40ff95f6395407f445195ee362c27d859888833c4c7918e951d3a166a21ec2790b4e050a219cd75097910c657d88a1149a1b4a216c66f159627b452a89810e410ea62ba878084232bcc69e83a8800f072c10880068833150442d44138afe0d82203caf30e2e0262202c5a70cad0e1e7248e5f136a3a7402383868803141415f80d70a0a16d415f80cd07110ffe056846f01850fee2d585b508610e2e21e838b0ea5016e7988f330dde19a44fd805b04f2161a1ddc4db094e16b21d8cd3d15e61ddc117410b872e042a1d4c6e909ed0e6675482b987ea09ac74e82b8812309dc135886b057a3c8c13e89d701210e4608486c486f736346ca8a7b084210ca1bac6b501b219a201ccca30eee00e2166cd8d1946047465b88ed068e0b321b6cca3005e1ba46dc85f912090d9e357839086c315d4317855a86bf1cac3c8866f0e150d6e1168722869728341a582b2865713f457f43178aea15aa185c905084212e2124c27b0f46092216bc2d715f10c0e57f80c9104e289201cc549084234a401c42fd95ee160c3c988408267056c09942d790c609ec1274089815a141444f808885a73cd42d08b3d0831))) (q (ReplayFast.packedGroup 6 0x1ea405c82b30c8a362c38a83c10066088c74a83c9011e2bcc22d868f0bca062c0ac408f9e821b24135808f15e62cf435185f108ae126a047c047052e24141088d28811b1c4422c404595e601a4001821709462bfc37088c9118a087410f808d15e22bd45798aff0dc223141e8802d0e5616d4251800300d20eac4a288c9043a02142f489630f9e125c0da89bd073e119c21f832d0b2e1b4c27982d910662bac189868706b607640c288af0089023657b80e503de0acc0b8824a80db254c519852480d3000c10b84a31946100c57c8db715ea01a457d8e57064201b43598aff1da216d4401810d08222bdc5a481e90ff61fac1d2838d027a3d0453c8d290756021448b8f111c821bec36f811d129603a469d8d51082e12643c58e95005e17cc30089c107920d92036c06915f62bd40368af915fe16d43e7872b084d01b657b82eb15e101a657a8003094601a40368af715fe2be43598b211372173c1cf82ec80db01a457c86b315ea13d457f406995e62bd457c8003042e128c57f86e109e20efc41381f10e56061c57b80e50565012e1c285eb1b72200c3c5403d96020aa425b8449073a250416340199cae39044758b01072e3c4c79186f7026a117c74a826b0a11001e72a8e9516020e5c78986c91c9209ac2208e5f10be26d428380d9072221aa001c4a309ee13a42718b59042e2bc40038afb0e22250401e84a3042e13dc5ac84e309d22bc4003804915f6250438883211cae328c2018d29023a105c26e8ed115fe13b47a08af51e4601a47208003090e0cd424882c70bae3aa40c6812b003209d44dd81371e2235d436c85eb0c02012c0038afb0642395c25184f709da085c5ac84e309d22bc402480691c82328c2018d29023a105c26e80191aea1b642f586011afe250400182c713763c4413a84910e220cd42eb812b031a3aa42f48ed115fe3d0457a8f2315ce03cc69d802f141e06944758a73011a3a5425683251b7216d44b381471079012e351808d1d2a02841e488eb0c12281c42f86c510d6243430d84db04ca0c142538f39116628c4047403d960212dc154838d089215f422183c7073a1024163886302f6129403f83d707b60a94162803d00960c3c1bf81e300da17c2050cca30806047420b86d91afe128c4e08db9100602a412c837a811b0234068401989ee2bc40038afb1282128c10b8003058e06345ac84e309d2012457b808e8007128c27b84ed042e2d6427184e915e2001c02480691c822bec1908e571946100c694811d082e13747688f4115ea3c8c0698d751afe1b642f58601000600646dc800f138223ac53989fd1d2a028413a84cd12821c440ad813908c6015c0d88055038e007c0e7818b032a064c2f2817b00fe060c1588199013a0dbc13040a19a7600bc75480a70a92108446c8d951b1a025e056808f816e2bfa00cc003000e2bec1908e57094613dc276821716b2138c2748af1009201a47208ca3080634a408e841709ba034c6ba86d90bd618046bf8acf1e2209d44a087111da22bfc7a08af51e46200c6c680a91b2a34ec017837b11d629cc04781a7011a062400c80a0811f3a54503826b10be3aa405380790d461b14435890d0c360eec79c82ad1166241c10d4079899a01e41c98096803305ec2c681ba8007001c57d83211cae128c27b84ed042e2d6427184e915e201240348e411946100c694811d082e13740698d750db217ac3008d7f159e3c4413a8ed11e823c8c00c8ae71d52000c754800715f60c7c578803d15ce00641908e57094613dc276821716b2138c274804900d2390465184031a52047420b84dd01a635d436c85eb0c0235fc5678f110e223b447a08af51e46056c12282410bae34ec6dc81890196023c01789c10a9223ac53984ef1d2a0234161834d131a0382001c0fd1d522b9c00d80190006001c57d83211cae128c27b84ed042e2d6427184e915e201240348e411946100c694811d082e13740698d750db217ac3008d7f159e3c444a08ed115fe3d0457a8f23100636340548d951a7600bc1bd890711d629cc4fe8e95140e13bc1358a2f10be36846d180e30f4e2c243b686c503c903f66dc89c111d629cc0798d3b005e152427789fd1d2903ce09c84630b890386178812905f5034e25184f7042e2d6427184e915e2001c0248aff15ea2bdc05680b792ce20042d4858b075620f429c8b190b49029e72086f7014e150415c40a79c821bdc27782b91e221b5c351408d95fe22d4077876b0302207c07087aa80d32bfc25f85b30511012657d871115e604cc22c827b02b6118c02b8335016e01fc12e81c306020b1415182b10456072c1688ab306fe0982003cca3080634a408e841709ba2bc425184f715fe13b47a084e909c62d6457a82171642012425184f7091a001a024cb01096e0aa41c68acf0892188c6ba83cb08860f1c1e2833915ee362c6bf83d707ba06dc27d82cf1d2a0a5404688031b72003c38a80330792012469d8069194600bc74a8b01072e3b445738907120a392c241844106a612ea034c2a700d20d5c1b785f10daa095c079817f00a9012658084b7071a112415483c5088609ec0ad81b100aa062c25981c706de0124034408d96020aa41e3840908922bcc099827b00d20dbc406405584ae270a003caff0b52328c2018d29023a105c5788af30dd234f401789a109ca01546dc89c109ba) (q (ReplayFast.packedGroup 6 0x34f401a84170946000401284dd0d4e0a5410b800316023aa41c68af1002200cc00c821709462bc400e81f115ea00c452084f08063085c2518001160212dc1548af108920e746ba8af31946100c69e8035003a2bd427d86a7082e009426e8295002200cc1c6829f078e34a40018ea9072e3c4c7918e5501fe297c0188b4503f22bfc0998d8b0f061c3476882111e82157435684df1d2a0a5c3a081d48063007457a81f109e1006657d8e5700260c842638a5f15f23d0453983151da2006200ec2170006000458084a3071a12dc57a8a0d16922bdc57f803110062be400e803d15e1007657882170006000458084a3071a0f0426a84b7141a17a457f8afb12c600c452e86b116922bd4651840315ee200c6dc8af906660cd400782490a8e0e0420b85b913820d8c72a8d3b09f63b442648d8b1d520e5c1548f131e460074028844908860f1c2eb80551aea264c259839d07ae35fc59e82f50e2a3d0469480ff14be157401786c709bd00c610b84a300022c041c6800316922bdc25b8a0d0bd20f045798031008a00f457840458002085c0018b01094612dc50685e90dc22bea018caff09462c041c68af5042e2be437085b50f9e1cac57d846300e60b841ee88fa80032bc410b84a300022bec3888069000600c457b8b450746218c0f784cd077209d404c8941141201e416382b306960c54506807f05ca032c16283d507d20d241a782fb131e04a44f1403195e2000c251821700d2000457d8a41128200c419a8645160a1c442eb82c70dc617a40098aff15ea200c0078db9152e328c2a38d751afe1c541908e5708060e0430084170b72270452f81b9065a3d0476889fd1d2a0d641358045008e2c2433582ae808b2bfc27e86f68063085c251800300d2000457d8a4115ea25040098aff1006003c6dc8711152e328c04785471aea35fc38a83211cae100c1c08601082e16e44e08a5f0372362c27d8d29042e128c001806900022bec5208a0d096e3c447548e5704f634ec1968f411da23c8c651802f13fa3a541ac826b10be133c74e875f120a241c5738a81055a07b2009cafb148201445798111009100060348003042e128c0228a5d01562bc410b8045094601a40098af515fe200c00781f703f2297452089630a0a00c41cf82e70002061c0b5837503fd000618982c7000100c66518403094601a40098d7501622bd427d81ef1b162b34022821715fe200c6dc89c1148239540448e4111d6078414a836300063d04694801101fe392472f80311a7600bc19384df04d63b440508e951d3a011c054809081572bdc5a281ef03d20e841d1886315e2282435989bc81533af475f8541062100c66518403094601a40098d7501622bd427d81ef1b162b34022821715fe200c6dc89c11482078414a83630a0a004407f8f41011239044b18e5500a2003c0fb81f114ba000c13d815b0d961c641d48ed101423a54364826b00623c4425b82a9071a11242be80a9058e061c0ff83ff106e083c0818a45030902a61c683b5095e1324197825f167a1a8c0ed85f08063392472f836510be150412a84ce8003000414e8939056d004e5788aff017236e465184030152151c20b8af50006128c10b8045001e282419f89c1070201a46ba8d7f0e2a00cc6c5808f04fe09b402884fb1a76004c1cf832d0782395407f8ea90986297c044832f1c82392472f89b509be09ac76880a11d2a3a7413b886b057a34a401780931e222c841de4013817236e465184030152151c20b8af50006128c10b8045001e282419f89c1070201a46ba8d7f0e2a00cc6c584fb1a763d040448e411c92114c2a88d29005e036438889411da2028474a86ad04d600c405c8db91946100c0548547082e2bd400184a3042e01140078a09067e27041c080691aea35fc38a80330112390472484530aa203640508e950d5a09ac4a08d3b1a5200bc7a08d8b09f6004c19a807f09ae3c4406884bb120a241c0ce894e8063175c322817b07821b8c0708f11096e0aa422480ab022e00c2049ceb11e46243430d841d0126038c4bd89051e46034c79a8f27120e3c5c5738a810c39038e791827d0b3a3c5c0bb8f2705a50386791885f099e3a7425d8905120e2b9c156856481b302a469d8ca3008a128c10b80030172003c57a8d29005e36e42018547082e282419f89c1070235d46bf8715006602247208e4908a615447a08d8b09f6395472f832709be09ac76880a11d2a3a7413b886b057a2c8415540d3855a241c0e240d18946000c05c8af51da2028442f8e951d3a133a05ccaf5008a200c57f40b7818606040c28583002902a6578806904f60114001821715ea023c4018afe811f003c127404580d2000c10b84a315e60114054808f15e102a657b80e5168a07bc15983a101722b12053caff031a2cea047caf509f63b440228db91946100c5798d3d006a01a413d8003042e128c099815b114e35d4046808f03de07dc0908d8b0d1e3d0469480a11d2a029a050c63f0141029e72a8ca308062bcc69e8035082e1b644e08a5f02f20d8c07f8211120a392c14b846d04d6011c74e8ebd1d7e150408486a30122248c34f80db093625ec23281011c8102865568aff010e15e428b408f8946085c0348af304f6000c02288a7011a39546dc8ca3080634f401a84171aea1b644e081791afe056c028813315ea13ec768824f07d6) (ReplayFast.packedGroup 6 0x35d40438093004217ac0d280db00660fd454886c50019028657880e100022bfc2d484bf1c8213ac74a89670b16039472b8d3d0382001c57984631da20c8465184030eee32dc2a3841709ba3c8c0ad86e900ea021c2f5860101262bd46ba84fb004229ec4758a070142036c379899b04ee21ac074c2bd1456017206dcd75047e34a2049caf316121a8c06d8587012609e431b862681cb001c57984631a7a00040708aff0b523b441908ca308061ddc65b8547082e1374791893710a625ac4a8894b0046390474a8ad3118a2bc4694815b0dd202442f580e51b722704557844d07ea2bd46ba84fb05de15c44cd827710d63aa40548eb1057a017413e885b0356042453e8d8a81cb25ac397889114e9003642f886b001903863388af4819721ac13e805c817f294402e401995f21acc0648b150031029e14c85d109a5024e2a08109058a0862022c6c5008901962758afc80bb275c30d80b104ca002e18280c10216002a022c86b01c2099200ac811018100364868513019603042d640078002128c57d8007073e2bfc2d480ff01fa1a4c579800d03f207dc3c18af0801b2bc400380fd00022bfc2d48afb0d262bcc0b984a3073e03fc22d8af501ca2d1404283c1160a162c00a810104f23b446ba84fb1d5234f421489fd1d2a328c2a38403082e16e46c5869514f60ec451786c90992130c3f787f51caa36e4482899f01d2029c4ba82510fca15a426e801d015207044b5802300a21ea4347832f001a01744cd805504ee2c04788886b06b60194022885f00b202fc04940e99b72328c20180010eee32dc2a3841709ba16e46c5869514f600740548e5515f6128c791853b15e234a402887a90dd20cbc228899b0b3a09f4758827714a2275c308861b02ee16840df80e908623902080cafb0852162c4b585a9004608dc31d89710f6614ec319897505ba048c3ca869715da20cc24a40fd80022be457f8afb12d61cbc58a853b01f903fe0008aff15f625ac251800709da2be43978b150a7603f657c8aff0c920062072c9fd15f9001e57d8001136e001a071c6c5016221ac14780e1921a037e060830481bb3ac4273886b121a0514058828f060a0304005820708321b9206cc23f05de392c11c403595f600d457940d395e605b406e40d189420d14290400b9e76002a065cf39076d030679c800a8173392c22940b19e82136a055c46909c102a61e484e0814329cc305409988d2182a048c34709c9021e4d084e480830104579402b80562bea03cca55041901ce0838af28007000c57f401f85662c0a00dc01b003d01a61cd8b0280ab135c581404f8a8e1962023c4ed065901161d48af480632b2c1af402583d626ea003c007027e2bea003c00715fd00862a38d3d02d2127c0188af2803b0a541b140079946100c0008cb70eee151c20b8d3d02d2127c2728af31e822bec26e84a3003a00945808f1315ea13ec2c58505000e01140f780df1aea362c14a8363045e365451780ff004212dc02385a9010d011e0238db9057e2c842e940479946100c0008cb70eee151c20b849f09ca137414a83631b2a28bc07f8e950d9209ac1cb8e551e46241414b8e9d04ee0a4c30b84db051e0c142538f39121a3b44435402189f60e5c57d8f411e462bf4749874109f21b246dc860b120a3aa40104045800232dc3bb8ca31a7a05a400e8025000e128c5808afb008a12dc50685e90dc101162d48afb010e2bf2010ce550d920a5c15d400795ea1414580839715f600044b585a91946100c65b87770a8e105c24f84e51e82395426e84a301de2d640db8b21118a3b441d587c315fa3a5456782bf06f239041678db908ea17ac4758ea906c61c540108551000e39242a28440804b2bc400085a915f625ac011802503e2128c00e8f4116b207bc6c58e551946100c65b87770a8e105c69e849f09ca037c6ca8af509f635d4579822f145e137414a836301fe011474a86c9008e36e448282971d3a1ba402781971a51013e7688090808f2bd4282858b085225ac2d487cf0fea10041fe86850f660ebc4a989d4808b2bd445a8aad10da0ba443d84130edd009657a85050002162c57d842909f600944b585a91946100c65b87770a8e105c69e849f09ca2bcc7a08e5509ba3c8c07781b7164223147688085126e1f0c74a82bf128a39046dc80c10bd627041b183c915e234a43748aaf1aea1b2472489c904d622ac74e827710d60af430b84db04ca0c142538f39121a275c788827d159e362c3aa4031941e1c940d140258b522bec0438afc803b02ec57a401995f216a442884d90bba1d0c1c4401182662bca000c0011575002652d80088007209c4b1852e8003085c251800300022c0457a838d003a07c400c801115ee2d1457c8aff0d6626e2008c019003a2bd410b84a315e2011457a84a3003a085c578801900622bfc5208505006a0074251801100022bd465184031a520474353821715e200c45208019082e00946ba81e1052a00cc07f8b01071a000c0fc84490996046c15484b7078e103c1ce829f1d520e5c7898f2308723b447a080470cd61e4433940479612157436489fd1d29011657d8a4115f2200c57f403592c60674400873e80632bd400c8af910062bfa00cc01d042e000c0008b0109460e3425b8af300322bdc140894903e617a416386e1009e2bec2058af080330074651840315e6)))) (q (q (ReplayFast.packedGroup 6 0x1c57b84cd00022bd4005829b15fa00e457c89670b52010457d8b21076a3c4474a8af30eee32dc6518d3d0382013c6db8d8d001235d40d9842b0d92100c2a3841709ba1e2c00e8e5514be0ee40108e410de6005457886e91a5212e41468277052607442cf87cf0a5201b434283bf02723c8c5188045005a14d429d82370abe209c473869f0cda140400c40458946001c5798a830b1a2bdc2668139146200e457a80010b5234f46c68777196e3c8c651892706fa059431787fd0d3e120400c404195ea002c57c89670b52128c0038af70056211c000800715ea002c2518af9077e0a6c4b385a915e2009c13c8411166500ae3e781f303ea10f42038af0804f16a44b38a3f0c7a2bdc579825308c604e4266840b00b2014c4938041107a17640b08212801716a4579800715ee128c0f78273001613a427189fd15fa00ac1228045048a128c4fe84e309d2001c57b8af304e607bc23180a30922009c578404595f62c843708ad30406231410e8a75043e01e45788a6300c611e41ae402b9946100c0008777196e151c20b80070f1613745798d3d03822bd40278295094616a425f8e41089a27f474a8afd1da22bdc0f780391b1a3c8c6dc80450946002c4fe8afd000e2bdc0f78af30272133413982090452118c0258491066a2c84015806a8097128c003800b13fa138c274802715e1011657d8e55164223ac5678f1115e234a4374820509721b24379828d002a09dc42f886b00ba09f46ba871a804f2bdc57982730e3a094c2318afd03de04e426682090452056c0968a6300e6010416281cb039e0ac4151836f018a2c32005c04515f6001c57b8af304e6128c0f780390b5204e426689fd15fa2d141d0800b062a123c59086e104062bc4462815b043a087c212804100c600dc04e400b8072001c57b800113fa2bf474a8ed11946100c3bb8cb70a8e105c26e878b15e634f40e0804f008a007472a84a303de09cc09c84cd045236340048f231b7235d40d98af1085601440ad86e9049e1b2445f801f004e08941f1850b08ae11840e988db1a520a1425c8ea90015011601c800715ee2bcc139871d094607bc4fe8afd003e0cd40038af7094627f457982730e3a094c23185a915e2056c020863d075500e62d485de804328d40534019893a013405f4007800e2aea004c5470b11001e57f800709460084004839f003211cc5784019800200640048021000e2bcc251839f098e2bc200acea90155002657f8ca3080600043bb8cb70a8e105c69480910522016c00384a30096008419084dd1e463b444fe8e9515ea13ec02289b71006395c6dc89c1052a079c00a858b0d7e18cc2d488010f660024064862b0a0a259c05683ff06060214235869707660e0c335865b13e6152c3898aa3107100565808f13072e0e346ba80391d522d141ac80a91b16217c04a8617120a02c44cf8015051d011657a84fb000227f474a8ed112ce16a465184030eee32dc2a384171a5202441488af100b6162c0258021000e0c8426e84a31e462bcc69e84630dd2056c1e68075034a024c14a8d75047e00cc0328ca3080600043bb8cb70a8e105c694809109ba0a4457a8af115e61ba469e83cd034a0a546ba823f0066001c2d484630b16016c0ad896700ea024c27d89fd1d2a3b4402580210642128c791804503de07e40fb8d8b0cfa10cc11a8231017203645038099133609dc43582bd01ba3c441cb86171d520382022cca3080600043bb8cb70a8e105c694809109ba0a4457a8af115e61ba469e83cd034a0a546ba823f0066001c2d484630b16016c0ad896700ea024c4fe8e951da2012c01084a31e46011419a85e9144a08ec754895312a218f45488e4107ea1b1443582bd0166185c058828f060a03044868f110662242c02a40459946100c0008777196e151c20b8d29012213741488af515e22bcc3748d3d079a069414a8d75047e00cc00385a908c6162c02d815b12ce01d404989fd1d2a3b4402580210642128c7918a0d045a12dc0508f111b720bbc05c8a07050a217c75486c5001621ac0228e5680cb2c047898397071a3aa45a28a911b16217c25e8064802b266c18282770029019630b80b900c903860588eb1051e216c18289d70181037613b886b000e2bcc231805b02b6161c0108f23121a186c058828f060a0304459818f1d520372059cf311e66215c2b186ef13f6054c59240a195ea14143fa83d10e56159c0da80d7019a262c33183ce80b702ec57a40458046243402d804480cb281c071404b93fa2bf2022c61b0165002e05c8a070d8a21ac15e899f13363ac442d89d70c3602c4005828e8043008400084a309da2be42d387f515fe162c3248967082a0e0c51f402180ca128c00383211946100c0008547082e137479180e109d2138c57f8ed10b52008440080450042025c57a404596022bd41cb88031d5236e42c584eb097e093435f862b136e3a5472080590c6e395c025860115e23c4c19080a11aea2a4436c885f1382185c47580b1140e011206dc99b0591021e379899b1da23c8c0438277050a03a2050cb3d0c1e042418f8200810f2bfc2d4844507ea03d474a86f3129624dc72b402195e2128c070800115fe16a403280a1160212fc72084eb1d2a259c2c58ea9071a0e5c57a8f131a7a07040038af308c63b4465184030eee32dc2a3841709ba3c8c0ad86e9053e) (q (ReplayFast.packedGroup 6 0x225c162848d05460ac40e581cf156603141f74015803a2be4578815b00022c044c08aff018e00a457b81ef04e6001c2d480151cae230c01c8203089e118c114879b01e6102c03783070f8100567208db91946100c694811d0a06270457c800115fe031c4fe8e95003a2bc437488ed0be60fd42228777196e1264226815b00862c042258f111da200a41908af704e63634379899b002a09dc42f886b001203cc289858d0162099418280c106d609f44bd84b91a7a1afc318810910b63aa4758404395fe231c4b380ee803f00a457c8af700022bfc06381ef003a09cc0038af10086093c00f8aff0b52177a00fcaf703de09cc23184cd027208a43888b49117e0e8c00f809b15b200dc0e48195153900a60008aff0cf606f402c80c715f200740038af1005213a4017805a8053007457c8af102b62bfc57d8af70002031c00385a906e6013415484490c8e00a409f8afa809b2bdc57c801d04e62bc40008aff018e056c0de805903de001c026804f00a5016e57b827302b6142c02881ef000204e411483f307c607f4242864307b21462014ca65005218f41d54029896e016c01482c706aa01a202dc9110c9624ea029c3e71691013e580801d00022bfc57d81bd0dd6173a026c13f15f5012e05880c1060a0992022c001097e16bc2d981d708461abc23f8883021d010631e8a3e805f000457d81bd00722b4c4ed401d82ae0072015c63d0c2617f200ecaf315e22bfc00e802b000e00045008af915ee0094063402b95fe00045798a57160200bc3cc832b00562772017caf1000227f474a8af314020c847208db91946100c2a3850313822c044c080391cae23ac5038499089a112c7888ed1003a34ec694802f1b1a001c6ba869502aa1bcc4cd801504ee217c43585130162099418280c106d609f44e980b510b63aa4758402583de2b3c08c8711004a0cd451283290c7a089a01cc00110e6147c357850c80571abc413401d95fe259c00385a900022bcc04f80c715e2295c41e86af06ce1cf417187a50236132a00cc62f0399002e1f98ab2800f27f457e400195ea0004251800b000e13b457c80190b4e1f3c579845b09da2be421b8649082a19440a8401995ea128c000800b09da0eb457f400b8016128c000839f000e2bdc00c8af304422be4324801d15fe04fc0f481f113722bd200ecafb098e2bc200cc00b0002001c57b8aff00321fe40cf81e915322bd200ccaff0b52002c2518001073e001c57b8af909fe177a005c9fd15f9002657b81ef04e62a0a000caf50012128c0038af715fe27f44b383ad15fa07bc01c801d000e2bdc2518af50002002457f83ad03de27f474a8afd12ce16a476884cd1946100c3bb8cb70a8e105c3c58d8d1e46006429f8a5d091a0ee45a48af10cce0e346948db9001e023c2dd8f11059a270424c82791a7600cc6ba862b012a052c185800b0ae239043cc814d0d5e0dc200cc00115fe259c2d48af5001200ac578800115ea002400387771b7200641668d2880332bec19089fd1d2a055c7208e571946100c2a38417000e1e2c4e088eb140e13742f58601003a2bd47688f230de6266c00a827710d60af406589d300323cc479989fb08361c3c48280071b1a00046ba81b28033395c25181571c821bcc4758afb0642328c2018547082e001c3c584dd0bd61804578801d15ee2bd40048aff075a07bc4fe8e9515fa16a476884cd1e4600640068ebd1d7e15047888263071a046420682a90a9e060a01ccb01023203ba015c7f90d66008451f8ae880432bfc4b385a901d620f200cc8eb140e3b4400c401d95fe16a42ef40198de6036c043400980122bfa006c0f51336005413b800c801702e4356801510be185c058828f060a0304486886b04ee266c537828c801300e457a85a9000e2bdc251896700822bd42d4800715ee2bcc09c84a3099a002c57c83bf0f9e0024578801d003207c4249847b02ba194421e802b0ade17dc01686bd15f608741a8846f040611945888aa100be1f5a00cc4a300022bd4005801d000e2bcc57b85a915f20efc4b38139099a006457d802080832c0402087cf008a07bc32883bf0d7a20f2022c00715ee0a6c00e8acf15f901060038af9094601044fe8afc80832bdc0f7838d15e613345678895066a2c843d180f715f5009e554806c804328fc28686bd0a76084c2ec8926803b259c2d488468033002c57c8af50b520efc4b3801904f2104435e883c8033001c0008af500160a6c57c8af1077e128c013400980022bd4005829b1d2a2bf457c87cf077e36dc01c8af3000e1ddc65b8ca31a7a070402785a91b1a00242518af7099a100c2a384170f161374791804115f6395400e8b211aea0ed40d98f1108561b2452f802103e2194421e814306d215bc00c857b15f100665788d290d7a087448f87fd005a390437484b903a211bc1c483510de60a342cf868512a625142328a05002a09dc2408b0f09360a4c00c8aa30ef6196c4fb852a8043010472a8af3000e00043bb8cb7194634f40e08af5009e002c6db8d8d0012128c57b84cd0b52259c01c8af915f635d40d9842b14be0a6c74a86c915fa2c841da8f110806151c20b84dd0f1600743e783bf1e460ee4506802115e212d42588e410dd234a437984b903a20054146859f04ee0a4c022827904de0a0c32b841107da0cbc39b86bd0032030c28040458946) (ReplayFast.packedGroup 6 0x2bc2009c1f105f90046008839f0005004657f8afb12c6000c57881670002295441f8013002a2bcc279805908ce09ec0088af71602002457a843500360b6418983f10781006e001801315e200545798167087e1c9a00acaff15ea004457b801d1601004e57a801115ee2bfc580850515f6007c3f18026802307bc005cafb0006002409f81e8801327f457e400781a2107a001caf5000e2bfc00185050002002435d86bd043a20ec413800112ce1c1a004caff000e000c3e78a3680072bc457f80070b6a000c35d86bd12ce20f2001c0031602112457b800115fe031c00385b50f9e257425f800900161ce41d5894b0c7a2bf415484b7073a004401b82c7159d004615484490029002e0008aff018e000c580800715ee00244dc800b13fa2bf41548af30c8e112401485430065002e3be80068013000c580800715fe2bec017813f00122bca001c00715fe00044c080030022200c282864d00562bcc0098af100161af410e8827021e26cc58b820b07e60c344b980ee8017001c57f801110062bcc39580011302193457885f70056000c06385b50f9e2cfc4288b2b056a26f457d802d08ca01dc4b3833b108e002a00ac92f098100465788aff12ce001c2da80110d761af441e4011800e2bfc00083e115e6031c57b80030c8e16dc00489fd15fa00a42da87cf12ba2b3a005cafd055220f4020847d08ea0b1449540098002031c2da87cf15f606f45908741005a005457e4003800e2bfc00085b500362bcc01180090c9a2bc4015805700221af4001883d12e6002c009c27904f611c2008caff0012000400385b50046006c015898115e200443e780c710a22cac0288013148213a4024402b8a0a000458a8031057e11ac46280d480132bc457b801b00120bac011400995e2006c579800715fe00044b38af7018e16d400481f10e6a28fc41e86bd02ea26f409c84cd066e2cb4493400995fe259c00385b5166a001c57f87cf00362bcc57b8405004617dc00089670022031c2da895d0a3622ec016800905160fdc09d802a8013006c579800715fe00044b380c70b6a28fc41e82130bb205bc2c6800880572bdc38884cd140601ca011c0011302001c57d81410bfe143200dc00707c20002008c00715fe16d457e894b002100560a18ace80232bf400a8bd115fa2c045568001130224942bc87cf0a1e041432f879f002211ac31a84890cba049c0cd8788802b00045808981124a2bf42bc87cf0a1e041432f879f08aa18d4244890f0f11004657e8aad0225001e00a801b00462bfc00080c7000e2bc4580838d096e0aa457c8af304f600040ad844900220f1c31081bd07b224c200acaf115fe0004011801b018e001c00a801195e6015c57c894102b6014413d800114821c44069808d04ba00441f9824307c60b5c43182c700fe060c1f281cb039e13a40cc401580022bec52a8aff107e258c0818015085a26042828acb0056035c06680b6805700040118af315f2056c57f81bd00b2006c13d83f107ce000457d8a5515fe20fc4b18103037a005421a89810a0a2b2c57c89bd164203c403384a5030225d439086870ca627ac32e8697062d008e011802b15e1008e01c8aff0002005428280ad004500ae57f80150a0a000421189971332284c0638af9000e006c0128981074a00f458080450756252c0154043960219dc52b8acb14d21c8201ccaf1002a2bfc000800716020aa452b80c70a0a2b2c22488cf081e287c4bc88d6804b2bec4b180f88047260456588730ae611fc087883b1352235a00ec505015a00044c0867714ae031c5658afb037a20fc24687210a6e14f42b089eb0cba26a44d589af0d2e15d45238839023e15aa00dc007003a0aa457f8001018e12dc578844900360e7400a850515f2008c0128029006712dc1c688cf07be1292014c9670b520cd42f482c702ae0f4a012c001089212dc15489670b522bec1388a550aee080c590842314521a942fe8475071a21fc380808a804716a42ef401b95fe005421a800108962bc400e8d291b72259c06385050b52001c57c8ea9022a00a400d802302ae1ddc65b8ca30806151c20b8091138234f457986e9155e27f474a8e4107ea0c8472b86f3133609dc26e8295006602a4768886b057a3ac40ad8449096e0aa42c589670b520e3401284630afa362c049859110b6274c150859d0162168413281a901bd008e2c5896700022b2c2d4883f0aee080c011842d1642181c479401f80022b2c2c5883f11e610b42d48967004629544c082710d4a02dc0a7801e803b2bfc00a8b01086a00042258f110eee32dc65184030a8e105c694809109ba36e44e0829515e2162c4b385050b522be4754811500362bcc69e815b0dd22abc0198029064200e474a8ed102ae39041fa80a910be010c72b86f3133609dc758886b08c601d400e809310b5010e00081151302162c4b38acb0b52295441f851f004610b449b8085128a08cc390806715ca052444e403992ce16a407d4029800204544c0858b12ce2b2c2d48afb037a295441f851f1186019c35288f314661c840a78232803f19d41198720803b144c1b5804a8037099c29c8830802b055c00a8af100022bfc063800715f200a457b80250b52177a00ac00116022be457f80c7003e00a400e800715e2005402b815b09c613a457b81ef04e6118c09c82290f3609a4079801b0b96))) (q (ReplayFast.packedGroup 5 0x5c1d68af2800b001457f88c712ce03ba002caff000a2bcc00385c3004206b451f400795e2007457b8b03002a00145798013001e3c8c01181ef1b1a002c6dc8ed115fe34ec12d8011196e259c1a284a1000e1e2c24c89c1003e173c57d8e5703ce0c8400d8e410cca23ac7888025061209e46948a1d0b5213ac00c87871d2a1db400686f302aa35d434a40258e2200fc12d83770056175a00dcaff088e24844c6801b0e9623241d588870e9d007e0028af30d6e1abc013401184b607bc13a807b0686239435c871100210056005800515e6008c57f8af1007e096c4c08a571606007457b81ef00260ddc10a8873004a280400a80291556091c44c82f305ee0a740168a01007e096c1bb82410056007a016c7d1058a00b41d3818d004d00b60418aff12ce096c18480cf0b52009c31b8061031a039c0ef8818805702040ef833d019d00a60028af30016008c4c088730d5e009e57f89670b5220f200ac00b000a2bcc5818013003a2bdc0118a0114ae08545788051007e096c4c081ef06ee00540028af30016008c57f8b03003a2bdc4b3898110e607bc357868b0b8e20f200acaab048e226417982f7053a0c7418d8015007612c426284a908ee0cd400f87df00e22122012caf104b607bc057827500f60d0c35c801f0021008e581801d15ee07bc0098aff160204644b380ee803b001457980970039007e4c083770bae0be4523401d80262c0400e8af102ae199200ec00515fe141401a4015817a058c553401393fa2bf2008c5cf15f5002e581839f00262c0c57884ed08e62c0c005801515e2059c12d807d087e00fc268801115fe00145798afb0b521a4a009caf7002600564fe8afc8023059c21f803f04b60ddc27680af07d603b40fb81f905ce0292005cb0315e2011c00a8afd0026002c5808afb15fe0014579808915ed002e57d8af1007e005457e8377160613b457f800515e6004c4968a5d15ee258c00e800f071e002c0fc801105ce05f40ee8059035d005657f88b515fe251c255400b800a2bcc276801500160bfc57d401d800a27fc579401b95fe259c092401589da0e2c16f838e80272c0c1cf84fe80232c0c1638af7096e0154432801280170014579825b02ce0e3c58381fa8013000c0008af5001213b40638afe801300040048af5018e2bfa004c0030012011c578400995f6000c008800b02e6002400d82db05b204fc189801480370f0c001401595f6000c59083bc8017002c57a8aff00022bec0018011072a002425b813115e600942828001107e0aa4001843b0846235c02189b1015a2c42005caf715e2000c008800b05aa0e2a005c1ef001500460018011008e) (q (ReplayFast.packedGroup 2 0x22d44a140038b6a000c003800d09da14c4005400d801616d43e78009000623744018af7021a07a2005caf1000e000c00584ed01762bdc3248007000613b4579831502be117421f85b50f9e0b54428895d02ea0eac31e87c100c5002e0018af115e6001c16a843f0681001e00080c715fd001657f800515f2) (ReplayFast.packedGroup 1 0x2bd40028aff0012000446480068003001c4628af900060004138821d15c5001e00186e115f5000e001800915f1000e57f800315fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000080040000001000a000000000000080044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000080040000001000a000000000000080044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000080040000001000a000000000000080044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 103, 157, 159, 172, 202, 215, 235, 250] 0x40008000080040000001000a000000000000080044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
