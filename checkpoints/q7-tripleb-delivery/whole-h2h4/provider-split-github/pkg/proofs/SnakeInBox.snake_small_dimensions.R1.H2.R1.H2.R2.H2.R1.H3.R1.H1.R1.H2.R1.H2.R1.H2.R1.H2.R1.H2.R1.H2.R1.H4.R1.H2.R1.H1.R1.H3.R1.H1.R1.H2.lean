import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea394718c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10f1fb)) (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf55e3258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc9d8c240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c678c7)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61d439833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4e01c)) (.fork (leaf 0x1722844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfc5f13e0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be33c4f88f)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x132834)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16228448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d88a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf95eb25a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdcdb2362)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x131832)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d18f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe95cb252)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11b62f26e)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe35bf37c)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c5b8a7)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114e22442)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd5da4246)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c629c51883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12363f272)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbcd722e2)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x143856))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdbdb035e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x10d1a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615266)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1d439855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x13e25c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1035ff260)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac678cb)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13783e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5a034)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c5b897)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x113e2043e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x123896)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10960b414)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13625c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12b826)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12163b272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1d439833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x5)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef25c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c440871)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x110e1a432)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfe1dc39867) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04406)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x112a23)) (.fork (leaf 0x16224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c54869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x10d19b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15626c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x128820)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd7da8248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12c8a8)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x125643274)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbbd702de)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1161fb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12d82a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdb5af24a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10de14266)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xf21d439855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4781f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10115f) (leaf 0x102dfe260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11862926c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5602c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12781e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x17e2dc4f897)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x10614b) (leaf 0xd2d9e33a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x139842)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12689c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd219c32863)) (.fork (leaf 0x1722a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda1341680d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x105603262)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2102202402803004)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe45c124e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1722dc5a8b3)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124818)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x102159) (leaf 0xf25dd256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a8c4)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0x108a0f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbdd742e6)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf85e925a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdc5b1360)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba16c2a853)) (.fork (leaf 0x1111a7) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e00260)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x129822)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1b235c6a8d3)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11a62d26e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 30 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x105147) (leaf 0x11f80e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x6604c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf63ea)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f636c5d89b)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x114621440)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e434859) (leaf 0x141852))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd4da2246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x15629451883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf05d9256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11e80c)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf025c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb824c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f44087d)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11161b434)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x420740c815)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106e06262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb0d5a2b2)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x120810)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x11519b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3945a875)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14685c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11762726c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3946686d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d452825) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10ce12266)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10d1fb)) (.fork (leaf 0x13e2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf45e1258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x125e44274)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf5de4258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12581a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10d613424)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1be27c4d897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c678c7)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x117e2844e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d239c53867)) (.fork (leaf 0xee1cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x4f01e)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3545a895)) (leaf 0x1121ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1358ba)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xd259d338)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1328b4)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeddd4254)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb255d2b8)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021c434851) (leaf 0x13c848))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbf57723a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12e82c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdd5b324a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x20238440861)) (.fork (leaf 0x1d22a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152874))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1318b2)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11018f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe9dcc252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11be3026e)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc29833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15623445883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe3dc037e)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd65a5348)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10ae0e264)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16a25449815) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a844)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbd5732e4)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdc5b124a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1101a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3b47586b)) (.fork (leaf 0xea1cc32855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe7dc838e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac6d8cb)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1378be)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x101147) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf625e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe2dbe24e)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x17e2ec4f89b)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xd45a1246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x14e29451883) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1a626c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121e3c272)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc157b2f4)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x85)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfb5ef3dc)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdf5b736c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023e440879)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d638c6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0xce19431823) (leaf 0x106605262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1a224447889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc758e3)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc8589310)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x640a813024043084)) (.fork (leaf 0x10f19b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19626c45883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1288a0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x116e2626c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd85a9248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10c611266)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x10f195) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf3de0258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125643484)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca38c52865)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe16c2784b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x10de14426)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1101e9)) (.fork (leaf 0xfa1d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872))) (.fork (.fork (leaf 0x10815f) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e2444788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3ac668cb)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x118e2a26c)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de39c638a7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc3d802fe)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5702e)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12789e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c4f897)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x113e2026a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x123816)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1398c2)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdedb624c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x110e1a268)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xf21dc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105e04262)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac738e3)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x138840)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1005f925e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15623c45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe45c1380)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13683c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124898)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19431845) (leaf 0x133836)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12c828)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11b806)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x124e42274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea39462865)) (.fork (leaf 0x1021c43786d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11d80a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x102a03) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdcdb224a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc2a853)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e003fe)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1298a2)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11ae2e26e)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11f88e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6b056)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f725e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe35bf24e)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x114e2226a)) (leaf 0x3b83f0700dd1b43504e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd55a3246)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16a2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf0dda256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x122e3e272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61d439863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11e88c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfbdf03de)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc4087f)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x111e1c268)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd159b244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619431843) (leaf 0x107607262)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x120890)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668c5)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12422)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf4de2258)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb956b236)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44486)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe42291c2a1069d1486497876313a21d7228fc6e9138a1b9a288c69910c901fe03f892b0a2224ba28ec5bd0a1d146e34a865b0d7d14661238243064d145e1a784e30ce21bba28ac93107160e4c04483b10699094e49380fd08020582125c2530495144e3ad82990ec1143e49588cd0bc913e607e83a089ef24bc33d875a89d707444bb81ca82cb059449344e98c12138a273c6eb13861bba271c6fb0dea0d3a270c36709bf116c21a445f88be235c49544d78ed6135a26ec7a30f3a24fa26dc3210616136616082c3064d135e3b7834e8497092c193407180e2175226ac92b08b601f40d6445d88b611742f544cf817a02fc1a644c18e2a1c641a5403980720c8449044bb925a248425c832d064e083413b42b985720ad419344b992420cb425bc06f013512d6126844e896724841968075013512c615f82bd064d12be6c28d94885310a45f844ad88522fba255c42917d912a62148bea894f10a45f443c387862c0a252c3c31601128e1e18afe89430f0c57e449f87862bea1e2c3c515e912761e28af289370f145784499878a2bba24bc3c515d90f361e68ad889270f3456b447f879a2b5223ec3cd15a511e61e68ad0883f107c53f4477883e29f2237c41f14f511b620f8a7887ab0f54530440f881e2942235c40f149d10462088a4287a3104452043c794660f1c1e88a2488d30f1c5104467923e161a230c91b09f1115e48f84ce88a3246c2604229923a08a2075c91901d500e627b8038889f0c6c1854039924200e404d442f8ac2158c49f442d86a613c439084ec885702d4491442997ca00045f344258be617d42fb85f9069e1c3c388893e82c30584493441380de01a21f6c7f50fee0d2a1f3c8f110c101364968277009a09fa1e9c50f125d0f36566836d159d0f165748aeb01ff03fc4934131960a2c1c098892687872bdc1bc8af880172a0c005841d083e2ad41e18a7114fe2a3c0058ab7152a2a7a1e1caa7154a299c4b18a6880171094214841f15021074539841314ca103c52b83ed078a0f341e983e70786002c6c98d9113cd002e00589f487870f0c50143e787ce28321e9c3d314350f361e68a2a878b0f1451d43ed87da2922214ca831525109654a8aa2878f0f1c507835114210f1e1e38a12883f29d41bb8a76883b0f542098a6287ab107420f83d507a20f1c51a8a37145e288c5128a1f142605fc508441f8822291220ec40f14a5104e209841107da291a209c40f14a9104651e8003147d103e525835314990fb61e283d514710f161e683c514510f361e983cd14310f4e1f383d314150f9e1f383ed1b22363c4f243ed801627ca1f3c3c314010f561e283d1144d0f161e683c5142d0f361e983cd14110f4e1e983d51b1e36344f143d5801627c21e9c3c313fd0f461e283c714290f161e683c5140d0f361e683d11b1a362c4f043d1801627ba1e6c3c313f90f1e1e28a05078e0f346c48d8713b90f3600589ea878f0f0c4fc43c5878a0f1c6c58d8913bd0f1e00589ec878b27ec1e1c91d13ed002e48c89e8801300244cf800a871300244ce800a870300244cd800a86ff00244cc800a86f700244c9800a800f00244bd800a800b00144a7800686f300144a6800686ef00144a58006800700144a48006800300044a3800286db00044a2800286a700044a1800286a300044a08002869f247c48d893a869b247448c89388697246c48f8936864f246448e8934863b244c0054305921e002a180c90d00150bfe484800a85f7241c00542f791ba002a17ac8db00150bce3e9800a85cf1f4400542e58d22001a16bc68f000d0b1e346800685531a2c00342a18d12001a14fc687000d0a663428006852f195c001428f8ca6000a146c64f00150a162cc80068503165c00342418b2a001a11fc593000d08f62c880068477163c00342398ae2000a11bc56f000508d62b68002846715ac00142318a46001a117c521000d08ae28f8006840b147400342018a36001a0ffc519000d07be28a800683d3144c00341dd89d6000a0e2c4e90005070e2738002837f138c00341bb89c2001a0d9c4df000d06be26e80068357136c00341a789b2001a0d1c4d7000d068626a8006833712e40014199896e000a0cbc4b5000506562598002832712c4001417f895e000a0bdc007095a00120adc007095600120aac0070952001209bc007094e001209ac007094a0012090c00709460012088c00309320002087c003092e0002086c46f0011042e23580088213104c004410788220022082c40f0011040e1a9800882030d3c00440e1869a002206fc34b00110376120800481b708fc00240cf847a0012066c23b0009031e11c8004814b08dc0024097846a001204ac2330009024e117800481230814000408f83fe0022046c10f0009022e08680048113042c002408782120012042c107000901ee082800480ef0404002406d81ba0002033c0db0001019604a800480c702440024061811a001202ec08b0009016e044800480b3021c0024057810a001202ac0630001014e030800080a3016c002404f80b20012026c057000900f60298004804b01440024023809e0012010c0250001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x24ba233c0ff08cd020603f891d0101081e000820689cb000c272437b86f61f52363c6c712591b16362892c87170e2c498489186da038a2cdc3790b3522361a980688133026449040a381462482445c09b124121e604e892081430284490427784ee24b242dc351004d059e0b3892690a309d44964393872624c21c7c38f12610e361c6893087230e44498483986f2044a41ac37f0829058e0b1892682a30544492414b8296249202fc00300bd051e0a38924829b0534492414f829e24922b9c36d0ae5080e0038202836306c4495427f84fe24b213ec27d125909e613c892c902f205c4984819903224c240dc81b12611afe35f892c90230e2448846c38d8624b23b0c761125d1d6e3ad892e8bab002448a45558baa24a22a9c811126102ce05989228aa3154c49144ed86a613b22a6c54d1245153e2aa8922892b153c491447f8aa2248a237c00909290eee1db83bb127900de01b8924882311fc2378ac3158a2aec55c8a95124203145528aab15322a0c208446f88de2a5454c8a83082120b664d8627193905260a4892484bb095c12e832681e3249c078816f02d50d861b08326816f02dc491482b9242030c04e482390d2271c430475f8ebe28c22bac5751ab1204e2ba8d5688df11bc558474d8e9a2972388c71114d5203e49484f510191b06360892c901b24a42fb85d8854b31641528c5a90172e342fd8b8e8ee3326c3b88c9c8ff31ef449147f38d8a249401b8920814b24b413b80a504f11fc65e581f117911f4e5cd8b9d171a2e3c5c0897916f11f4662c86fd18b517962f2892a8f9f026c49044cd81fa0ea213dc92d04fe254c13d40498092133449147cb8dde139c1d38681125d1c162718705069d1efe24281d282d305a449344f389e6248418f809a8f6f0c3c4c283088c9b1db43b4893e866b24c410a83b1071d0c5e18b83350625143e495850d0a1d14e6201811b07b1130e0c9853508a214e40fbc8ff098507c60f881f71256193449147b583b207223d5c1d903921e5e0c7818d064d0cf619d833d12461af6286854c897b24b40d781bf0d7910762ce859f06950f561a884bc879b24b434c88750d8d0f1649485dd135e17621e1c5790ba9002e3cb87ab07860f142078ae7079a002c54183d515162a5454e400b952a107454f8ab300162b2a3d5c13116211e5e58a8b22892704c4587440f89261e5c2378ab3081e10745504797959211bc5578aa5154e2b1c55d8965157111be2078a95153910461e38a86881f0f1c1ea8a8c878f11bc3cb87ab081e10443af83c68f571d3452f47978e2229b23afc75f124628b42668a2e8ebf28b40248a2e8eb32f5c0038bd88ea7304c0028c148b2b30842ca8c2104a2308a2cac92d0d3a308a1a0c595124633241a08cca8b2b33242ca8cca8ea31d4c3a889311a5621f46944753925a249469483f71a551d4669483f31a5515d62ba8d5501b6354a2bac575126111de6ba83891aed107e6be80091afd10761ea8a91083e1c4420e8a7087ab11dc3a8874d07a91d463888a6e8e9b296452d807512411d0e4978c050d02301a0d6c1ad12551cde079816f02d11cd6493817300760592388ca6700fe29a2387cc5318ca319c62c8c5b189a262c6224707869e0ddc1a647058cc21b1a379c7ab0f5224fa226c44d112210fa36cc5f70bea138a36bc707127d1aee37386f109921ab41a78701127d1ae627884f31242112c18f821105b10a7e37886eb053e13241a746ad8dfe1ab235bc8691392218a358c5db12511ab6382834e8d4f1a0c34546918d3221d4433468f8dfa24b2346c92b1246140c2a7822f0bd51a2e35586b106151a26494823d0476175a31dc9230a9e156c31d41ff924607fc118854e8c17183430585428ba7174c4944611925218ec2ed460d8c1a1844271468785660ab41a6444d889a036c49846858fc21f8c1a546838d320c8449640db917a24a2044c92d04fe013449883930716036c044467d899e00c404e408981120d3231cc6391242249401a809c8cf31aa4357834a80930124493466d87620ecc1a642f385e60a34182893e8cd70f6c1f0893c83df248c2a881ef0a99195e40989308cab343441a8d0e87e70fcc43c892c8a6f039c29b465392620ecc073838e8c9f24c41d980e70721190e0f98641822e13aa316c3ab12d60e92313c7790eea0d3a312c96902cd18263af892e8c0b1fb43f5834a8c032d045ab45ff8f821e6a2fec5030bd5155e4d08556817302e449145f186ae16422f7c76513521d8a2e8c92702d625ac0b245cf83d208042a945cb9a7a0dfc69f45c592e607222a5c1ed0a95170e1ae843e817707e405d43d38176248a05ac92312c202d203fc07f07a6248a2e0cc77190916fe66a837b19ad165e6af85968b6f248c0f980b48b27164c49645b5931e10f22ccc5ef125515b62b68d688b2f15b46b345958f9624ba2c8c44b087d064649581910b2a24a210ec21d0b2116562fa85ee8b271b6436986c08b2319a449845718ae224b22c7c2dd12fe0b7a291c22b0a45161e43389db10c9160668683b51a1d15d66a984531aa915c636786d70d8115be49686bf138a1af22b6cd63070235922a3c7310a8d15ae47489148a3b17042df834a834b03fc0d2851c8a9706140e345478e5e0d2a0b5c16b124d150e37b86f9127d146e28d892c8a8308c41a7451d8a3a24aa29bc38f12fe)) (q (ReplayFast.packedGroup 6 0x21bc4354969925a0f8c01a827692cb062c0c487e692c7160c2f64961911217524aec18508a52566438886a92a7248401780d110f10bd617a893e929f24940a5896702a1253649280a5122a052a069c0d501a624f24a5c0f91121252613c897d04f9251e1a784e30ce61bc24a2c93110362064331857b069d0aa640c82a90cad250e2bd85d688c3189423049418fb61f741a5493b8cba1962382c705125924e628185f7126f16644d885ea906720c4419834e8c4b01d44904361924e18940b2435f86be0d8249ac20d040d24ce014811910b5247e0c58189064d2476496802d1205246e108820681ef03dc448491986e20dbc1934917828e25bc0a4491582de05cc1a64903925a08641f8827688a707b40ec811703a5036e06d8453126100ce492803302e6053247fc52709d91f9e12f8261064d1f963f287e7069523662d58928911f1f943d3c6770cb10cbe19787a71259128649080a312be21e223ec67d115e2e6436b8429175611f438388c5170a128461d874311ba2e6c3888c630e9a17045d78c7318fe12642518c3d18a2319463a8c8111d232544838ca5121232d448684ad112e33a42b68cf7094a341420f8d150b2e16fc44c48479242032c3f8c073013d1f366788d008957339466084aa8ebf327c657475998f632423a8cc7b19191d3662e8c708e8730d46244711986a313a250c75909411c1e3ac87428daf2e4c5d346b997262eb2356c53d16f919f65b38b7c8c7b2d9c5c1449f893e2d5a098c1311661172e58c8b308b2b04c459544a796322caa24dc46d111e317a236c46d0fe2312a236c59508da126c2538bfa8b2b165461b446d8b1a11b43af8bbe8b1b162c3a88ba88b17162c3a68b948b1714f43888b7e8a7b14f436b8b688a7b127c35c8b58893f125c24f8b42892f04c424b8b2c88270d4c00984b1082504c623c81311635146600c80170cfa2482013c00f001a0d440218519004d0d0e13a834289a70acc3818709055a1c1a0d2c07f03e20692257c7cd0a79123e46c858c88d3240c42344659206162a206c90309a507f647f863c810707f404140ed881a03b2116c4650459036624780d8878f0f1c55584690d5a2b0223cc3c708f212bc55645758b9615d244dc5cb1135225e44b889a9227342c68d49119a12346a487cd0b1a3124366848d18921733ac67e490999d633ea483ccb90ad523d664c8caa91d7325c65548e9993232a2470cc971951237e63b8c8691bb315463448db98ae31a2467cc5518d5232e62b8c6a918b12a46204429976610a245fcbb5085122f65c58b9e915f2e245cf48a797162e82452cb5f16e511ae2358b4e914311ac5a6400b969a002c59b43c791420f1c54448a1950a2a6a20fcd6d083d227e6b5841e894b35b46b8449d9ad635c2207c40f1669124e2078b3288d7103c0058b38882311ac58e440f913e124c252849d0822103c572489f88d62c8244ec46b163d107e6b7841e8adb35842b645759aa215d244dcd4f0ae9204e6a688129133352c40945cb9a4e172a44bcd250b95170e69185c28b7f34842e1457d9a3e15f22b5ccc70ad512b666284ac8683330c2df8341199d16fe2df8cda911f311c3f8c595186512a660184a88947300425144a197fe12823a9cbfd09411d0e5fc849a8b2b129c2ca875317ee1d0c60447538ea6305a2cac595184910a65e3842889332f1424c447d978611f23e3cbc108f91d665de846c894f1d7c253875917761fc45e647598eb22f6a3afcba50ea32e443a6cb7b0e232d9436bcb550d732cfc24fcb29092f04c458b4479957e11a2098c6ad0262127c24b8adf157a11e2098c13116111ab655484af950a2a5a1e8ca1f07a111de50e83d0883f12bc20f84771af5107e20f8d82895f12bc35684771af11ab620f8d808b97172c69d87511a61172e2e58d448b87170c69c87511a5d170e2e58d428afb15f469b87511a5915f62e58d408ad715ac1a08cd28ad716fc66f44ad895a0d0466844ad8b7e3372255c4ab06823332255c5bf19b112a625484ab0e863042255c753183d12a62ca8c2c8947128c2548743181d12a63a98c1c8947165461544a18942128c3a18c0c89471d4c60d44a18b2a30a224dc49b09421d0c60544a18ea6306224dc595184d10a6214849b0fe22f5224dc75917c5126625684990fe22f4a24cc75917c111f6255847d0fe22f4223ec75917bd11b6254846d0fe22f3a236c75917b911ae23584a308222b8c24d446b82622c32234c4690942126423e8ae088d304c458543d188da1c443a6846b07a211a43af45378afa24a213ac7c7125d02762f985f70bf217d435d8673069e132437586ad0dad026e4968921006a027404d827512ba1a1a071c36d025603dc071435b86da0d6c07280e2882b0b0435c406986a601f403443f98896170a1dbc931076614da1bfc36d025203e40714009801215aa0c8c18503210a9e1fc837f076e0a9c20a442d8a6216c421645dd839225c40e645db925217744d185da82270de41d980f302de039c0894439887e25dc21c40b5816a02e22e7c5cf1245144e289892e8bdb17b449545e98bd224aa2ecc5d91251175e2eb89288bd717ac49545e78bce24aa328c0070ca119660008658902b0dfc44747d5902a24c2349c38111bd1246002869287130e24248409f813e2482292c3770a491d8e3b1892e8ebb1d7449747658eca) (q (ReplayFast.packedGroup 6 0x66c0ef833306320c944c3830906760ce4025419b925e066c3e2822b1245066e49781ff0ec21db40e6400b934e0c7c13a830b03be1f9c493800b04022492005c92d0df62c9c49387d11a3a311463c81851256000c09a892309921bac37784e7092a22044448681035e158c2b285610812066c699849503762cf40d783d1124615842b2856319fe2a940c2892b10162ddc0018c2f125a35246708ba311ae230c3a78d5b089a17c41d0862d05ce24fc64e893119da03cc17988770d8619a45f9800b03b22492005cbb916c22d4c00588a515722a5465e8a83108e027c1a68075077e15546878537162a2b6c113419b8bca17ac07f85f9074e0b9c49f82f310ee0c043618925124e076408b8847013e19b403a89310aaa15e4402819a8a7719fc44386f088fb0bac1a643fd9a66102469a4283912e16fc2b68899093a165c44f42278822124c24b849f165e2d245a38b5d16b62dbc5b58b8108f9012e13a892b125e266c49889250a761d843ad85eb0ed21db42f98927125614ec2f280ff125a045c4c789850096089c41288270baa15c44354227844e101c22a856e8097045c4c2892b0a76179407f8523087e110c141893d104e0ff40ba81670baa012c173457190e221dc49f456f874e0eb61d6893c8a77235446b843f08860a0c4934523835606fc24a4283880e045c4c2893d02ea0eb41f4862d050620d2173c92d124612540d786c110e2267a115c925124e08060ec8642839b25840e641ff830a24ac46188d3039b24b437d8927124a076432189230992125437581af0ac61584440893f0de621dc36041c583ae24b449789bd134e0c7c13a81c5124e249418f830b030a24ac4d3827503ae24b449781d9022e190c4c284eb124607d4286899311aa235c21f844d0be21114224893110ea1d140aa892d031a063c3f3893110ea0614495892f04ea076432189230a1a264c46a811709d607d44c281cd0042198c1a785f70b320b9c2eb8579100a066a0e6c92d10ea24bc491850d04ea270c2fb86890ade1b040e68201045612542b88762839b175c402886b0b261b340ff8762838b10d421b89db01b6112c0e289dd1262137c495850d0a4615ec0e645238a2e01240cb85350a76103422b44c392622714497448f8cee19743f08658860b17dc1a741c383860d2c0cb8517040212520cdc86308ce066c2d0848f0b450b9e49181c30a4608043b184950dbe132c342886a804324b44988875030a24ac497827503b2190c491850d1326235c46a811709d607d44c2831f05ce0614495831f125a1894261888b013e1b0c01081010db21e5c49e859901220fec4dd42e793c20c7c2f086890bae0f143618579060a0b9c3d787b108ca119a4f0c5990bee1b641a786c3000a19c401b876311160b940398553122a14dc0a849bb81fe0e82344c11703b200dc26184a10bae040429b893d02ea05420aac93110ea05541bc819113c203fc11f86890cd225140e1862505be1a14445809f01be01941a8803d127a0d343cb83fb04420e823a2c931125e0614495850d125a0b5433389e109ae26ec3b187450ce2027c1a7855f0bee14924f0c931032215ec4f044c3838600dc26149e1847e154a4efc881102927660fa893c937b0c7c0ef498784b609543cb41df861e261c18541d783ae249c2ee81d91249075e0eb892f030a24ac4d3892703be143449189d91249077e13a892703be276449249b18d8226f4361423189e213b20efc923099215320ebc9a7063e0c2c4f0892f030a24ac0eb850d1246249c4ec892483af063c0c687e7030a24ac0eb8275063e24b4497899311aa235c22685f1126221d4493823106f206442bd85f5047e1a2435885530c4a1d140ef8669013e222c16f8021007a01943cb834d0122277a118c92704ea08c44ec8924846324b44988875125e248c118854d09c60d3c26586710cc61d8c36182e5006e251434284ed136224924f0c9270bba076449249df81ba18b24e2c6710cc6154c17287629363076427941d784ea0c7c49789b104ea24bc0c6818f030a1f9c49589df030a24ac13a831f125e235446b89a9087e11342f88449088a24c449389c5067e0cdc0eb89c30bea15ec35881df0c8624924e2c92d030a24ac49788d70be224c443a844d135215342a8823113860de42fa81910af608fc34486b10aa618940ef86670cd2222c423809f05be00dc01e8571138a0d324efc9930a1a248c49389d9124926c621a843701b6112c49889db13ba270c2bd81cd09be24aa0e6c50d0bea248c35885d703be18944d881cc93bb141422d892a93b724bc21a845f09be264a2a0c92f124614343b085130a8215424ecc1d90c85264e495899313ab17dc2f541d7925624bc2fb859901fe2754312822b0ec61a041d083fb03ad275640681df0c8624920ebc93d0182075c04f49c585d61d8a118c9230a9a132c2a8892f0b9e08c44c687630d0a1b7c43549c3925a138c1a78663079926ee496866709ae1c144dbc4f50e8d26c6054809e935b17dc28285ea934f0c7c18749a3897e0f524cfc877085d2676142823f0bd9266e49688751333199c4cac6bf03661b1a4bfc92f125614344bf49939256144c2f585f5069d263e1ef8538931b1424276497f925624bc3b0897f0bd526160eb81e709d525fe2fa84d692f7155410286b0927324e44954971833a067c0b0496d9102) (ReplayFast.packedGroup 6 0x158444e470780961c1a2c5c04b0ea50f462b083d10b162eb2251c04b0945231602588c494071584208413187a21584098440f8ac2103a236c56100960f4423646ad8ac20f44356449b87a21584025849b18e116561e885610b2916362b083d10b19127e2b083d1093d125e2b083d1092d11e62b083d108f10f1e2b083d1078d14f62b083d10a7a2e0a452c46b1149225e1fe88968aeb0ff42ba489b87fa226a2e1c3fd0b8516fe1fe85be92172794485490993ca2422256c3af095915ae1d78cbb0ad528064f28ce693ff27946744129825204b419349fd81fa06c24fdc7d316c22daa309c86f10e624fa307c6130c1e0d3a4fcc9290b4a17dc1e249f7924a07640928148814302844a8809e93eb031c1a644d398b2134c62d49f38492093c19349f1863e163a25ac4890969073e0f681ce8cab345468b865519fe340a4f7cd0d1082343a4f6c3d10ac22c9c24f49eb8f721e6a0e8c5ab0b6624ac0c381ed03a10a961528c4d185e30e2375c3fd1a0e1bac489889b0b7e27a62b688990b2e278a4f0c5e7136a179234ac6950d360d2a2d6c5ad1251228634c8866892721d4435446b8ac222842498b2513ce27842354493892611aa4f3c61116252796670837319c5158656d856115b62b7407489248ac324c429b8adc87fb0ff449343d187a22482025c04b0ac224b21d7c3af1241278e6b9841e93c3104420749dd8a52141c27649db83e615c24eac05900ae027a1ffc3ff0741210e09189009083210c420834e881310242008864938b24a449585f7101a07a42f549bd86520cc449e49bb8812100443549ad9576031455c4993925213bc4064981863e0c524bfc92312e714a4296834a92c726b44954043808624024a1c8f10fbe228a482c8cd11ae10fa165c2cf0596027a480c02910b506ee0d381bb0929064e0c9817f0a9923f62a881a30a9923ee495850313a9231e20083d8911b24a42fa894290fb24a42fa857b0d61209e43e83f31261209610887ae8f63155412085d88f5f0894103476d805a216a2aec0dd05e20d322adc55d0ab624fa0ffc92d09c607fc1a7407988b61102035c07900d500860f680208013231c0044769925e2334286875a8e8b341c48982830dd7160468a46cd9a0634420becb3b02fa2cf2301cb8d0c062e3a344cb27094d19a60ac894e8bfb24ac27186d90bf90f1e54a83c68017002c0ec89248017002c2ee892688ef01cc48a43d188ee00dc1e8464389c626c231dc925022e181a312cd0d1086343a01ec09f007a222a308cb3b02ee2cf2303c925069a2454017894e8b9b0e944c083a88b472d8c5b545a1971a181c5c7456f8bd608f42f2400991120022287c409124d002e005831f03bd060e12d8255064d002e0e6800b12e6249c2b889248017002c49341818302060c19344af80aa0c9a0e2c6eb13821bb2005c00b125e24b425786fb084e07142b788870812143c49182011249164e26486ea8ae3076408b81ca8a1f132428786ef01fe1a041d0456f925a1bec37584c912460804492456399fe16044868d051a2a0a0a2b0cbf3043a2fd229ac66d074d0ebe65e8333197d0eb61d783ac89872334286850f047a17aa257c927134e002c497818512562334494827513261434491820112490b9e2f982e688cb24ac2fa8962867324b433383cc85ff13c41a5428d851a0bfc49f431d80ea222a068c1d91249032e55d8ab9019603441a643018ae60d2a17dc2810d610bde342869085cf17e449f41fd99263292035c06b1119070e6528cb48017002c49385dd03b22492025cbf304362fd2010c12f038d002e0e6800b063e077a005c1c5124e00840c2800b125e070c0c2892b1186234c4d4804b040224920e1c1c3040224920f7c0451265075e0d781a109290736190830b049e09243cb41c584ea269a0e1c92d0df624ac49789230992143437587610bd60c7417b804b925a1bec49184c9092a1bac17385610ac6220417d893e8043008418f81de80430084190830f061609d412782490096249a010c021124d055626b8760804300842ee81d912490086493802104ea269a010c925125e24b40e68185125624a410089230a1a264c46b85f11262123c43a843f088a112422681d9063e0c2c4d38021125a07340c2892b125e24a410089230a1a264c46a88d70be224c443a843f088a112422688d303b2045c27581f5130a0c7c4d3800b05fe23ec48088fd120a11940fe84af038624c40c2892b125217d42bd81550c220a342a841c3838615e42e484670b31070e49789230a1a24a4261834f0bee18ec2eb84cb0b9e13bc29a4021838a075c2bc81c309960d2c0f78931125e0614495820112461434494892d0bee17341a789c309da198c01041ef8bb213bc279834f09c600dc0ff41c39246143428b81ef03862032179c4e3069e08ae33886f0844f0c7c18541ff8cc61b0a0ebc97b09860d3a0e6c925063e06144958929125e0764100892312fe235c21f844d125a112c49888750896248c3a28928838b061449589290bea064411d86b08017002c190830b124e093c12487970bba0764492400b801624a2025c797125e24a44ed807f08260c9c094804a8017002c49385dd03b224920cdcd051a29012e2a581c7125607cc28689228017002c497818512561434491892704022492005c18f031a07140eb892f195a31bc0058185038a)))) (q (q (ReplayFast.packedGroup 6 0x1c1a558c9310432112c1c941d1822e07640e84aaf924201cc19680a086230c444c4830e955b0cec1864aab86760c42554ca8312462a9c4d68496939f12141134609925e18244e7875c8cb30d2c5158658954719e40e24479950611e253bcb6d170229da550c8d718a12a7e18f830e8d4b1a84352834a953b16bc2d8834a953714343b349cb90d2272c433437f92320dfa54cc59d0ae52a5e01b80350d892a4e498834d042e1452548c921017e2a12535c0e90ba51a1e62c868718b5203662c83fd18b5022e045834c8f6320343d847e581ca0e2a031c2d900c60b8207dc0fb06b5162e3f2858a8e0f1f9438344998fca126245fc7e5117d10a63f2842888db1f94236449b8fca126a413c82714d624b2547c7e9110e21aa546c699125a0adc18d868a951707b40e344778082216a109c2e105ba084c23b4a89888a112452e4a8788920e22542c921005e1282540c81905520a141a7421d8e52087253fc58501fe288c4934a7d8fc629322d1cb9b0fa6202c2d14a7b800619b21dfc3bf07820d3253cc92f0ce21dac2f7470998b21c2462d4a7797322d8433e4a7599da33ca508c3c114210f961f28827125928461df8a1094e719341bd4a718b0a15ca537c531083929b6203812694d70fdc49248c192562304534c5f90bd11f965dc81e5176d103e2078b27165d0c063f2830094cf1204532c2b7044d28662af8565069d100e07f8402812b143447e40938126025416f40cd81ba033416f40c78f420cbc50c80c705b112de49084b7064d13e61108206824f116c27c4043824e010a531c921065a00d43e7481992621f544df881894c3249c08d816094bf149c295834a94bb05d40b8893c94b724bc3ad89cd0eb929663ca82510615295e244812f03a50136496831b0432013252acb150b9624945a28b470c222c942534a4783b217162e281ca86470c8c4964313848a0c4a3d8c7b1069d28060f881ed0bd527fe6508ca30ee2322c3a846818d0224ba4bfc67f125d1cce399892e86270c6c18949799a22170a45ec8b10d25229e45e88a7171a2e3c5c28b7912f22dda485c9311156195a38fc7a10e3e1e6a484c6b510c50fb6293852b07d915ae0df81ab0a9d12a62b584a88f8f15ac484458b8f8e162a207c40f169512a64ff890a894727fc67c43418682327c659404b8946012c2548c4292bb128c61f48d7894630f21a0c341140112b665b84ac88c724bc46b84631255079649281e51241209650f81cb03e625fa2d6c71309e216b215ac255056a20924a5c717148d130e261892a839b25dc0e6448f8d42123a447c48512b91fce397888e8fdf16c427888fe8b231fa43eb87ef0b2224c2266c45b0999104e3f9892c86d30034209425784ae0da2480c0411201090e1b7824289ff1cac2d643fd8e061a1c38483fc86d70dac4a544ef8b5213bc27f84ec80131f0c00449b1936224b227ec5b109fa13bc47f4949929224b22e5c7530b9513ae0f8864509d51fc63f8892092af16a44ab49e193c224aa529c6b50d660d2a2f7c5ef125d2946333892c86d30da43d74a4f996a12b2022c04510b5292e38b8a4a949b15e42b94a4b87da291a524c18500f1291e45685ab04390d8e1b18365064d174e49485d30aa9291646b88cd08720d5a4abc4f1057902e619d8314816f248c05b895701710ebe1d78908948730c461c49018232240251ccced18fe32546528cb5147129066508a3f940232c41a04a39895a27fc67b865514020d0451c8cb0907b20f468745b79246011c2db4a3d8c8a18ca51dc5bb0b720d2a4f1cc9b05e2327232ac93119da33cc6838913112e15b44f18597113219542df48b5916a20420e1cc93038612b251ccca11912323a4c5c7d112591d7e62c898b18b512ae3af84aa946f1cb44974403924e04bc2014a358a6614c4302422b8f7208aa3f6c59d0fda21824dac92502a225540a740f5876603d42e6469d823e048c19340a1814224822e9c9b50ba50946128869d1259033e067834c946724ac5bb880b17022e5a23cc921152a11e2518cd150b7d1cde39b8926945f0e8404b83a8945b24ac47e856f0a8128ae393872b06950af6395850b09d9090e15e820d04861eba1ddc0c101860eec26747d3973a1f4c5bb8b808c07216c19345a18c0616841a7460f971a183c5c74a29924a07640a540e981d22492513cca51a2a32d468284ad144b27fc67b44038806058243dc63710f62042511c4010741288620083a8943f14cc298834a943b085c16d4a1b80fe1d6a4a5c12b1295286619787a105b914de49885370aa5285e3dc875a92bf16f410ec8cd1145086e10d821d12590b6e170895f05b5285632285e480eb01d44904a13924a0f8c5064a119082000c1a64a0f8b6622b44514a0d806a0522505c67b0cb1282645588a2940f249c0b3895702d125a6496832d12d128160fc81608fb31f6446488a2934b1f644d249e581ce0ecc1ca40e981d214dc49849a59192151c45145ad8a5226320c3c5ad030e24aa030c88b00c221e2483c149010e052a23fc92308fe26942a747458182030c49e4479878e11e44d68aa48ac3249c079816f02cd0ff61bc834e85070a0c1fe8744850724c41fe8d071226195414144118ac22c9c4938925162a18442088b2f1689158e1fe8562913b0ff414143af875e241a255c9e5075e12aa2bec3fd0af90d061d783408ea7) (q (ReplayFast.packedGroup 6 0x103e2078ada89332ec424c455f968e2b6217ac5690abe15942b382f512891c7e34b871e95c71e8413a87ad061d1f7638a8ae28b4f0d5408d83df118d098e128826288e71c8458440f786ca03da1c4c473071114de3ee85a6897b14dc4984359835e12f215ac359056903ae07480ea84531a04114405f805e02fc0b9803b00bd2da615b8a9e96cf1e844f546a5883a1a944324837906e1a4a50ac585043d0ab615b831f03bd087e495850d1429051e10f820681372494560892d055a0fc4030809b122a039c0a34acd849e2b321e1c3c312512d960c4818b13e52d8e13a853a96bf131c0e24aad8a1608c2555c119022a0c9a4c8c24506422aac4c88aac96a312145a881d2959b04645664b5d91f21aac4304b5b85862d6a0d8c1ad00b606c25adc4d906c603da598cb970d7129de5988a7690733224647458b991220e2227c2b7089d0f461e8858a96b324c443a86670cad289e6498a2696af1ee429d4a3b8cfe28ea5aac19906952d4e3de8aea96a312140c6898709b20c220cdc90d03351806300863c969f0b0c160869d0f550c4e15b8312969b1f5c49847c18f822c2a4a8c14f12a20532208c41115b1295652a8ad895bb318c56e4553925215ec2a982850bad1f0643a859d0b3e1a943e04b4b863a223450c4b49924200d40ec8878938f28944e34b3f875a2cfa53ac0c312620d5c53a851496632cc45cb446d924e2c9c308846c968b293c5a1ca3f09520a0a3b6c9f30ed92b1e492892d07e207645878ac713e52d06492837306ae2464498802910ea199c45d8150820f041c4284b3f94ea0e4a59cc3050bd5111e3ef8492872724c41c9896707190e261f7844707112cde0f981d287130c940f18388966b02fc0b9805e966718144114669927211941a741b7924a045c0db86689663202c5bc4b2d924a2bfc4a78151117624c20a8c94f02a203a432b4b2b8d3a072207bc11501ed2c0e02a888a90d321a45818b0a965323e43558b0a964b128c6824b2382b2074a580c0e5064d115e0248456945300d42b8815914512bb61b18ab68b4f169c5764adf98b2316c3848ade89cb2c544928927164e184458041bb83761392590cc4d160d2c6e1b98b1a963f23cc28787df0d32124a58ec029064d1f063428afc8e3f1f044b9871e96370d5c2498930963329041414b17975e12621dfcd0d077e343a588c4a30ca92c3e496803515952c365a28ad8961721944e98860961313c44ee4b0798c22b72582c03514512c0e128882715952c06253860095ff00dc01a86be93bb16a44ee4afd90ce26cc4354afb90ea1f5c13f89b310cd270634c89c095e723d4513cca5075e293c5794839921a324c513410d821a20e257cc60116d9204e300867c8b2f204c2cb4af78cfa1b5a513ca27113925565128d4912a922a645488a295eb2eac2c549559a0a3454383c5bf13d109f613e892c84ff1f5c249427d84fe255413e458d8b1a1c1a579c90d144a066e0cd889c93831f5c4e088871366124a4e0c8870d21198634889308923135c179834f09c62704330849086ef34341bb8d0e95e31004493422b8e0608aa577c8f90a5e1f045754aed8b0a2932574ca5f0696183626583d489d3199c43a8ae881ef062407b44c58c1a13a2206c40d09890e2e033838a804f00ac0134aeb8f421a8c3cd48b9917222cc49f4a0f86961fbe28487ee8fd31fa447988c9141d2ba62bd881c95cf1d0c3a6465b8cb6282a572c5a70b520d2a565c92d064209da51dc67915a906d65c681b5171d1e9e49187c50a1a15421c7c393071e036c56543c391760f0a32fc6790cbd16ee2dc85bb0cf228ec3428ae28cbf197c3f087a695c7197c3d3486d8b8627a23e4c8750d3221b22eac7c90ba92b863de879a8ce719cc1a74ab9957224ba56fc703069d07560ea81e703952ae633f8ab8957f110c22a843e8e0317dc2fa82e70e020d3a55cc92f0f8a143446a8a5a913322642cb4a758886111c49e456381b622ec1c54283957e128c141856314e928e655f8a388cab2afc32a4a83957e0a0a375cabf0dd527b655c8a8313d9271e55f8562913b2afc44e474d938e1d321e8ca8315720f4246fc9c711bd17064e385c082632a0c09846ad95062ae43564595950616522c6ca831572163224fca831572127a24bca83092d0f1e54183c68c032ae4300453d95722a0c29e48a595722292235cab908d62d7c5ba456d957e15b22cbcabf0b2d2b764e38c7295b72ae45ae4ad995722d6a376c9c718e919ce339894713421bb22abc5570aa12b5e3e284c905e52b563e284cb0dcd2b4e22582b70c170e4c1cb843e89d3182c274854295a310fc4ba8436805b00b413b43058bea0c12567c0e511212b360168476959703a42aa449b89b210da236cab9138e2a0c236874d0ebe126a4f4cabf113627a21bbc3bf06ee210229bc0e90faa274c29b4a0d90ea24b44138a0d1249242e2bc890a959319f435cc6b90b152b1e492803515852b164c188509587249407283f102910e1643a87df10c50e0e1c1838505b12b0649683f110a11d7e3af8c44957f356c2318d5c938f31b415d8c6e8fa72e1c3e942fb850a0bea0dac5fb036a24aa25ec92d097a06fc4e386c4957b047449340f781ca03da55ccb51030e2d4a4fdc92b16f22e144fd4ab788960adc21b4ab586420c2a027c04f06992aae1908aaa9567289468246d78dae) (ReplayFast.packedGroup 6 0x249408b8a2894a324843fa87f703b22092523cb05124928e652886be944f12140e687b48f0331143e88ae68e0311543a246ff8dfe1c023b0c005060919861b9866086330c6419b830e8cc30d5c330456396d628ca17cc50d0ec100b64988357125a24a41f885630f02039418182f9005a13621cbc93106ae0adc22585f1072e0e4a4dbc93106ae2b4a3d7c2550f5d26a66448c928a072ddc57b892a894b140c2cc441f894a107a4a3c6a311f2219244fc8f90a5e2d4a42dc7970e991efe12f87468f2b097c3cb8a568f0f238451340fb831203ea3c0c0db115a182a362c1a10d891d1e3cb87b48c1b141c2a64193832618322ffc52f0bfd1b2627189470992139a34ecca1095918f64ae8c508317328c2564069831601a2315c1e3150d177e3b789b68b8b26a42cc40a3952e028a054caf1015115ae3cb81d903a512762d283050bb511fe31e8a76889321f444681e500ea1f3a1fbc5a5060a177a0acc49d113d02a60548921125624944478926820f28cc57a40a98152056447c8107136621d4287892f090a249430e862b0c62188c49488bb155a1a6457e87e10fc61a14490880f10fa112414584e31546249c0bf874d07ee26c2224c407124d0a2e491850d0f8a064c5744159820e21d42878485124a0564495892103b21a642e28185157a219c2c3828b06e6137a0acc107015224bc24289251242076434e8187031e24a40ac89250402249a0acc9230f7e248c2868929030e24940ec866710ea1e643c387810f2a255c57f84a108fe01d40e586bf124e045c2b8815909d61124596447f9246143449488bb0cce1d1c446876b09ae28642b5847f03421b223dfc699124e045c2b8815909d62d0415b800a8d3b249449081d9090a1774493444983261a121fbc18d031e076401a81cd064227cc25082c109b20c3434e80a710b50d2627a85050a490b561ce839b0869057e4cb8436820f24b4083815f0492093c3cb415f82be121449080a911f22992083c10712562494490888f124d020e1a180830691041e4928921020e223c493410792521efc4928927125e057c49180a90b4a1014322892d124200d4190810711e623e4287848514ca0944124824f056e0b541b9899706e2246457e843b096e01bc1fb8449088a0784050884310a10b5615b89230f8a143421a843714f2117c22e82d50ade21a40504843820624f23eec93309b51f363f087dc827304e42e847bf8f7e2484054815f11f212144968a650492093c3cb47bf890a248449289270e9b076408b8b368b77031431c42cd88920b32083c92d07d6041a143c3c7094d057e49689210642249401a850f125e121414381d902be24944908201124d057e49187c50b76061c0c2818f031a24a449589f311760c74286827d111a21e449381170ae213ac0ac815f136a24cc07484d909b6175c3538b088b7707642ee892689573144249cc6515b112466448750885b0adc18d830a85170b041618b2a8463136426f41cf895633d46818d170b7e15d424e87cd113d047e08b81ce815324bc2878925124202a408f82310d322c2c24987c1124e24a4248888f125508c62038926839700d4190888a823f2494242892f0a1e248405487711a3a2c54501840f08d62e8c0ec811f0f6a291c0e58187031e06344958b7712522d840f88b2710162dbc59788af170a2e6c58b804b0462101c4934231988a1f4434c848f11ba2c6c24987df0fc6352414589f3185e235c6288c650dda249c30889db161a2a945b583c71466139457a867d18721b5c379874315b61d344748c7f192a32941188cad0016293c26c84a9005206dc51c428b8a1e1a6424987e3091e07640e581f10f6a06340c3892702be24cc26c800b046320945b3411f957a1a6458540a9924a24843df892f0a1e2484492892d006a047c145810f0b76142c49482310c5e2494497850f124224b401a811f0516121428589290fde248c216832106a62c2c128868b061a0b0459f89250152029c0ec88430d3a048a59fc1d910f11efe495888f124d048e3cb87be823f24b4490850f090a2494190811f124a12144908287125a00d449481d906420c7443c88bb0a1e24bc09189250402249a091c9230a1a1f144938571022e17740ac815f03e2061c0c7818d136a22344f9860301d209f449982c10bae136c3458b08823f24ac5238abd023e048c58584d90d152c2611588699246286418284c909290a1e4968321050d0a2e32f8868850f091413e828705160c544218b4e8b5f24a42d783c28b731f8c2dc85770afe2a6257bc92916c2202c57b47cd8b2e15f46888d130b0233b43e64a75985e1bca4c9cb3f12610b3649082cd05aa11143a280a09167325465248158db2150c45988c30d251f0e46985d48de71c443e88b068b6314c45b344d583161352248c69909e216c445d866710ea142c44682310c3e18541e28555132617cc2fc86d90ffa071424881a1034e1b2440a86f30f8628464698960928702f406080bf14e9237e0f083ac90d32c2c43486af0d09197e2ce865f0839135649581f909a923166868a111a1d22fe46689428e0f090c25c83268947128c32a8d050b02345448987068f6f13643db47af85821eba109c32d04250dfe0c6801306fd012e45f804a8adb22fc462442988522312252c56d094912762b6849c8ddb1bb446f4adb8dda320a56cc6ed1901))) (q (ReplayFast.packedGroup 6 0x1304507408d826604aa042c085011a281a2bbc0ff02c1146e49581f90359130e1f389e7161912ae2f385e9137224aa23fc83d1a19102647c8a530f350fee02480470a9906b6495845b01fa06b21f7c92b08b627f21f3c5cb0d12157a1cbc6450d7904ae0958326864b1f7c4af427396c22dac23f89288407311446e88cf18b2316c3848c510e06235c2d08195972e1262082c41d1665026e089834c805b209c1f88b4d15f9001e242892f005a001c04d8713058a248434c892d04a22ad2054c92b11aa285204dc925015224c41f883e6800f249c203850f15e200b40ca892f124e026c00389310a1e209c57e87190d0a0d44495871504561c4c1628373124a2484139892b12521c4c49088bb0b4a0b1441381050a1e199c0f58203064a0c3c13a84090e1d080e4958929124a248438982c50632169420287170bfe080c22a82cd087d09ce49683210616092442d420392421d1449e81e1094107ae13782730615001e490892f01361c5c2878af1005a209c0ca8afd06e60b14492892707e22afc202892b1252169449683ef0e321c5420e886511ca23bc38989cd020a0e5c40187ff100e08ac3a28319127a297400381e103d6080c40a85fb06721ce42eb4397925e026c4928717072d026e15b809a851f235c255409b9242143c578802d104e065457e80a9125e249449883f1125a0a3c04d892b12520fbc493840506e6041418c899302e2078406081eb040617ec1fd839681372494016893107e224b4494892f0a1e065404d839687f724ac2d28afd11e623342c387f50fee1a942858aad0c3e17aa147c92d15fa24943dc88f915de1e844a389210b62167c20e8677051e146c28f899515fe11442068456860315fc2bb830085ef21d434c8afc805b00b4490410396c624ba016c927124a040c4968b0f0492093c42d8925020624b42878195005a2c3c49787150e321074329892712560bdc1b689f30c16249217bc7190e2a0a2c260422b883a1f8c14586848207143c0ca892b0206169449441038a1e0654578802d020624ac4928653125e1c5438c841d05ee1a443f1828b124e198411583fb0a1e0654578802d0206130c49589250ca624bc38a8719083a0bdc34887e305160d4449382c506420c2c124885a87f724a4492892b117621d4333840507f60b142ff873b13360ce437a873f063e1c043d8871d83ca1282380c2cd0c561c0421f470f925222ec407887d09c62d7c179428b92461914145465384a21a64587460b822e1c7a2ffc03715fe26c439c86fb0dea1ec4204c61d0c2e1022261c71d0e420cbe20e8b2885fb00d41908878843b24dc4954103924e24c44928103125a045c10e422b8e4a1c8c20e87be8207143c0ca8af112620d5c01682c50206112c305421d8e3e2b1a081c7250e461074387402d92422494493802d125a040c5878249049e216a081c50f032a24bc49280a9125200b45878251124624ac3f789b712461914479894b00ae1fd43fb859f051500b649080a9136e02a4498802d124a0e24493840706ae194c494840507f624bc2878195125623cc4a5809b1286040c49281e112620d5c225831f15221fc4549410393260c64219874c813724ac46686990b4a248c322850d0f8a130c1f688fb11fa0bca02bc8f3149500b6492892113522c3c287892b124e065449780a9080e0fec20289a9005a2494490892d006a23e449485a5126222b410e87f50fee287c1908aad1496076404d88791546250c4ed402d924a24a4490892d006a1aac2d2893106ae00b44928921125a00d435588f906ae17fc08b81d9065e0e24181814b10f2214455f8102805b248c4a1802d06420bf44288639014202dc115807500ae1ec453d838e8207040c52e49db8996248a4d4c92b015224a42878195125e1aac47c87b915d616c42998a4b136d1c7e49281d9148e063c59143e78d3224b20cac195090906de4908a951551065649489270802101c0ca8925022e24ac0db83e7125a1a6438f86910fc624bc260892113b61ed42b88923030e07c42868ad509961d540e2856f0bf91c7e0ca83e7125a06dc49384010e1e0e5c49243e7836e0f9c4928927022e0b145138920836f0f9c4958927015224c41ab81b712410f9e1f38713125d0f9e4938401124a065405489a9125a0e5c35583e711e21fd43fb871f1246276c49049a9924e02a4498892507e228a449047bf912a224c430470f912a224c4114503802e140a379c2610f7d140e00a80190c0d08d663286ec832b24a453c8503126222ec0ca8a5114f20b144928927022e289c4904195925a199c43a8699125e1c6439d86bf032a1304342823516b1140e5288a79058a2e8c49289270c222c5423c85cb161a24ac5bb8a03081e2dc45c285a3162e24a45b08b6b14662bd44ae846b114e012c2038c4518a2232c2008d1d090a32b44978c890ee21c5c6a484e50a0630ec38786ed11c22a5c4968c2f0f021bcc63f8adb1352323c6528ca1149e28fc2548283073a17c254bc925022e289c4904a79924e24ac52880a912620d5c49081b7890a249408b81d913b61ed42b88923030e06340c784eb036e2b1c014869909b2002a223c699088d2946528848494af1f446184a5194a21c4c4974a51925e249c3dc86ab125602a4492892914ae24b43d08397022e23c44a58a510f35295e4928927015224c41f889211453) (q (ReplayFast.packedGroup 6 0x100e247834a8087248429789230e9a063c0c6892903e614cc29886290c5e011c02180010d0a287c2018a4c84970f8c12587008b07273438c443792420adc1b38375125604940ec89cf055a269c12f826104ea1e5c42d892f03a6248c4a1850d03ea1d6c0408677064e0db452f4351856e0d4429589231242273c12f885a86eb061424484531241020e2418083030a114c49040838c5224bc428852f0a56149c0548921069622a4041892f10a224ac297852b0a4e18a4054892111521f1446a821f0b0603fc1a584830c4204941ba818d159e2244494893101d224e44a088bf04a20934496865d0d920adc3f98821103210da041c8bf000224840ec8483024a1f9c130818f10b6074c0fa80818586063c490831f06d201bc4d389d5013e02040808082917f2144297892109062992454c483055921464548921125618bc2418923125224c429b8851031e06343f3890110b6000450f898e915321440c7818d0fce120c2d3489d84ba14e2273c6fb09cd214624189230e9a248240cc0db10310d7e193835f159d054e0b780e702a5164e37d859281e324b43d08a388083249c08c81f9008203c23eac92110321f54496821b006a25a425c824a8a3b24bc495851d119a28b207ac45b06ae03d2417cc7d192a23d41d7890d128e22722f3c92303e207b42f3854c8923138c4198583105d06062488ca28043060401047f784b21f6a06bc01b002e0de44918a1901ad1aa646687f688771aa43e6415f82be10ea3fbc7170fbe22a23f7c93106ae1fa6498834d0cda27d22f2c0ff01fa17922e4c5c905511f6e15b88148f8701242b0479592620f7c1db47199242133c428834c8e2b2494073816f0ffd1c0608d88c68d13103c58a8a0288a3248401b845083c70ecc0f1441b88362482115c7e1045519e6122868887a309843ca4045808a0f4229ec33b04ea25fc28f449f883a19e2022c49f0a7900460088044811b02343fb449d893a24a22a9c5531261196e39488be89d322ec27443118f720c42087c10f13710a163ed8936847f08fc142462b8e261c0217ec2fd12410e5e1cb8922805b0f8c0164331866218aa0e5c1cb124117b638c8aac8b8b1c5432d45b58e2e1fa215fc5b5086901a615f80688a9f24ac2e285ec84b7153c49141ef84b607ba325c64b0f851ebe1b787ae86ff1c643f7400f801e0dfa23ec47d19350a2e496831b12390996145834a845b08b4132487f90fe2562507c0611229271e4988cef138d245e44387c888bf245c492444d88be1132505ca75125928261bc882c93fb23f41a7408b82d2008c04548df84360e4a0f1c9210762133c18081e311bd263e3f38a6686bb0d744c749fb846e2d52188c275062127d610b839288fb32744f1847c93d30b943ae4869924e07cc39a44218bea21a2180ca850fe219b20a0c7310e5e0c042a3413f828204fc445441b863e01bc4eb80a105ba01944fa405986da0c7c225841b126224a41b38a67084215e43f3857300de0da41a680590141276e05e87f093b3033404983a693af0c7c03782d8939b082c27c49b9910e28ea44fc21107192196389889e804705a40118160884b1094432496f8aee058e4b78162936f24bc46a850514b526ae0e2817f136126a643a8925006a24b24cec54d018a1562034c06f00d10b7e03782de85330a6416386e8933324644abc22314d9254649582e70b4a08724a6cc9511ea0ebc4868897083e22642df89479a2a34145128a4f107320e465347779242027c04984ce8ee71dcc3bb893e9287117c4668434926f19745054703899e0eec38147098e120d32104c20909f11456498834d042a1452483c921006202fc43c48d9925e1ee42f743d394360f4a467c5b3141113de3de84f68ae715cc07f8a7114fe249c04b8a20916b249c48a834d01e6281a0a6c0490dcd01de03b814c915b24840b78915099e214603980a08087097402147e58fca24c23ecc06f0141022603180888e1b22ac39487d88e17059c07f83610c8324ac32289e0884b275c43143298e1a1c2c2124099924201cc19480c9013104a60ec8640808b04a402244c38ea6249c5938b2f0985168e5b589fb170e168a3d6c7b90d5619fc37343f384ea1ef418743238f5a0c8a0a7c3f3029d19e633c8ae8811f0124047483d924a2484496803500c2253229ec4790ea62cbc5868b6d0a7a29dc49447259a2a16fc3924815863e02e20a8c92502e600bc0a842ff8af20bfa3ffc95112491fe619f833714b91fde19387e708ed1fd610b89148b2b248c55389ad0b291efe61787808e4b226c4f48899090e0562391c37306ae2d6217cc367163505f608b892482f324bc3de82f8810f2cec59e892702fa05e203bc077010e281a027c94f120e013a390c18715162364495471f87e224b434c83f307be2a3a251ccff09451c3e3d188b482ab24bc2b781548e1b0b9c38684248e1319b4381c22307551c0634b8b668d9b1c4c570412383e6048a047c08f02c11af628983048aef07c42bb445f88be24ba2a0c7bd0a811a2619084d9017111be0fd846e8cc3088c14e829a8a8323f42a04653922a05b2021c043064d0a1614285c51339079e0f389d887ef13d41fb461f808e1fe2305c63f0c9917fe4cc892c8bcf1434495408f811e059a2a7c54f135612522d8c12f09120f620bcc179069916862988956826733fc2c086cc8257) (ReplayFast.packedGroup 6 0x2b343db4299925e19c414c86e70bde0b1435347eb8d320bca059c047067602ca0d4c46303511f5615b85f08f97249c07e8a048f1702a451545639262198c41885d48827158c20947858cba17521e8cba307a22bd23b9cb2f161918364918a5f0c1a0d2a3b3c9f30eaf0c84185475587a212622eac5d5126102064948b6104e60614040473d8c8e0b9a00cc01d003e0064498844b0fdd0a261448278823f061408f44bb924a20f408a811909751ce6490899d013d013e43c8061009d1cb65c28b9a8e4b0adc22582b5086d016e43a805a8d9331143e88b208c5321a445a45838c7e18ca273c2590b0509fe351827e87df03a422f416d88c61d6a045c4c909cd016e4d488270c5224b201fc03f02e605b2011c92b01fa008c1f781ad00b6022a307c0fd0092183c1298b0a8d73209c1f189ca835303fc0d4821e8c931924493422f92461434322822e8d6b06ac3784541924619142868540864b23cc19246b38a1a1ef4289422f88461ef411789fc8d1b24ac322850d0add19ce49380f90c93101c0b04629958a09da1c2c8f30709082e22d82be828f082c0a346218cc60d3a2c1c251048a160a13bc827135209da307c0490a1e05822eac81b135e205a2e2c6a310ea109229bc59d0a6d16f64688649110a175221ec77319390f9e4438b5c836b24b419680351205021e23188cd087901164f68b610cfa11e41f3827312521ae402281b50c1e0014043458395f624b22b9c6b507a90ef64978c890ee2323c6528ca10777293c51f83b98952128a11ec3bb07720ef43a2423b847608f22b1c9bf0d8108f611e86b08abb341448787248aa30edc11984fb803a1c6226bc9230f8a0e5a1d6c93106ae0eb41c84349860a135c1a4834e89ef1fac2e244b58a0a1dbc3b34489927211942fe8672802300ac0084169924e05a44ad816a88d324bc28688d509ed11863f586b310d5108e491850d0f7a19142978550880716f451e43f9867e1d121e8c18512522d842b141098212210a1e6c921017a2aba1bdc925022e291a1bac92f0ce2296a1b5c82d000611f2045c08b01e60d321afc92f09ae19c438988d886ab004c49343518a8e257a092c96309c5028e23188cd057d02064958b7710162b22038c96305e5010e34287c88027049402184890b4e097c13080710f2e0a5c009835080e3010c1aa83df00e2010c24485a704c2097c3188375125624bc040844b056e291421b87df119e24a2038c44b0466010c03882b701450d4649081d9063e00bc25b4301863e1c6214bc26104be0a5c3f34233876e1fa20eec88111120b9a040c08100e2010c15d80a39242076418f80730fe201944f84081925e010c24485a704a204941ba892b0c521884119852f0a1a2484126825904be098415d81d9063e269c49681dd12520c442f280a3037a07d40f9835f0101028e495850d0ade17f42f585e506aa10040518403009202bc33887cb08420c02119c0430912169c12f82610f2e1224491874d1241077623189d107f1028e20085e514c101c61a8892103b214ac02184890b4e0934496826104be0774128835506ea24ac314861b0c4224bc38b871b0a1a1f14260843706da06bc3cb89431252036c3f38963043e15bc2f58a5b0466138c33885d300e2108439e873901450d4602184890b4e097c49181af1241077649780430912169c12f836b024a010c1ba892b091224a42d3825f04c21e5c1a88259049a09441aa86290c4218c429585271242292c3a687c5125614344968435128611740aa86d90b26075c0ee436b924606bc49043518586136414bc0f906bd077642589b0835f216c041c261120101661268ab4808724c41e8892f008624bc49883d1091207741ba892b01061004314861b0c4218bc318812508c6108c02c852f0a661e143bd878b0e5a1c4c4918a2b12420d9c0f9874d06da0764494887d138a10640c78a910af2092c2e986b1125a11842fc86d909f61cdc234868510ea1f244b0888113860f343ea881105521b04173821b108a06bc16d855d06f50166211893107a212241ba82bb096a24b422c88750ae624840ec89cf04be09843cb885b124602043f3836d06d6297c074865d052e195a021c059125e12240ee83751256020c314861b0c4214bc29987850f161ca43968923145624840f9874d06da0d9c0218929031e10e42bc824b01b61ac449686d906a21d542c1435188021bbc0248a610d0a1b2202cc2bb09120dd4495836700b2250c0c6818f131e248202cc4890576020c1b384b5125a15cc34c835106ea24ac31486210c5e160c49089cf134e097c130827500b21e5c42d8049057e1a34377814109c5016609284010ac20d441b382bb06ea24ac314862f1242273c12f82610f2e216c15f8441124622542a389290a1a1c2c0b980588d9303fc54c45838d021d5c2f28a228ae70ab4490442392420f44211893089632c542c6442381b612243c982bb044e097c1308423086f1e5c0af4423915624a2201c5f70db21bbc02484c90ba20d3c002891487a3120c4978367126210dc490852f12461d340c6818f049624b42998531080624c421b89210a5e248c1ba892b125215e418f81d915221d340c685330a620d9c20086290c5e04941e88423096200a403086850ae622d21e8c921063e14bc49181d903e60d9c200812507a224840ec8a9103e6240442d87370b05))))) (q (q (q (ReplayFast.packedGroup 6 0xf043b745158c9e14520b0c161124d038e49485a5101e16ec07140518926206c6478c7d160e31340288c3910262cc22d7c6190b5e297a049c0cd01260e8a3e6c2e312291f2e492888f124d0fbe0f283ee8f7f24a421d8a9d069615e42ed47b18432112c4eb4031806225223b7ca3f06d632823b5cb0d13ce0f1a3a9c79f0f3517b640989e70bd91bfe03987ce8a3701fc28585091256146c491461f8c3e0fea163c2a1058e1b0a379cced18f2124c57388e903020ebc64a8839147e293c58846ed925e1f1452d46958dfe0c121c8c69512750e361c8897d07191ad65c081948d07094434186ab06150f1e1e3855f164e0a1a098c64302611ace6338ad88d63319c56d46a198ce1bb234bcc6515b51a264ae88108cfb2574629466f91ae2042235c68908d5103e2078b6e8c1f103c5b845ef881e11aa2f6c9ed0cf9172e4f68b6c88f311e42e545e788f21d4a1e3c3c70b95171e307892680f3262403c4097812e24aa2a0c541125d008e0118926852f046c14b4089811224b22dec9890de50936126892e83a7063c0e945a9848a210a209c413125902ce059892284ef21d413b45838d6624ba2abc9db12410d7e45b887a82f705ec1af44f78fae245a123c1f30bcd0046123801086b704541ad449b84a2126a195c5571245038e28280e283b70cac0ed44e591de16f2261c6a109ed043e088810e847f08fc49544998b5217b223bc7bd14561e6a201c92f0ed619bc2f742858d3e1c9c14243ed8d2e27aa015c02b090a1d3442d82c1039909ce34484790986160c27285c7009609cc24c412d91e60fb4201402b805604b412784768c870f1c3a945c796e22db43e9458792562ddc405872c84f7085413d458388d62dc4453415387e2054a2bdc923154e26b4098433d861a0cf449745558e2e24ba2a1c24f09890d6e07c835a839707640e545258f7e24b2262c31f049200d425b41c399de23a41d781c3138d126e28783cb0b0d0cce4938719115a07e4548803b0271027e4908333013d122e2a1893f11061bc203cc96500f10f4e49381f101fe25ba1e7c42b04ea0f4a1c3c48505590c8e492893101ca04543f287f50ffd0bfe07287fe85f71c5426742cd8eb227fa140c89f1261058e493840701fa1f2c0fc804702c5093628687bd0eb5060663c8759030108c63ec892083a3169431a858283931ad437340e389ea17dc3b78524816b24ac2d28645127101464928611124d008601083d704c2097c24581e50c3a07243cb402180a2038c05a80e9124a2484010892681c70f5c130825f091624943a3892080a3038c49488bb049a24b41eb826104be122c2ec892500a203ec3a3892081f723bc47284c481c724a445d824d125a216424584f501c603ec47788e503a2131427186b1050213a20e8c051124903ee49083d704c2097c3a3892481c724a449083d704c2097c24585c7016a1d1c49240b592520964126892d07ae0f3c1308859109a214c42f848b11de239449787cd153a249405a89aa80a30934496892100a224a445d83d7079e098412f885909161d1c07180fb0b4a171c493892b16b200845ad838715a103ee49480e309ea13c442f824d109a24b4245885910a60bec2748891125d038e126892d124209842458051079e21640718929117603a45ac8555070e03940c3849a81c70084493405187ae098412f848b11e624844928746804324a445d824d125a0f24130825f109a217c245805111e6074401089f7125600dc407887d0c85014649488bb049a24b433383d7079e098412f8859109a214c42f848b0e8e23bc472889507ae24a412c824d125a0f24426885310be15ec028817502e605bc07184f509c624bc3e689ab05fd038e494824d0916217c429884d10b20f5c12f82610e8e23bc47280fb064623e412c82cd125215ec47288ef049a24b41e782610916131427183c513f2061c49580e304610b364d88851059a06840e2892e859b0f5c12f82610e8e0f3c12c824d125e24a42bc88bb0f9a26ac0958923056e2a7c38c833f000a0b343d88868912b207405a88951252214417d489590a2155205ac929098a02d217dc92909ea13c445d82fb125e2246126892d0cce1b1c4d8825904c21f340e289ab03420d2c3f5836d09b22b8a434cad1125521461e78261030e169449580e3046103ee494824d125a199c1eb83cf04c2265436386f5098a02d449483cf04c215ec1a784f513f20f14495818701c608c205ac92911762d6407d86b080a31ffc4904025804a014405a4845924e297408d8a068e872c1c56e875f0e85210e19080b88f97249c02384070f9520c61128a6c83a712140e9481b99fe324c47a8ca7075e293c1418a25147e066c65086251059206646a8a9a902f22ac0af46558c4e24ba28dc9650a350ba66768cf30caa121c54142e385d20b8c52e43d9849a12041ec428b8a1e1004585408992620fc410c87e506360a2c15c808882c3058c0b0455d944a157239ec7df0d6d182e495854f0c8e182a310c2e70e7a284207dc1870b66169449580fb046109064988a810482188440d467b921624c232cc67b0cb1049e504847c812f249c2668127012e008a21ec43d193511d6497867f142d076e0ed847507ea2a1a408c8cb11b61d7c628418383061f6a3f9cb610b45020623c8a5509ca0202253c479094d1fbe07e86488f6f097c13087968d4f) (q (ReplayFast.packedGroup 6 0x298a172c4cb001e012449682e5124a223c49042e5856e248412288150a5e090c196892b0b4a24940ec81ef006a232c25b80a306da1a341724143834a118c22d81431255110649588d50a160b9c1e944359256169428285f709550da62d288f30a6e213218bca2b09dd0b965158540847318d431f85f30ca106866a4858a82871694322868d043e258c1a782391456160a04cc1ab0341023e02486450a1a06a4264868d011e1f0c47d870b069e12b40b981450286001404c834c801f2494007892b111e248214fc841128906961b987df057d003e497800f06ae06941208ab6852f169432285bb134223ec2fe86df053d090647987df1295069600783570b4a24bc43a892100922adc05188f30cb61f7c46787310e5e107453282510936218c1eb89251242299418f844b056e0a5c2b0806f0836076401e414191f2027e50f862a801f249449082410d320adc2f48921125e050404f83730416028c3f187d70b4a21d4322850d034a1a344d084c9099623ec233834f0d0a162433185130ce20d4c0fb872b0eba0b9425e845103fe003c3b342418e9a248a04fc921125e027c45d8b590af2249416f874d1245069628684df1286190204fc921124a0c5c49789210282169415b85e9124a027c0d28d1d0c8a23e465686110bce17bc5b0840f114e0c7c63c8c891a9233b440588750fa2270417b89a109922c9c37286df165e31141208b0d06e2168c5b5830b162a129c3008195009623742e083691026223c5bb43698dca31144908b310c7a124c40d8c8f18fa19f461c82f5185d0c5e3a6892285eb093c0ec84c4834b143432288f9056e057c2d2840106ce138442f8853023610d405184590d1a190447d8ad7118e096418b8a88813f2484492844106d20bdc37186df0b4a24844978141056e17a449288750d6e04740cc8699102226ec0af80490c8a1324120836f06e2069404f8a2b08de0c645b48a890162174204fc875125e16944908141056e17a41b482f70dbe1b8c32284c9048231e43e886e5188a179c5b0840f0d3210442d185ef114e202c492861116d62c5459384a70c02065402588dd0b8222244e086b7033220444b68d1d1912352423e850d056e17a42d288750a5e108c51581d907da1d6c24787a505ea107404f898c88fb32b423e888f16ed11f63728c45094e1844405804910262cc431e8493094631f433e8c39119630ba220c74d1245090628684350146082c22e88fb0eba0c14172824086d32494490892f02820adc27088750bd20d9c05183690e9a248a1e4c36b08fa00bc2244369863e0adc2d286450a1a1a3447d8311099225141a7867113d10b7e21d812a834b123c20e8a5f06a626340ec88688283169443a804911e6233432d87df1296233c39987310e5e0c7c20e8a65061e126c13a83850f920f241eb86df034a1cbc39887330a1a132426585210696050432a836d0cf6263c10d82de834b248c237892506320d9c19883690882115452e81a486d3111454481a5908a174407c81a506d2263a350c11b0d41098613089329197248401a837102fa076425c8652914707645484869864e00a4279440d8bfe1afc22b840d08a1194e3b689188c67169447988cd11561f7c319886911450f76024850f02c10f6620083dd07b106c60d8865291230d5c44848c7809203fc0b344ef89de0d2a232c92b11aa119245fc1f302360adc4e7808304be15aa454c1870b662ada44fc2e70a9d1a7e34f8727126d22562e589e715f100c64968245054600c2227c245090a113a11dc23b12f60d3a33ec6d30dca19f23f2c5b311ee1c321aec25909020d723e6c31b0f99037606e8392895f24c422582b704320c6c3ac824f04921f94257439f873e0e740b0453984b214e21c2c6990709224615b844b1491220e43a868510c521ee031823280cb01942c7427d96c2168a067c24912690136496831b04322164170804d019e09f2434c1990b3a151a33ecc5b0cf9196e455865a88df116419f846e90b30864225806290a30cb40378758854b18f4152442d8d2e2c1c2168c4d048a31122bbcc390aed04ae265812a8f9b086422582e100c61f32426c8ab134919f66228b208aef19f42bb4843960e205a417cb611025205e63c882e8fdb221c3f6436586ca1f923b7c933123d0b8610c844b05c11d6610c844b05b10fbe323863f11710f1649488bb078a0fbc2eb451187e2209c288892c8d671dbc67942a589260a94359455d992623a465283af149e1572256c45908aa24f21dcc75107710b363ac82cd194e12b43e3855c8773329c6508341095a0ee23d6c8870f5920462ce88628feb111421c47d988962b4204fc075013d1d7e02a87e68343068436146ed83e219140e342cd859a06021d1c3a3132e0e9a330c9230f7a14bc04ac6450129072e0e589208bd3036c40b44f9880e011c19d866085730c9c15c84f887a717ac1e985e88db726b4098876b032a1d545c0874d1626172a363cd0d107e343a350c3e307b11a1e343898a8c9f08d405d86a080630c84018457789261acc05dc75f189901f6491807d008e133c05d429d80220c9a13dc92d053a09ea2afc50f124e07e407e803b02c112ae2f585770955081636d86d50d8d07a60f48205095511e623c855f164e129a2ddc92f0a1a1bb2251cced192623d41d7893119fe323c41c894d149e343468786250946) (ReplayFast.packedGroup 6 0x1aac0d384c904720474036836703b22c0c0788a1280db003c125800f030e24840d3852f0c8a076402488cb0d56132c2ce811d00da0adc4d0892f0a1a28ac0de85d1019e248401a832d16060adc482818d039601843b68543059e0ae448a40cf849a28b43408b65019e1dba125c185125508e6490832d006a23e40c3828b03b206f40b080ff01fa03cc495864502fa05940b98061069a0014182854f125d01b615b8921065a00d40c38549125e076451584a109662c0c47f80ad01561a1418a89f300da019c1ee8a0d15f9069e11c837312461aac490832d006a23e40078049159a0adc125800f009204740d3424b851606f40dc8161094203cc07c84cf0a86082425b4243895a033431642398d5623e42278921065a00d400782391246003c024811d034508e60de81b90d6e21841ee8b03104e21d407c89f30975069e49181a3959a2484196818f031a1e5c071891913e6083415c40f180ce092a071c1bd115a1742028c0e3001e0144495818481c724b40718865125d038e49686a310ea03c40bf86670f42103202cc2430539009e08c802680a324841908059099224bc0bd82df0b7201445a44059889e038c0d181a7047224bc2d08058834323e431b88730e1d038e0078921124600d445d818706421124497817b01c60d3a0cac8bb18b20654133844882070794407400f801e2492028ca19069100b65938286801f2484007892d005a01440818049125e0b7c1b681a10fb90656269801b0329068617a8920832b3164406826909ea17dc1e241039242248c3a68924810f1b2c3698b0a80b324bc38988f9098e1aac21d865f0d0a0cbc35b896d0dbe2224439864d11b10146492892100a21d344914051925e1ef4016871306fe14bc490800f125a00d447c86ab099610ec16f865f06421b342278a9d0d0a15e44088a9903b21e743d1896d104e03fc028892b063a18841e24045896e083413b402d810e0adc02c81ab008a2484007892d065a249401a8887005a2da43418102812b025449140b5992a23d4166408780b206ac0228921001e24b42648923125e1aac10f8b5680b32494490888f00b100b649686dd06260914016828880b3248415d892f1242003c4968045034224ac2d280b50c8a021c15b8058810f34742f38611164e2cbc586860f0b0e119456f882d10162ddc6568c7904e630c40438b6119da2dac58a8b81094e0654409866f1662170461c857711d20ebc1568c45021e31341b48b071a9231f464a8839149e28941748a3f1942322464742bb8e9a248a105c92d006a0cb410c81b513062b020a1c92b11aa14dc2d288f90fae248401a80b50f7a1a34419834f000a19d4233882707c60fc424d8142834323e402280490342248c15d820b0b661c3449742bb925e24840d08923001e24b402287d7065a01243f286ab0f72087c29d82bb080212aa15dc3e7023a0f3415b892b11aa169401a85e905aa112421a834f07fa001415d420b83f203f4105839b02c10aee59a88b4843f0adc2d441a18342114c49041a1801e24b40228921010e1f5c49580b50a6e20cc497892b0c8a169449080350f7a2354334821f000a19d441484670d72209c0cc81438baa28ac1508818808b249449080450e9a248a022c4c9124a2484022874d1245028e4eb89f2808b003c4908087008a24ba043c92f125a112c1ab832d13421f2c49585a50c8a143404388fb0d1a0d3c33885130eba0aec32a82e0808b249449084530bce0b945938b2f0c222c343078b15094e2be43e9800f125a050c2278d1d124200d415b8cad188a33b463c8273186224ac5bb880b170206541018aa10b8201144798d4916c212f415f83710ece076425c4045925601144e98143056e17a4265800f125a2484051835106da07642a18226814731e449585e705ca2c9c5978611161a183c58a84a715f21f4c007892d04e630c45bb8b8104061704622880b032a2a840a1844f1a3a32b467680491a922d8425e88cb057d01460f683dd10c101164908453162a24ac40585e705ca2c9c5978611161a183c2c38b77001e24b40a1844f1a3a248415b8cad188a33b41968c7904e630c42538af9170206541018aa10b8201144798d4916c212f40d2868b15fa1b4c6448c5b00a1011663c892b152a179c1728b27165e1844586860f0b0e2484007892d04e630c45bb84a715f22e0410185c1188a202c0ca8aa10b4a050c2278d1d056e17a465684cb065a028c293853f0a8a1a2c3428abb154a2d844358863102201142c686d30c2a30e4388874318b621f463e882d0de60d446a440a398f224ac2f382e5164e2cbc3088b0d0c1e161c007892d04e630c410185c1188a202c0ca8aa10a1a19142d28143089e347415b85e9195a33b467f80491196028c47d868d0bd627bc416834f15be124c47483af03421f7c2e48632897b24ac32285a510162ddc23188fb0d1a322456f8050889f10042554143925e0124492800f0286209c25e8921125a249401a892b0b4a1914286865b08ce0014182845d11960afa0a1c921098a003c49685a50cb6113c35588f9099601240a1881110d6232c51586df01460932262c453125512f64928453124112ae1b386a0889f143432285a5124200d41b383e3057e119c3b0845c85cb24bc007892d05ca113a24dc199121111f636e86e510d5119e492892102fa07640a5891500e6))) (q (ReplayFast.packedGroup 6 0x86024800f00a2021c497802118f2023c26480cf125a30bc3e886110bce2c9c5978b0d0c1e161c3aa8921055a311455084930bde229c2b6866f0b820adc6568cff1a3a0e146a480f119da06f408b85d102e60ddc40b8b07189a020461c40f1925619144968699134213240c38357089617c448281a900e206f41ee40cf9242014415b81cd001d02ae479873c81333434687847f13de20fc2ad408f801e06144908051063e0adc185800f0f6e023c49687d1004231e4617892100a2248c1568c45001e2a542f3857b154e1dac30785870eaa2a8424985ef114e15b433785c11912324c47a892b10162ddc4d68087195a184468e83851a922d845938b150102163461c85250e221d0c63f883903022d12047c92100a20adc0e6800e80870fd41984021801e061445d892f010e003c0c3892b015624b443a86990cce023c26582df06fe15e43f185b914fa1c8c40e865701fe0ed404c88a1008600842d3408f80a2248449188bf011d0266495850f0dca0ea42318296811f24840078051125e24ac055892319121dc449687d1152a179c2f78b77101622bc617857b154e1dac30787f30ada1d5433782ad188a2a8411a88e116d221d434c866701320adc68e82411a9232b467f861100922d840478b6b17022cc461c8c4d160e1ac46498ca5149e12a40de81b9022e2a441bb819b144a33b41ab8389157e1fe42e840ab925e014400789210092033c16f836d01560732067c051124200ac49140ab858613644f98932811f2d844908b77152a204c5938594810f003c0bb800f0822179c3078611162a2c9c2538af90fa61d54040859d015624bc16f8c79019e30bc2bb8c39125a1f442f788a700961a242e08051056e132408e8199195a33fc02480871a92023c0cf8975033a17c43f7816b04a633b462281731a3a31341bb8842811f003c20885e70c1e184458a8b27094e2be43e9875501021674055892f05be31e40678c2f0aee17bc453804b0d121704028892d1872322464988f50332021c6a486450fa21a6443a82b71342132408e89b3195a061c024817f1a3a0d9c42e8855011e31140388c4d08c6113458385f101e231f46768ca5191e0ebc5278d49125a33fc0c3807108c611342f88ced144a341448980f1194228fc6798d031a2e21b46888377037a05ba0bfc92d0fa20adc2648cad124205fc63e8b07189a0ab4622417f992623d441c84a3191e0eec1ab844b19422414346882c82ef0614495408f88020d9c32282b70992003c0c382590a720d7418483e107b60a540bb8463011d05de21f83ff0c5a036c07f806d053d05be0b985d081e3326c64e882d0ef203c2038c68d00e103c611f8944819f003c4908051056e0732055c00f0102179c208860f0c222c5459384a715f21f4c2f788a70eaa012c344811d136616740cc805112420124491892f191202ac3e880cf001e01440cc80ab0d3221d44978921124626cc2ce8187117610ec2608667083a13c4078802b124103c604c840d08ae13440fb84510d861b4c36886cf14ca0adc3a087630eca140428d846309c6111c2f88552819f31e415685c1188a18f424980cf00562482067cc2f187231345838c7d019e324c41c88f5010e35246568c8f12420c7c0788ca11936327417580e281e30eec45f8d1c819f061449540ab9242248c015892c810f22ac2a3832480a3003c0288185125501b62fb84a480a3003c47c808700da061c0be892d0d46012426589a1019e021c265806d125a003c47c852f030e191435188750b3a01442878407080226ec58f82f90f821f84283892f062e0adc56b85f508ba10fc06d861710f901462ce8051010e2684265806d125a003c0c3817d009225c405581bd001d02ae0b085d101fe05dc055892e819f0a2c0de85c702c2174407f817714fa014449780ab8c8a14bc351887511f211dc2a787a50f3e1b642fa822f0c4220ec4ef4051810e132c264806d125a2484028831f001e23e40be86a3009215240678401125a143c17c8187124214bc0ec87c101e2061c05580a100ea13fc49740f18ba205bc49740cf92420c7c0c3864503b224b4351887512e2033c0b0873501fe16642fb85f5060a07fc00280370dfe22d2067c921063e02ac0508879125e01d401b8a2b09fe123c24f4087801e021c0c2892a811b248c49088a30e31021e036892d0d4623e40678087032e14c40098882810f033c00788f9037206f4036892d0d460a2c4918051124201240b080f301f20adc18f8a910e32021c08d83670ba202340a280f10ebe1c02043c00f1246248418f80cf11f206e454881bd00da24b4351828b009205840798719125e001407e80ff034e01b4496887511f21adc1b98b2911122204043800f030e01440e881b90d4605dc0b7888302fe131c36086c3060a1e943cf8801100a1fec49f85d70b36230c0f4834e834f07042e8408d92420c7c581808d0fce27320b7c921063e0adc15e807501e213ca067c06d125a1a8c43a81990b3a033c2988a6f0d0a197404c845709a207dc22886bf0d861dec3678390819f04742ce8199124601b4496805111f2003c0c38921009224bc515831f056e0fb4247834b06a60af403a80cf03b22482067c4f30052246406740f19242028406180c102ea05bc0a288ad0eee0cc412140cf8f2e038c11080c7019a1064316406d92420cb401a800f0092) (q (ReplayFast.packedGroup 6 0x20bc598407b925e020c6a48b151406183c2c385ef114e1f446228cad18f23474644807b0056249203dcc2f0ada23742e0807b01021d5461c81770d92048203dc74d124901de497808308960adc49580a302be020463c8b151406104430785870eaa05dc2f788a700961a242e08c89192623d42c08d490b4a32b44928d1d044e00cc6178c390d9231f441c8c8f149e12a41418a3f194206040498c8908962c5450185ef0822183c45382b718f234746a4815f006602043aa8c2f00961a240bb8c390b82324c36488f518fa20e46478a4f09520a0c51f8ca1193632744f182eb00ee04d4001836b0cda22d4089807b074604640488229045a098a049c0931245060631a86370879028e1c283250b3a167c2a34077993a326c43e862680872494447808305ee143c4408889164e24bc15b85e9010231e42088b151406183c2c3875502ee17bc453804b0d12170402182b70bd202044558d49116e2c5465687d51912324c47a80770066089a03bc92f01062494495818718f2184468e8c2f18721b2463e8839191e293c2548283147e06046508525087a17cc31f845d0a1a248c55389ad152a05fa021cced1256061c4558d49116e22c406d869910ea32b418f89251a3a0c3c113827503d20adc18f833f191204843648c39185e00d4021826b04de09b4051805f00c60b6c08a82bb05c601da0f4c9230c8a003c26b825b0a56156c217823e832f31e40bb8cff02422c1c0cb812706ee07a212dc9230a1a096a051c26d014508fe28b85b9047e1e1430642bf985e31145978b0d0c1e021c3f9804b04a62a843378c93046a2bca15dc11501f2281a155c2750f722da2151c7c50fc616e41a786650ce2207416b828f13921ba214fc5a5093a176c33886950ddd090e4968c2f04850a7615b88510ecd05160a28a0e8107020c4478924839307bc0e4429783e2008a147c7c50ddd020e041848084c324b434d851709c6098208dc54f08ba03fc5174083810624941aa892f1256003c26b4083851e24941b3808302360adc200885b139a0074314428f84be06bc4924125925623542328124837f06fc1474295925a24ac491850d0f8a23ec2fe8517051f075c4d8428b924624ac26b85270f8a143412d86450b4a23ec2fe85170dde075c2b2867715d202841b6806f131d048663c8c7d0516323c090881a8517324c47a83af18f233fc63e88171072323c4628a4f13c62c620adc15b07ed0a2649585a5113d059e2cf816684ff1a8c29985310c5e220a0d8c0810e99059e515848f069505960b3816501fe07c44f041899256230c534416b808e24ac0fc816b125603f426a416b933224ac0e480fd08b6101c08a818903610536503816b0a1e05320e4c91910620c9a0d6c18119422b9c0cc812681cb248c29783968013191c004409786ca24c2049cc7919fe352463e8817192a20e467688f5149e2d0c4958645125e14342d285f11912118c22e8c8f0d1a17ec650811306d501560c6835a809b24940268033849224941f8821906360adc492844b06ae2adc3ac885900aa27cc55580e500660e52029c92b16ee202c35a40239256116c07e891f035a025c011891900a6024a026c2b707e2112c10c835713ca01320b1c1631245008667789311a9231fc64a8ca5149e28940e48cf3147e008465042778fa23114550823519fe24c42c08cef1a9230e436480bb102e1dc464481c284d30adc3ec42678c8a1222130c4bf0d8501de492834d122a01da12cc47f01331b1c217809884a730bc4968c450fa20a3a125c923135a2a9c2ca85ec848730e4364414391ce050a11cc3e1066108ce0df855884430aac41a421391f21712107c4970bd902ee34b80bb0d61007600e801b002a0c0449041ff8546017a0fbc4f9116907a634481770b8215720e5c17719260ee20e4c6eb090e2a0a0d3c249034d06ae49883f1079a08ca081c3bf118a040c28c4177988a18f40bb41a7806a0fc41078aca83471214448419f84a21a640da415383b200d40a9419d92420c8410684b6833724941f88acd043209243ff89d7160100ce019866c8333048409a8ade832f005400b868682ff24ac5bb880b019d05de2498a570aed05ce5bb8b811256202c5988b61102505be171821281e324ac2aa88cd02a90256495880b16ee2be45c08b3116c2204a047c1ab0d8900866448c8e801f249400781850041009e52e8a89122a01cc17682dc8043008404782ad1241008649580f10c8a0084013892d10ea023c3eb800f030e2484297816f06ba09642b187db125e1ef446a80950cd105be013892d11f2050c078892b004214bc3eb86a30c8a21d429b827f093621fc442892f0a1a11dc3cf895082871e941af40f181e2248c04787f7124103c6013892d13820082067cb610b19009e490808f055a24840478021004e087c495892f0cc2050a013c08f001e24844918027031a19e2047c00f030a00844908049011e033c490808f056e073400740cf925a270408d869913820c7c15b892b110e1f5c5b4830b125e09d41e5867f11aa14ec0e484350921023e495802111f2023c010800f0092033c2648143125d033e49187d7089e0f9c08e81a2811f24b427b8199125e1aac29b88870fae1ee433f88d516ae1a7c0e48491143e0c5a043c60f0fe61d52028c23f09d100860078185001e0144490804914ca0084130825f0f2d) (ReplayFast.packedGroup 6 0x249402681ef01060c7c004808d0132029c49580db11f2101c15b8245008a07b401140b5925a21d403d886308fa142408e82970a99029e04188f90a5e249449784d703b205f423e800f104e21d4183883c8133002404188f9011a24bc3de8925009a07bc18f816b014e0764496887500f611f427f80750131023600480b50fc61f8450f8925009a248c497837302c6274c0f7816b0b4a011c20388f9056e0c7c053892d02321584046822301c6167c20e8a2b06a6142c27683ed00ea276406680c701f218b420b818281c7248c08c8083125e249447c85a5014e24b40a186ab008e07bc18f81d1165207640f988810daa222405986730c9201fc07f80e28233045c49240e3831224fc3cf82050d82086c01b87af096d029e00e81ef006a029c08a81d90e0d02d64978083124a01340f7892302d6169400e8047080e002415b831f0f7202d408b8924816b1584053892d05ee01ec37083530a621cac28584ed1232023403a8223019a05b431640a7880e09140ff81f6809b2494447804c81331434322852f0e71011601a831f157a045435b81d900890136026892b01060024492852f03b224bc28686450b4a1ee418f8485001e135c4ce87390e9a029c250807500de06344968037005213fc193807b00021f8c24f404d9246002404188f9124a029c496827f125e020c49280091246029c63c8aa70c8618445938b2f161a183c2c38a950b2a2be4029846b16ee24ac40588af0096025434485c102ee00740ec8a91077e26b42d2865b1a9233fc68e80b518f22a9c32189250c22002404188f9164e2cbc586860f0b0e2a542ca8af900a611ac5bb892b101622bc025892f090a248c3a680950d1217040bb81d91522003c0de8117135a169432d8d490d560c7c68e83890faa322422c8c9311ea2c54026804302fe200c61d86c918fa323c049852503960f2409387370df6026205acced162a05fc61d8a0b0a4a31f405a40a7890a1d340c6818f03b2045c15b831f006a2b3417e819d13e624644c082b9014e038a04cc50f0389024e1c481d9022e0adc01a83f10f9a052a026c6ab0f7223e415b831f0896024c1c482b7063e1d6403a82bd00f60132049c92d10ea01ec35b872b057a04743cd8075018e02841c182fa809b010c23d804c80f71aac47c88751022059c35b40098012121415640779256143432285a50f8a135c3d388fd0f86254c423834d000a0c1408d4009924a0024447892a80132494447807b00121f7c5bb8b15140601dc492807b125a00aa03bcaa5078e183c5b0858716d6014c242807680f72494447848500121f8c3f0892f0126297c0be809908220c7c15b830f00121f7c1b98925067e0c6405780b100f61744676817102ea0e2455f893c8133003c26b409398f21f44622880b0106024c593846b16ee22bc04c8c2f154e190c4928611165e2c3430785870ada23742e08923191226b449780090fbe35246568d1d152a1b6c2ca8253192623d40ec8a91012a2d8461c86c918fa20e464783bb096206b204cc485124a00d434c80090fc61f843ef892f056e0c7c11381eb013233b408c8a5f0c8a04840ec817d034a17a40af841108be052c22c807b01d22a2411587a701aa13cc31c85d282332494015892281331f7c0194093924a04d459385a5063e24bc15b848d061e09d4049800910ae213c47788e50fc61f841b98149124a223c49781190c8a024c18f82b7091a0c3c13a800910ae213c2c987e30fc2297c23585a5101623bc47287df1a920dcc67f8b7700e222bc23189430faa33b4090892f0a1a19143e8831f01060adc1878275195a31e449286111a3a003c2f3851f038a15643a786f90132322464e82be829324b43e5814914be19142868121034a250c22e868d12c617e42f986bb0ce20c1426482330389052649689250056248a09ac88f1255048615b81cc823324944478aa70c8624943088b2f161a183c23588a7091a248c64480930fa2169418f892f01060adc18782750012215c42788ef11ca1f7c6a48cad18f233fc68e800f038a0a6437c86f70dfa1bec02f8377024e00ac311874d0c3a0a2415f8ced100e200c11d40db86de20c2004c009090a0ab2055c027151205ba049c48d055900262428008808724b415b81b507e221443e6824913e62aac17f4009924a223c021892d162a280c4978083056e0c7c492861112562ddc2d2830f044e09d4124824f01260024021892d00562492004c923154a191428683c70c1e161c593828715f2014c03b8325119a0024398872f0bd6003c20e85f90be6096c0558b490ad2184a03bcc31125a01346768273162a0f1c497808316c22dac5c08d49101632b449286111a3a2c9c1438091191201da051c249056e112c42887cd1556066a03bcc790cde17046228c39189a01da049c2b701b622ac21b407798f205dc090819703322c1a021c925111e010c58a8a030bde020c17b84110c1e229c59388891102143c3e88c45195a24bc63c89250c2234744958b770b0e202c0518d4900ee33b403d8aa5050e2be40298b81009623742e0809301060bdc2088925125e010c49580a30a1e2204444807719da01ec491850d0c8a0c7c15b830f04ea089c2d28875006a09bc08c81e50c72117c25980e90bae0aa42104119863e249408b81d91116052403a8a6a812730bc129809118721b2464481208123)))) (q (q (ReplayFast.packedGroup 6 0x1f44622844b18f232b46778923154e06dc4d68319067e225436d804d03c632240518b810096094c31e8393185e080c6498235187223d436483af18fa243441c8c8f149e28946828d150b7e15d420f85970afa04cc6798a3f1942326c64e82c905de028405f83f907d21542019c5ef0c1e229c498844b056e32b40af80330102021c617804b0cde09da033c09713e500e601c88f3091a0024498844b056e0ab45328067007223cc246800912620adc18f892f0d320d5c13488a9061e09d429d86230249019e49687b113e6093c576836300ce10fc1cc838c807323cc24680091262112c15b835702be249401c892d01120fc42574039891a0ab42468009126223cc1ab82690faa118c49788a900721a34492892b0c8a143422e85fb02260dac00c80cb12c606a44058b77152a179c2f788af056e112c0af8023185e1844644858119fe35244d9831f18f232b4677869900062a940988b0d0c1e09f4043856d04a619bc64985c115e634744298ad70515000e49787c5125619144b1868d063e2da40588719000601c41ee8516804724c41ab82b700461d5a01cc48d11e62a544918aa7162a0024498835704d22ddc23c89ad0b962e0415b8a030c1e09f4495880b0bde22bc225815f010e012c1568c4514ca32b449787d111ba008c61781b9038207cc0e9818d16c2263c1078d1d166209da011c93108960864137838b05390026492888f0011003e148891a801300244958537124a008c00780390d461e3452981d9125a277401a84b28073003c12882b7139d003e0118485001224bc041800f125616942868645043a023415b831f124a0ab41f9852f01ca0fec01c408d89ca1f5c44387c515fa21cc04e402380460adc12886ab139d008e4928923010600244978023008e121401c4023890a008a01cc2b7063e24ac29b85a50fae0ab405c821f11f2139c496887f0a1e221410982850286167c50f841d145611043d98752804724bc004867f110e003c15586e6801312140118039125a24bc0048865011a2992011c923090a008c3ed808d811a00e4496892f0012219401184850559023624289230046095449281ef10b501ee11e84070e0603cc2e64039924a223c4958039124a01ec29781d90c8a24bc28687bd05fa2674242800e80f712140118245125e002449580390c8a003c4c88321124a07bc18681df09b60cf413a871b06da297c12d84030b4a00d445d81d916962d2201cc023124612141228321124a07bc05c82c110b5008e492888f00460024497808308762494495803906fe191428687c5083a07640468009125e020c21d8023125600e403d85a50c8a0c8449281d9006a0c7417e87c50a1a22ec04a812b0af21f8c54c85d70bc20dd4210409588760dfc20e87c50a1a19142d288bb133a096c2958a5f0ad21a142bc83c30d6e175c31b886f0c41023649688750d32218c44187e30a56132c24f899d006e128203dc645124a076417e892f0f8a143406280ad090a003c2ac852f14be0db43534039925e00243b88039125a1f446228a950bce17bc5bb892b101622bc49286110af62c34307872d185e15b446e808300462c9c2ca8af900a62a8411a8b8116c2204c5988c390d9202ec474807b195a248c4d68aa70482352468e8c8919260ef463f8781162a163201cc48501060024497892b087600e44958925125e020c004802300f600ac4914039811a16841978083125e0024495808d0b421c4c32f89251246003c5668321004600e434286b7104e045c0ec885b049220f201cc88111121684389865f0f7206842d288bb022214cc2b9840903a207643ce84dd0c9a00e40ee88c3117a175c3fe88090d6d0236492802b124501ee21d809f0b421f8c03d4023924a008c447892a808b352467f8c8919262bcc3ea8cec804724944478023001224bc3e2850d0c8a0dfc246800f010626cc21d88bb124a2a34046892d10ea026418f848d11f20adc1878a8d0f8a143432285a511de23944d9843b117602b405780b1014201d416985af111a001c2ac804502c20bdc07f888100da062404a4099872e099412d86190af206fc0ad82a2812b10bc28b408d891a24bc546831f0f8a0dfc00788ef11ca26cc21d8925011a249447c802a811b0e5c132825b0b5e18642bc8075053e1594050404d8c220252011c631091a248c49785a5001e26cc00480450f962a542f389250c2215ec586860f164e165457c87d30bde229c029804b091a020c47c8923191200744978a65151a0c7c2d28cad11e635244d98c4500121dc445d8cff1a3a008c28782f710ce24b461889a902e619bc5508c39000e08640ca8103046a10b46768786804724bc00484990106248c24682ab151a169400788f911ca26cc45d892500460014015861d125a21f440788750cce1a441a785ff04c21ea40ee87be80472494491801d0045011624c848d05562a3418f88bb0d0a213c1ea81c5053200dc0d98449069e0d2440780c50e39008e08b862880132494053802306e60024046852f009a101c18f8925125e191428681d902fa187c2b08099124a14bc0be8645125e143430f81d9008902662118953108e026403b40a7911e24aa04cc957069901160f9848503a619cc0c14023924a008c2d2888f1255008e004808311f21aac046852f125e1ef40268407124a07bc15b831f0132029c49580db016a) (q (ReplayFast.packedGroup 6 0xe2415b80430346000c3558015125e1ef40048931125616943228a450065013603980650141007e0018015063e14bc4928009126224bc0be81a303b201da00dc0091262112c00d896b0a1e000c3558015063e23e44928019125e1ef438c81ab0aa2007c4568379125a209c04185930b3a167c1798a2b09fa1a9433b81f3012d006e18f89250012005e00f801b002d00560048931002a0d5a00dc01b09f5007e498855112ce04ec09e85570f9e19b403782811555005e3f4801f116900564928009003224c40728015002e0132072c923124a002400c893108960c7c456871901ce0ecc08b81d90502253c0148122817b028c05e40e3813a0562067c3a701e6033a06ec07305e2163a067c34d05d62872066c0a31a2a02f605e8158818f28c404e40b7816e255205ec5bf013902e66508340816f289448740b5992a329a058cc9311d502be2f788ae815b229445740a78bde229a051cd49112d027e6a4889a813b352444c409980ea13b204bc1690299025632c834a81230d840b2408d822e054a045c5ab0cb5021e23d846e80db01b4495408387be1442034c4710471004609b817a801b00340084067854a05da02bc4790b950156622892d0fa230bc2f7892b10162ddc457842911ba183c2e08587162e094c02a402f924a07bc017805703b2140a02bc31f022a076425b404d83b218ea015c31f033e078c03886f080470acc34740038006223c492402180ba3472001c0210006008c55c892a80071214156802b125a24bc0108023001224c4026802b125a1a6449780210f8a002449889251256143432285a50046118c0d4845d0d1a296c1ba80330bf217ec34083050a1e222444086df02260e8c1d88003009501363ea86990f8a24ac28686450b4a0dfc02b80f10b3e14ac26589a2809724b434c87c51256143414a899f092900ae242892b004624bc010837f0c8a14343e2802b0096015c4928321009a1f14495850d0c8a1694231845d06ea10845a4404d80121f54498404b8b3e14ac3578192805700ac49240218042248c496802b124900860108009034624c2010c923124a00840f7833b03e6045c0ec8b508043121449280211246002449885a704be06ba010cb77154e190c2f7892b101622bc0338c2f162a0f1c30785870ada1f4462288dd124a1844011892f009616d44918771195a00246778d1d152a06dc36d804d154230e411a86c9017623a41d78cad00421494495880b16ee248c4d68aa7164e033a025c4851246002449889250096169c12f81ae8097249449180690582012c0f7885a80d32494491804b067607bc184825510b5012e033804b004632b45b08c8916ee2a9c32185ef1256202c4578c2f162a0f1c30785870ada1f4462288dd1a3a249430880091262160467f8923135a24bc3b88cef16d6014c0d88aa1187208d436488e101760ebc649890d194a293c5128d051a2a16fc2ba841f0b2e15f40998cf3147e32846478c7f0a4a2a54593858c80cf248c015892480bb0f7c3f3870080ab35246568c890385012e47788e5091a24ac2d28023125e0c7c15b82ad16d2296413a804b11aa19fc02a404b891a0ab43e88c45056e0024498844b11e62ddc55386430bde24ac40588af195a24bc0af8b27165e1dac30780870b0e012c46e818f039a06345b08c2f131e2dac68e8b8104ee2cc454a824a80ab14ec52d89b701f6049437b86f909c6178c305863f07de20dc2454023801224c415b8023125a1ec44928931125a086422581b507e2019a011c3870045010606e8a1c8073248c05e8073016e01744f84023925e008c44386990072249444787c5011624ac2d288d504cd00e6004893106ae008c443803908960adc18f8923124a0e2400c808301ee116c034898f0082208c2c8847b00a9020e4918485125e008c49585a5124a00244988357110e1a6401c844b063e2da4155853d0a76012437e812500be07c42a8839f0e3e1f52011c485004501e649880f700320e241ab844b063e248c034804100a901c634083a4808322b40fc811d0ba2010401d871880ab248c034893101ee00641ab844b00821c64199855f00be2a44288802501c207841d640419262039c02083b305020c9a019c59300e1008e011892b111e2492011c00912620d5c454892500321a6422582b7063e24bc48280230b4e01e4188844f07ae1e5401989230c8a1a344b1808310aa0152041c9230c8a258c346850d063e0adc18883df0d320a2c0ec84c915ae013c1a7884b0dbe00dc163875c8047008c447892480ab164c3f5403392620f7c18f801d099e0c8c11887e6804734742f385ef162a11e430788a7001224c41ab844b125e0adc482880b1152249400c86110fa21a64622803916ee161c019859d0b3e2c9c2538af91702014c02588dd0046151c04186450f8a14342f285eb0bf6044c001808d0cee1d6a019c5e7162a11e430785871a3a00244988357089624bc15b89051152249400c869900720c7c5328033010619140ec850d0bca17ac2fd811300aa000c30d863b108e1e9a02ac1d9003224c41ab844b056e0c7c096811700aa1adc281882710f6013c108841b16390236497850d0c8a167c2ce854714be1472011c93108960adc656815f0122008c044cc2f04ed020e18f82b7061e299454a85e7162a11e4307858716ee17bc453880b12620e242c0835719fe) (ReplayFast.packedGroup 6 0x7c40fa802f030e06340c78093006227cc011893101161a1401b892503b600d41968875104e09e4052837b01c2009a01bc0370ca601240ab8247092a291c4da87990942159c06a856907d603a44b6886b0686079c4448347068a0e0407680d9127e03ac45b82a901ad00de0fa892503b600d40ec8117065a128408080ab148e0fac25687f503cd00c627984fe805f1f1429684cb048d00ae0018485056e07342ee81d91249009600182011249008e19089f30629007634b801d0175007e11a864f003b1f445214017995a0734044892c800f00145208ced164a160400340158b02031a009c003124608044924005991224bc67f8c8f016a293c5598911000a02f2004ccff03162acc48880a302b202742df8d151a2e343468786251a060f04679836b0171001e48680cc800b33fc68a8d171a1a343c3128d0307821aca001c015000624bc4928005001224c41ab88f9002604bc31583d912590016492888f002a000c497801710ca24b419087bd0a5e0024498892b0b4a1914286817d124a07641f8803515860bf441e804f133a0c1c18189f3000a085402484c91606001c1ab830512860f4a00bc923002e0074492401b99de24c467f8581016d005e00b888f1249005e4918925002e006c0048931003e24b401883f1048a09ec046834c803f24bc49588d5002a000c2d085a5124623e435184c3083a109443b8871003e1ecc3dd878905ce07cc0e880b31172193449f807f0d26230440f882110c1007e00186a311f20054497892b0b42130c20e842510e221dc46a89230e262bac29981050a1e22140f98003002a1e84491833b008e24ac2d2892f016610ac03f80c507a617cc1948a7305cd006e497892b11aa000c47c80150e261ee4355867f0fda2d5c25a801b125a0ff44978003002a006c4968035001224c40d38acd06422524183885a8037130c0a04017924a248c004893106ae005c0fc80fd08b6006c20380db01ea255c384807d155600fa00dc0091262000c49787b9002e0d5c491845b01fa249400d805f0abe00940118337067e00aa00dc003001224c4492801706ae23e433684cd080a01e200bc923001224c449283571256169400b81f31246101c043833b008e0e2449580b3085601fc05f80c1018601ec2318455095a0f4c52e83e90bf60a9c04d4017925e00543b88017125a1f445538643162a0f1c3078587014e30bc2b68923135a000c54a805700a619bc6228aa1046a2ddc5c0892b1016249430885a111f218ac2998b270d5a2cc461c8c4d0d921ac44748a4b001224c42c08cff1a3a33bc0bf852518fe22cc3e3890d0146107c04e85bf1a2a2acc34e8c89191d005e0048931124624941f88357002e00ec3368ab0802f248c4928017001224c4491892506ae00bc4988405003e112c00d402f83e600244988389125616941ab8087003e006c221802e802f07cc0048931034e248c5668016805f0024498866d064200d41f8816101e60d3401b81e50c7220ac0178744806f00d449883f10cda0d3419a8215071e01d418e813f027100be52e8220803f0c84498838900be241c15882af04e207844c9401b92620fc428a4017822e12142b54015802a00244988356802b24944478017002a2494004893106b90056001892b00721914497852f002e143430f801511aa16942f5868d0152249400489310416112c15b801b006e2494004893108960adc00d801d000600e4297892b02fa005449780091262112c00f8925002e082c3518915069a0104395802e806f08bc01b831f009900de00a892f0cea249400188f903b205f400f86a30a1a1ef446a8009126224541a68091129e039c2878035006e053c23082c70d4a1cac40c4039801224c4492801706ba00e2020c8f912621c5441384250b3e18140204043880e158201cc009124a24c422582b700360054491892f1256005c19d800304161a8c01c8117124900e601c85330a6228d402084cf0b6d010647c892512621c54413886b1022143c04a808511bd00e60048931056e005c491833b00722494225801b122a01040018925001224c400b820b0d4623e400a8715104e1094001892f0b3a167c5158925001224c400b820b0d46112c00a802f0c0a025410d83b3072501060ec8606805f249400489310e2a0fa407382b7071207bc18f844b008e005449788d50b4a000c1a982bd0a16026420a809113e2028416c832708161d141be80ef0219006e49882170081005e0048931002e068c00a892f021e000c49585a50a1a23543c58474802f0054497867f00061aac3dc88870de21eb402488f9124a00244988923002e1ca4464871f076e006426783cf03f2006a00bc0091262112c4918015124a0c7c15b811703b210e4281839d002d006e0048931124a0e2449585a5002a24bc0f881fb024a010a00ac00912620d5c49280091262006c15a8015005e07bc15a8407056e03d422d80f7123e1c2403581c8802b000c00a80091262006c49780650e520c7c2d9840712562334322850d003e0adc2f2824d02f21a0406e853480cb24940048931003600ce0f784850e49007e4928009126207640be85028037006c00f892503b22a4200fc92f0006249418f801f125600240d18930803f108c0ec89528037006c00489250f2a100418f89250012006438c801e8037006c00f84050a1e249400489310896))) (q (ReplayFast.packedGroup 6 0x2e8c5bb80af0852237400f80b116c2063c0c68977030e07d408b898503b233fc15b8b15002a1b5c2928751031612a400c8d1d08020d9c02e85bd0b6224c4676831507ca022c559800b12222414222866b01be040464d8a850fe202e41df80168033062c15b8013063e000c4bb8187025207b449581d9022e080449787c5003207b4495892d0d3224bc04588750012002c67684630fa90066498801900360d5c281804d069a109c3b4866d01e601c200bccf31a2a340c4bc8036802b2ddc0168812801724bc0f6892b0a1a07c449687c5005628b42b785fd03ae1e0c3604005800624941008aa50c86045c3088cff002224b434c87d1185e3114644892f00262e8c65684850ae21ed44478b61030e06340c7892b16ee103c40580a70e5a10a458b88dd154208d458a8081048600740588005058a00940fe8a4f09522c9c14388130dae149463f8c8f14822c9448880350aaa002c4c78d1c80171214656892f002a005a002c011125a1f446228c2f00062e8c4928201154a190c5b0840f014e10a446e888f1256202c5bb872d162e121408b87b5031e06342b881f10c22008449789250006223c4958011125a1a6424281170f6a15c40f88081048631146178ba310162ddc1008aa50c862d84207872d162e2a8400e8c890fa2029c21488dd046a02c40028187195a001c3548029056e002a010c931004200e201accad19fe31e44c787511a3a073a002c18f031a061c2428cad18f2263c15b8c7d1a3a002c1ab893119da0ebc002402186ae0082011c44d0bad001e008892d0d3224bc00987c50006121c01189250402045c094854b03e224ac28680070b261bec0eb88491361001e49780110046001c49687a10e26121c0018925022e152c09481f1002600bc3da81870b5a00ec498892b11e200d423187d4807724b434c88bb10ea199c4cd86850bbe01443824023890e000c01d84870006008c49281170f6900ee49581ed030a071c08b89248047001c3c88003124a08040ec8117000e24bc00987c50046322463c801100062e8c5b08185124a08045528643081e161c58b8253000e23b447188f1162a02041218c7d191e02d401d402392620d5c22580228077322463c8c45125a1f4461780031746202c5b0818516ee02b421488dd0b8208045528643081e161c58b82530162076408b8611030e24bc009850d090e33fc3e28799056e0c7c2b8898509d607d447e803506562c9c2318259050e17c44098ced0dae1f1c292890d0ea200240c58d1d156610041b385bd1a2a008c2d88315006e11142e1866b1a22037c6818c9b017233ca01ac92f0a1a160c59c40318c862c9c3b94023830a061c497850d090e1e6415b84eb120a28b2003c023126200ec011893106ae001c0018487002600d40188c45002224b43e88c2f00062e8c4058b61090e00d42a58b77015a10a446e802312620d5c0038cad125e004c0c6818f124a184410081d900ba2a942758d1d0c86103c2c38b1700721c5c13b83d1164e1dca018c6ed006100ee0d1892a8073061c4988357195a1a64497800b086609dc1e88b270ee500de04f80e2806b045c4924023890e00d40018487004600dc01180070006121c008892d0d32004c0c380390aaa10cc218800b124a076427540398006061c00884870046152c003892f002624940ec84eb007222ec49686990e761cfc4cd8339111a1b6437a86f90dee17f41a485d91186234c1464039800e004449687d1188a30bc0018ba310162d8424380230a962ddc056842911ba004c4928201154a190c2078587162e2a8411a81d909d6061c656869900520adc00540378f6a249201ac92b030a114c4924029988a004461780031746152c5b08201154a190c2078587162e2a840ec818f125a199c43a88bb125e1dc41b9899706ce246468e8029063e02040a8806104860efc00e80448047045c4924007804600dc6228011125a1f4461780031746121c011854b1256202c5b08b77015a10a446e892f002631e434c8187031a063c4c78d1d006a000c0c7818d131e34740c38c79188a004449687d1185e2e8c24380230a9624ac4058b6116ee02b421488dd0b820adc6568699191224bc0098925162a020410081d90252280c1218aa509d6103c63e83c70b0e323c3aa8253016202d452784a9000a002c4498025000d00d601c8893006a18441008129154a00943218055164e1dca01cc931090e000c2a5892b056e0d5c0c38013001603442754037890e000c3da8924806b0adc001854b031e06344c78d1d16c22e8c5898a03081e161c58b801708f20f42002c357086233b40024007988a001a012c50d193632743a587490eea280418286d909920a3a011c1171249001e1218006802b33fc4888005014633b400a8158802300443e5892a8023000c0088925022e12143da4011800600dc011892f002611cc008850d004a1f140c3818d031e249408b81d9006a04a4275802f007224c44a7835707e2055c19089f31266180c02784d9041100e645d843b069615e401a832105fa0c7421085d6806f000c4928117056e289a018ca8d056e2adc2aa87210015001e67f8c8900ce07f452784a918fa323c0034023804624ac447892480471214011402b8d7a2802013c8ed1112192a011c92f0026143401586ab004a1f1400182b7124a15c408b81d9006a076c22787b503aa) (q (ReplayFast.packedGroup 5 0xadc0088015125a21d40038003031a00140c7892f030a24ac04586a3002614343de840700320004112836f0016249410081d9025213ac0fa801d0e560024024815d0c3e12541d0852d0f1e1dec4b9846313c208dc441889d04ae01a41ed821b01a6007a004c003125e001c0c68005031e004400c8925025207d4009818512560764045836f044a002c4c2850d080e002444e825d04ae01a41ed866b028e26f40a2809108c624141d582cb0212006a004cd1d0011007e57f84a0803b00440098003030a24ac49281d909d604a4100801906de00141128001002a24b443a80070d4624bc28681870f7a101c00e804902ba187c24a83a10a5214b44b984630b0600ac4f0856f1432148c0eb82370942104c361877f0436095c441401d800a101c0038013125e000c0c2892b0a1a00440c6818f003208941b7892503b204a40fa808b0016261402180091a3a227412e825707b619ac0a389bd028a024448282cf059600f4064834c801331e40018ba3030a2d844928201154a190c2078587162e005461780810aee30e458a892500320dbc63c8005130e0ad40a38ced152a322400181851256202c5b08b77015a2e8c00a8c2f085208045528643081e161c58b866f0b8202c43088007000a0044497808b164e010c065846d02fe1d445058c7d191e02d43e380088037040414d4019800a1e5c0f78924802f24bc1ab844b120a09340bc868101ba19b40674015831a063c02c80048023045c492400b88aa10fc085862c800f0e1c002c92f002224b434c80130f8a001429d8003090a249408b8571111e1ed40f88187024900160018925022e00544988005090616f42d34005800a24bc005871318f23114008892d0fa230bc0018ba3146e1ca400a893106ae112c21c845b1256202c4928201154a190c5bb80af085223742e0801319de1c9c30880070d32322468e8129005e2b940128b2711c22c5420882870c1e09f457c8b17020e094c12181fd18fa1f1c647869d003500560088007125e2494002800b125a21d451b87270e56000c0ec82010d32004c3e284850ae2223c3c9877d0bba07c4017892b048e11dc0c386850a1a13242bc80150afe27ec4e186b70bee23ec2e78367004500560c3819100da270a005c003124a045c00b8011125a000c4928005000e04a40f682011256004c49780270a1a00bc0f886990f8a061c4bb80150f4211cc525803b12621f54231845d02aa15bc00585f9099221c40254017890a1ed200ac003125e00444968925000a001c09481ed1256004c3088201154a00c41e88c45185e202c321860f0fe61d545508243003a31e463e8c89191e02d434c831f0fa2) (ReplayFast.packedGroup 4 0x125224844938485000600040c281ed038e045c49240018002001c0098ab912550006492888f0006249408b8005001e2494496800d12ee0002002c003124a045c0078007001a24c40028003070e1f5c43a89250402004c497811703b224ac28688d5001600440c38977001207c42b84009925e24ac28687bd0011003615b8925111e000c4928117001a003a008c92b12e613ac2c289e0801f12143da400d924a004c003892f000a24ac46a850d063e000c0c78977022e261c0f78747130200341b1800e801b000c0c789770896045c4c381ef0e8e26041b18211028e081c1498063122a0242005c92f0e4e11a2000c00712621f5c1968003000a003449781d9023e24ac46a80130a1a045c10083870f7a1ed427587ab030e2784000820d0b0a209402d800991fa24c4497892b11aa143449c8669106619d42ea82a10c11001e2428007000617740ec8924800f00140c68925002e000c49281d90402001c00a892d00121e844978713000a063c00886a300260614495850d030e1ef40f7857109d61d1c48c87af0436002c01582d11209005e0f784d88017148c0eb808f06b206ea004c2b7124a00244988005125e001c00587290065002e008892503b200244988503030a24ac00280070026101c18f80168013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000008000000050001000000000080080086000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000008000000050001000000000080080086000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000008000000050001000000000080080086000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 86, 91, 103, 115, 156, 172, 174, 207, 235] 0x80000008000000050001000000000080080086000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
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
