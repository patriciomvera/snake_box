import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x112a23)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1422644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da344668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xd5da4346)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758723e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6589b)) (.fork (leaf 0x11e23445883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3646b897)) (.fork (leaf 0x102175) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x18624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3545a895)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xdf5b736c)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45788f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c53867)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb0d5a2b2)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd0d9a244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x20220430841) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12681c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1a228448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120810)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb4d62234)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x115195) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x19224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14227c4e89b)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe05b9370)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130830))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc5588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122814)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1942682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7506a)) (.fork (leaf 0x16a2b452825) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239471865)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346584d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62744d81b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x124818)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x15623445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4781f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123816)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be35c4f897)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x111197) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdedb624c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1141df)) (.fork (leaf 0x340580a012223846010) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2c45788f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c69853)) (.fork (leaf 0xea1cc29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb5d64234)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd55a3246)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1101f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1131c7)) (.fork (leaf 0xf21a433865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1722644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f841) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5588f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1762744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10615d) (leaf 0xd65a5348)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758730c)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b634c6585b)) (.fork (leaf 0x13623445883) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21dc39857) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63746d85b)) (.fork (leaf 0x18628c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2dc4f897)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdfdb824c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10d197) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb155b2b4)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15a29416825)) (.fork (leaf 0x17a2b45588d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10216d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1161a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12689c)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1121df)) (.fork (leaf 0x1a22c448889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1622bc5382f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f636c6589b)) (.fork (leaf 0x19623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1622bc568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15226444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1be36c4f89b)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10f18d) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1d239c728e3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c63867)) (.fork (leaf 0x1722844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ca2d452825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x20220438841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b3364)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc5582f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124898)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc8589310)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1121fb)) (.fork (leaf 0x1822844f821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x11318f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2744d81b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123896)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe05b924c)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b435865) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16625c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c71867)) (.fork (leaf 0x114197) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121812)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13683c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235c63857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x131832))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x12e25449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba56d236)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2c45782f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17e2ec578ab)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc558a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x1922a444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da394668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdc5b1360)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1111f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c2180c4a108dd0bfe48e892114a50bde45482f685fb241c47f8a5285f70c3c188819a85f305a443e82f7915a068a17ac5d714610a8e151819a85d31b3457386c685cf043c08881a085cb27a423b42e3894a11ba16cc46f05a70c2c184819a82d328fc43c816910f90b4617182e903410b3e75f8ece8493092469742cd849234b2165c2491a550b161248d288587092469341c5838a310a160c1c518810af60e28c3e8577071461e42b7838a30ea0e5c1cb18690ad60e58c32855f072c6184299839630ba14bc1cb185907960f28c16852b079460a429383ca304a148c1e518210a3e0f28c0e851b002c603428b84422eba142c221175909fe1108baa84f708845d4427783ce2e320f6c1ed16f909d60f68b7a83ff07fc5b7423183fe2db20efcb5f0462077c5a8427384622d32138ca2b0aa9055e516815684df28cc048826d87660402134c29f085d099622a845f1486098632786ca84bf28f422a828905a90976368863d0d310966308861314a5095e3f8899d103109560d3854710ca14ea129c1051465093e6a08d43051628f2124cd2300023492113cc190c8a306a100c7470e921d2c3a681a303d7214c42b8a5283d328e412586590e75009e5198101004e041a04ac56f012a28e20f2cc0b035230320e5cc291856055632d865d1472055452141c998322a2c60d41c7988a311c33d41c5986e06dc61c40cd8b46033451d40ed97ee2fd45e48a851795028e5ef80ed17c1002e0058bf117be2f8407a800b040a08845f880a3173e2ebc5e0800b0442079c5f880a317e62f5c5ec8bc917962ef45d68249173903d65d98a831769028e5f08bdf172a29dc5cb400b849e028c1108bb1040a2e8c1008b9303da2e0c07a81c70392072c0f281c500163b347658b128017002c59041c5838a2cba0f2c1e91671072e0f28b468393072c5ab41c7838e2d9a07ac1eb16e9028e110820503ce07b40ff8bc5178e2ecc5da8baf173e2e845ca8b97171e2df45b780f503be07245a78b5116962cfc0518b3c81eb2d7c5ac8b5b01ea089a127c221040a079c5ed8bdd17922f2c11d8bc1175e2e84124cb8d170a29c45c3423b97962f245d98a7f176908c61188b3b034a2cf2118c1c9167d089e2f38a3284432e940da8ba6840b079c1008b9083cf081411081e703be07245b08b6316b62d3c5a88b4b167e028459e422183fe2dc2102c1ed16fd080610081ff03d62dca100c1ed170107fe5b4800316d507b65bb81a716f107ae0e381e716c9071e0e581c716a9072e0f281cb168907960f481e5166d07a60f481eb1d963b2458841eb80162c7a0f4c1c51659079e0e381df16a5071e0e581c71685072e0f281cb166907960f281e71d923b1c58741e780162c720f2c1c51655077e0e381c91681071e0e581c71665072e0e581df1d8e3b1458641df80162c6a0e5c1c5165107260e38b310392072c7618ec11611072e0058b168393071459241c7838e07247628ec3161507260058b18838f2c9c0e2ca2d1645002e5148b1480130024561800a83870024560800a8383002455f800a8377002455e800a8373002455d800a800f0024550800a800b00145318006836f00145308006836b001452f80068007001452e80068003000452d80028353000452c8002834f000452b8002834b000452a8002834728bc5158a4e834328b45148a4c833f28ac5178a4a833728a45168a488333289400541959446002a0c9ca070015064649c800a831f24cc005418d9262002a0bdc817000d05de40a800682db204c0034169901e001a0b3c80d000d0596405800682c720240034161900a001a0afc7dd000505763eb800282b71f5400141498fa6000a0a3c7d10005050e3e5800a828319bc003413f8cda001a09dc66b000d04de3348006826b199c00341338cc6001a098c661000d04be32f8006824b18c400141238c5a000a090c6290005047e2c58006823b1624003411b8b0e001a07fc585000d03f62c1800681f7160400340f98afe001a07bc57d000d03ce2bd800681e315e400340ef8a72000a074c5370005039e29a800281cb14c400140e38a5e000a070c52b000d037e294800681bb149c00340d18a4a001a067c523000d032629080068187147c00340bb8a3a001a05bc51b000d02a628c8006814f13b400140a589d6000a051c4e3000502862708002813f001c26f8004813b001c26e80048137001c26d80048133001c26c8004812f001c26b80048107001c26a80048103000c269800080ff000c268800080fb000c267800080f7000c266800080ef000c265800080eb0024264800a80e70024263800a80e30024262800a80df0024261800a80db12d4004406b89620022034c2990009019e14b800480cb0a4c002406385220012030c28f0009016e146800480af0984000405384be0002028c25d0001013e12c8008809b05a4002404b82ce0012024c1610009011e0af8004808b04d4000403d8266000201dc0a7000900e60528004806f028c0024033813a0012018c09b000900be03a8000805b01cc000402b80da0012014c0630009009e0308004804b00c40004023805e0002010c02d0001007e0028023000d00760028021000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10b62168a44884f109c522442988522912268c1a90c6507ce0f98a3883eb07d451c41f183e228e212dc00704b507de0fb8a3885af0b5c51e442f885e2912267c95d148113360e18a1a85bf0b7c51e42d585aa28f2004c009144d132e3c38a3a89931c8c51b44c792a62902081c103146504060808a3288e311c4523421b843628ea10ec21d1475086610c8a3a898b17f451944c3834e14ea260c601146512fe2fb8a32897717e451944b78f1228ea245c78314750a4e3bf8a3a83ff002426040f5852603d45ff8c0117ee2fd4076848b01ea2ffc0768bf517ee30043068a3317c22f945e781ff176603345da448b9462045c5198bdf17ca2f3c0ff827f976616cc5da40f5891609fc5f08bdf01ea09fc5ef84bb091612dc0ff8bd1176e09ec20e843504ea08c42268273169229a45a544bb84fe2f7c2458a3117962f3c25b81fe81eb2f245e780f503fd12de5d980b3176912d611f821e89670aac158819a83cb290c2548a4302a60792258ca310f26153c18144af91e22bfc47b44a798f21b6463d44a380121302083c10714650986368826082630ba409886d50345126645e88c514a511362268b5c84ff09fc5f443e187c23a4a246c3e11d21122e13f8bea886b10d45c4441d883a2e62244ca370e961c9a175cd9305d63652243cccb0e9e3332242ca370e9218f439544839bc622bc6f2414991e605241d3447f85660ab44794475800a0682239cd090486341a236ccd919b6332c6668cbf153e32da235c8bf14a511a6049808f08cf1ce451c44658f6e1dfa230c5af0efd117e3c8878088b3117c51e445385120ffa212c15307f90fe6065821e851b10b45568424850b22ac4538a5284ef0c04523424b89ee210a121c7bb1476090c1258a390f8a28ca129ca3b044a0d9a10bc2170477076c0ec819a8443196436142058192037c42041e787f2290a0f2c46307cd072e0d284ee839318ec39141c5947219443a4873c82172194431819e81d728cc1298a750215034e6c982f31b29028e47a8b0311e1002e0e48453038a072c0f68c2703ca0a1413b800b03ce08141108c0717ea30245d9823b01462ed45d98bf717ea2e145c380d30b7228c2051cb8d1742028c5da8bb317ee2fd45ca8b9701d6176c51940a3975e2e745d68bc317ae028c5f6427784ee2ef414680ed17a50a1614680ed050a2f5c5f7800b1811114e0e38c5083933194631845318a60722229c1ed18460ad41608295838e313a0f6c29508a609fc5f781ed050a2f62229cc0504fe2fa45ef8be118062fdc5438bf484ff07b45ea8bd3047607fe0ef8bb883db077c13b8bbe83bf09fc229845903da07fc22681de88b310d45c54453883a2e6a226c44d14662d6c2888b58889b2d6402f8b5a889734540038d168893353c0028d50888f35741598d5e888b38441a08e12887f10fc5208e71138239ba21fce6f073639c21f0ca471d1e0f84746443d9d5e070c758428b9d6e002475c428584ee2f0c145841d040a2e7a13bc285087a10d413b443d883a2e7221acb85146e2e1c18a41ef83de28e2215c6430e45107e51c86590f661d0220ecb9501262e5a20dc4f30b9d10560da81a088270a04155826288231fcc440440f89f21a6a206c64f0d91102e3948a3687eb21dc51f43f38e4228da098c6c302621b1a1f5cde31bca231c51f4269948a115413443e1890e0f8452043e988ea291a030c35100c20d5a1f3c28907ed0f9651e83b307c7016416a412f825e04d436243e193ce28da079ca330bf603cc1eec60703450f662ea8a30879f05440f743c1880a101c0d043bf816a02e40cd43bd886a10fc52843bb90a2216c0d142b3948a0acc51e43b5947e21f457d887e81e728cc2fd80f30bed0e9e43c8a3e874b255452043a39caa268472b43a185ee0d4c1cfc8c31192068a1cec8f915ba23ea1cdc43d14890e66522842d155e109a1cbca3b048a05ac10c40c594660234062810680bf017c51e43958de61bc452943939036067a1c5ce95095a3a5a0adc15b103623ca1c4c65914850b8622a82e0870f31fc64a42e185120b821c1c7ef034504260848a3286f728ec33b878886f329141b9c45506c10dbe4408a3e86d327341b2415f948a115c1b0415b82b6057c4214367842e28ea1b2c42514890d8e52284550849099622e826486c3109452241bb9cfe06ec740435f9536085a0bdc0f902f50d6672a8e57134e26a40d1434f821628ca1a6c1a30fde2202194c7bf0f86094a082ca3314e6041204ac3291489024e049809514650d2e6db8dcc837338740dc8e1e868b3a641a243498e8628e20e0c1c11d450d160e08ea086830ed451e433f9322290a0eeca3903ba28dc19ec7490e850cee34a81350d250b6e51e845505b50ce62c7853a8283050409d8690866f1bfc319432f93ee0cba19ac6770f5a1b4c36543338da61b5c52943319caa102472b41c19d3a070474f432f8cb21ce2196c65714850cae51d81d104290ca64e38426864f046c09b81a2864b1b0c57586c4864704740d143218d262bac348417b82f6068a18bca310f2e0c5a18fc21914750be617c8a3e842b085451d431d8f6e1e0a16ec2dd14790c6e2398a4686331fa44214317946224342d085ce85430a8414d819a862b154c51f42a3854e0a8a189c4fd0daa1a6a188c6eb0de20bda187c79b0f42294a183ca3b03b2061c10a43038ba6)) (q (ReplayFast.packedGroup 6 0x18ae52281750c53291421d83988ac728cc3028563098907760e881dd1471189e51f87f513ca0e9a30dc61b1489188e27f89bf10851886518891709fe187e518854f0f3e13aa30eca4503020d8230dc18108ba0d820eec64d03b9186651f81a305ee1534271461793d228fa309ca3f0a9a1742308c0df01a2139a301c4c901fa102a2e2c5c5147118063c8837a8bff14842528a388bfb1e442ed878a8bf70f6c28f45f98c8226dc26345f78ca214722fac7910bd319dc3c5412d8fe6131a095c12d025629422f3c4f50395178e3428683033d177e0b8819a8bbb0eb405883808bb719fc33e819e8baf047408f80068bab13dc0e545d3947e151c4f285d1947e1fd42c745cf8b5e28c4484854b0c0a1e5c181433d9472194419e45cd927a24fc0cf45cb8fd6141a2e4ca3f0a9a146408f84dc8b8f06043c8867b096d16fe21c85be8b8b15843a585c386922ba428a45c1933a267c0d145bf884e2a5421745bd850e098a2ddca47094a14842dcc1d703aa066a2d1c919147d16466f78dd71b7637122c7ca3f120a0e9a2c6ca3b0cee1e44265455794761a142db8292892f10e413444039486100c24b83fe8aa3290c254815107ed14f671b8e48859738ac70482ca8a77379c6fb45399b82376229bcdc11ba514d66cc8dae8a6735bc6c1444b9ade3622223c44b088d14c66688ce68a5f334467644b9856e32ea248cca5197511ce6528cc0838f071c638444998b231c2161c1c718d50abe62c8c6a84f709ec29e8dd484f709ec29d8dc284f7093c29c8db0849f093c2398d9a849f093c2248d84849f093c13d82af058634e2127c24f1ae109ee22f827b0a6e33fa22fc44d0a6a33a2226c43f0a66334a21fc2b70a6232f215bc2b70a5e329a15bc2b7089a325a15bc297056e320214bc1c7052e31b20e3c28f038e316a0c2c1811476061422f4035801e00340d28059054200d219bc683127e06a432a863b066d070e3d081c3122a27144f18a1a887b28442ab43e1897212420efc1df0aa109ce0ef8be504e610fc5fe428f83be0a3c21e8be6837706ec1f0453f8a7e0f822c5ce511cc516267298e608b0f394473045859c62390a2c1ce311c811606700841c8aff37846f9457d9bbe37ca2bdcde11be115e66ef8df08aef36dc6e745759b7237322b8cd8f1b4915be6c88da68abf0b146bd424999e609222aeccf50491156e6648cdc8ab3331c66e45559992337a005c00b1919154e0058c8a8aa32f9414741df8aa2077c5dd4551976e2f42145cea705150b06752828a856b3a9c75542959d4a3aaa07ac0f518e909d607a8c72801703d40058c7683db09d462e40f58aa20a5416082b501ea07b4612455184ea31822a0c27518bd0a2e754828a83833a6c0e043e19d160f82246ce89091906ee73681ba8a7f39ac0dd44359cd210d2222ce6708691076707841c859b383416641b99c1606e42228e16837306e4711453d9b7e14ee6d685399b2e11ce6c08449849e35b2162cd3f05890af669e82bc857734ec15d44479a6e0aba127c2c3088e112469a824f1a8911262248d52888f111c6b042499a0a092214ccd0305310a466808290889733f413d42c38a6e0b0c2258cfb08e6342a225c44b1a3114de6728535999e14ce65c8531994614be649844d98fa0ade6348297838e315a147cbfb04e5071e21f81c7056e0a5c60e8bf9051d071e0e38c48887f2f8c21ecbb7179908c65a58230859f2d24118428b859e0a2c21e8eb485170a2c75e42cf859e10fc21e8eb2887f0a2c75d41bb837639f421f8e74837706ec7424435886a39ec21f8e72886b06ec741441d883a111470d441d8372389a166c2cd088a3862166c1b91c490b2e16584451c290b2e0dc8e20858b0b14165824f1a990b2e2248d5a858b111c6b442bd857a0b141278d4a858b11246ac42bd888e359a15dc2bb057a093c6a442bd8892355a15dc4471ac90abe15782bb049e351a15dc4491aa90abe2238d628493092415784731a250abe2258d2085330b3414c84731a210a662258d1e85230b2c14884731a1d0a462258d1c84f70b1413d84731a1909ee2258d1a84eb09d415e80f518420aba13ac1c7189909ce13982bb05320a4460f4273838e312a118c27b083a10d413a823104e61132296c647146d14ae73b84591cf10b66523849f05b114a652384a505b104e60d4817f029a04e2235cde31bca0fac2354253947605d41294411947e22ec208440d8da21032229ca43093e114a209c0010825103e36a840e80f3069c055808b00f105f60d4817d029e04e219cc1a7067107760e881dc83d308fc0f4430d948e0c341714257800a095a180c301148d0a361468a448a4f16d4380825485eb28c42e88acf05e914964798adb11f5148e51b872b15a21ca223cc479148d0416082810888ef11dc523452188de291a28fc479148d0fde1fb8a428a3b1d0451c451b8e7a28e228cc727146d145e3928a368a2b1cfc51c45138e7628e2003c0070f9d141e00087e08a0b26345214501800a2062277c98b148513b64c98a42897b070c25e44eb8b9e28c2274c5cd1461139e2e88a3089cb1e0451d44e390fe28fa270c87b147d055e0aa815684c7000413144df812628bc2b844dd90fa28fa26dc0030a590f7e1ef8a4089b306a409c44d7836e19ca26ac1a700f1134e0d2803487ff0ffc52143fd87fa290a1fdc3fb1485) (q (ReplayFast.packedGroup 6 0x2cc5da85a28fc72bc41f9406780ce06823f0ca39196a121c3efccbf19a91c8627f87208fbb28c45e585a28cc31d5c33046e39cba11121fec6e3147d018e1fb806307f9121651b879f09090cbe1978a388fb721a4435819e8fa721ac2b584c2854f062400682a700821f4a35ec4370d7911b666d846d196a32fa3ecc84502ce030c0d147d7843a29f410a47d5924612ba3e9c19b077e134a3e8ca31121a13fc27347cf921223ca3e6ca3909520f3a18ec31d14751f2e665873b19991f2604684d48f8f02ac056819a8f0f10242108a430342269c3c347c58eae38f2266c795137a13323e1c54b0345105e20b89a114851eee2db85b5033d1eae0808a7b02051ea63c884c88a5b290429684c68f4f1fb40cf47a5853e28f21aac357154e0d523d0c05502091e763c98a368f331e4c2a784ea8f1f000c1b881a08f13053c1fb47878006068a099c1330d9107de3ff850683e728e40fb8a7303e51e162d0890d11e5172e40d85ca8f07090c3d9878314711e063c08a3a8f0702440f74317946213fc18b47818f6616323bfc775004e01840d040b3816616cc51946f3909618bc0b681a283a71bcc0e98a388eeb28cc0878087020d1dc652381d105c518161d9809106a10f7630283dc83cf055432c81e68ec7044c08a8a508dbf01a40d046638f6e17d22d1c0ed051e1b9c5ef431d8b5e0c72270c1b703450b0e51f86df09c108c62c984b6844f089c633823117960b0c1c384a68a5714ac2d18e291b4636d46ce86628cbb14ac32e45818b461602165ce290b460b2a0dcc5a3037115061138540888f1a8422342bb8d420aea226c2270462113467642bd8d420af22afc6a10abd09d6113827483db089c0f641c78462089c0e340f5844e03d225cc227046212e221fc227046210fa13dc2310d42089c13d424f8462089c350824f1b5d1d8611882270585117e113823108bd1d7e1188227089a339a14bc22704620a5a147c22704620a3a076c227046203b215bc22704620adc660453f8a5614fa0ddc52b037510d62958434888b14ac22245859c5216122c1ce290b050b362d182cc883b168c701841c8ebb38a471647579c5238ba3a9c5990b3a067a3a8c7f7147d1d0e0a884d8850f0a1c1a8446588ca28ea3a0c1870312066a39fc46d193e32a239eca3301321434079472b881e13e436a872a8e771d5c3aa81a28e730d044918a3d05120d42399c4e115ee1372398ca330162041a397c69b0e572b8434a4729948a11740c183608dc724243714315862a28da306cbf70c1a2fd2393ca3b030208f410e472589e61c863cf86928e3f39543748e568e3b08c41138297094e0e1a38dcd7f147a36846d1871985d6361c6b58d728e1b36746cf82eb1ad614ca37ec51315e2119a0efc7b50e0e077a379c6fd146d154e4d084191485002e11385530e1a319c0de86f300151c3613a800a837b06f46294227844e28da295c52b14891a863508a3e8e0b246c51846f59d5a0a2a379c1ed01e918b63168a3e8b5316a42b384c282d728ec057824502d51bc60ba843188aa10c22d6c5ad0a1e1752377ca4305121bae22a83f68dd326dc4da81a2872f28ec05783968bf317e452046e797ee045c5fa416582ca13b20bbca410fe2212c0bb84c68d5316a42d6819e8d1b1a3451f460b920a1aa201fc059007e134a25fc4c5016e12fa304c6090c16294a371c54f074d1b7e567836e8673159c19c46cf93821b3a36cc9bf0c860c82367c39b1481059e422816710850a0e26481370a31037e141826281a3037c06884e882cb059427746c7948a05d4360c43b084d198e6d98dcb1bb6198a340c68110950bb617681a08d7f1b4431e825d15921a6a35ec43314a119ae51d823d0cd51aee36881a28a2f392c72c4503946e1d2c2a68273946e145c56f851883bf159c23340ed83be03b413942cf8c8628da118c2cf0a0608c235ccd731b0d06f663c81bd18f51ade6f183771bc91ad6254828906a22ae41ae46b39486079c55483fc8d6338e472540bb8442196405d46af994232a21cfcde3073e379208fc0f901e2137207ec11f01fa1372355c36f01fe0e9a354c7f70c5d073e0e681cf03351a9e1118237063d187627e89c70c391a9631b819e82d728ec112816b063d102e51b874908151a8e63c86df18f5168e70285a31c0d1a8669887f71a651a7e3fa895e8d23332c3aa8ccc844708a41118a50817702ec36546638afe16442c08dfd0b060b34331466f8e8e19ba346c7ef109605b41b7468195922122339c641133e131a2fbca390e9217da205ca370456102c31e412797ee2fd40938129034119c65198245020119be3a68a5281c3376c6f640c381c2030c366466d94760914335c181042919a622a842e8c8f19943238a3a865708fc19546678d26033c34c466595be1a52331c5871c5e1974330ce3d0cbf393472e465d8a7e11140e0848d052a0d141604397872e28ea25dc0c301be12ea1cbc225072d07760e88a390c662b5c0ee465b8e96068a325c6750cf2067a324cca9197d191e3488697045619ec10c461d908a2bdc4234457948a115c30e46398a9a220a308ca3109f6211430880df159a0f6209dc3a50276133a31aca3b042a2a3c10d44f189fa21140708694839713c40e54633947219343a4851c8c631fd4317c84301a2212a1a6ca3f05f20bdc2a6834c8c5b0bdc0d187ef09c5) (ReplayFast.packedGroup 6 0x28f20f3ca45051211540f343bd9472185c367868d147e1964233834912da25ec07e83bd148228dc315825d040218740d143bd8c2e0f543fa84ce80d3185c2a881510e8610041e587d91481019e51f8a45085a0d8414681ff0d9e0acc35e83bd148214442e887f501fe226201cc069009a0682015c0390056019a468c3b103fd233e48285250ff214823ecc9a10fea14b21cdc3cb0801079e30b8a3f148a0d94216828d05660e6c21d83c304ba079c482868d0fb213f40d1474f8fea22621c5c38b0e9e290c74a89f91d2d0e2e1c58a388e9f3a542558e9688db331423646b382aa12ac4c486b283fb1d3c0fe8a388d4b13cc352432789920c9c28c48cd947e217448484dc917b323c0e98c908e7f28e465b8cc30e7d22de5238305094a148242cca3b0916216445b44899c9637a424448b98502066a45bc7b7146522ce3e28e4c90b31e0c42c848a85fb0bf41b74709946e1c2445947df993e1f7a060ca3b047e030410d45df82f2177a298c531088d22d63a0842683f7332c0fd8ccc9167327c66687df99521f7a44bc23f02ea0894057821e910302cc5198be10dce0a5a3eec5a1112d0a3e159861b147909fe059828f0fb902ce5d98bb504fe02cc51945ab995632fc44041d383a616ac51d485981222162458c75d1b150fd651f89170a9e0fd2451cce30ef2338244ec6ff0e02067a147c28f01da18345f04899947e24141b748978f2e122a2d6c81d0b591e265228439085d10a6220842889db290c1448788867f0cfc57e84ec912705fc0c182fa912305e40b882fa89c30dc446184e0911b0a2425486048f9b0a4466a8cea8913200471c428389120a0a148c6a10521111e350844685331a8414c455d8d421572124c6a10491093e350824e839b1f340e68a3889c313840d043f794860a24229804907ed0c6e169831a911328e43df86590ac21bf2443c867147d220e0a9840080670d6c01983508e3728c448b84ff09d51986156845d06c915d66b98d8d0e3615bc6da85751b9215e46ed85811bda161c40386610cb91c6e6c6871a8deb28cc02e86708aff37146ee857f0b02161c29f81c10dea0d1424684451cba39343e288071bda1644439c4831ba11abe66c846d090e1aba196c4a5093e0cb451c48719466017407545538d6e0e7c00183c081ff03fc43988710de5105e20b855303411676287859c8e771cec51b4727948a11040ba84268cd728ec3938a7d0cd521fe43a8b0710fd220666b8c9f092121d643a8873098d21fe43a88730749180637b8a3b0f661e0456e860090fb248c43c45e79caa395c4d485e681a7364c6ca80d305d921ee522866915220de243cc6a9033e207447c469b8d362b2434c46458c8a28da3e1c7c3147d0bfe36986d705fd21de51c823f03ea011c0f7486f94861bac22a804907fd21b622a84008f871f0c17c486b8a1e1552161ca3f11520b0a42fca45088205d41cc4859847e07ba375c6eb1485215e3688696810b02141a7478d8f1a1eb426543bb9b260eec6ca48498c7a1d2436884d6908f0eb41a848458fca28dc30b83fc8d4333e43d18cf681eb1a8407a883f18dd03d607a8c86907f31e463d8a9918cd1e1e6d58da910ce28fa2f3ce550f0e395a2cec59d0bcd20be520864310471fd4381c4c7160e0e92096ca4113ca1d2c3a485c1025a068a30ac0dd0345183e3078615034500fe0bc803e8b571c0c51b45a78b4e16ac0cf44c38a8a130a410c181043d207e11d84d886bf28ec1af831e8f9f042c3e7481993e60022195c32b14750a0e14181a289df27e424f84ee8a0f1fa408585068eaf37a46f584831ba214da288c6d10c7e1a6202fc51100be28ca161c7f30585156e08e84e88aab1efc11044e78ab615546658ccd198632dc54f8cb481f7139c07d84ea8b0b28cc5ef827f01d9160e6c988591b29107620e8584857710742c1429185220aea13ac275190d1a8607a8c888b0b1d5c2c242c58eae38fa0dcc1b91bce37ea15ec2bd0d420b146be47fb857a35e23aec2bd1aed06e60dc875c859b37fc16646e1947e0e7c37286e108d5165e0598597146516ce05985b314651e8e3d18a368b6302cc2d88a328a771fec29d41dd83a607722e4c5c9146d08c651d87b7046116b633c85ac8e7b025c39e403f815a00fa115c22504560b3c34948178c0228ea2ffca470e061bdc2ff45bf948a0a942df442594861284212448f8c2e123a40ac2ab01bd1e1e21187868faf1f5c51d47338e6628fa0efc1df1471125e24b8a4484e30c5413844498a821122409ca33010a041a3e9c6fb0fa52046121823f0dfb1bf451c480f946604245408102901b13fc19086cf0731169622d8222817f23e41ce831f0b4a02fc518480b948a0a8c404c439084d201e6fe82cc900b18ec26847e3946e1f8c26447d38a8e1f4a066c3af0701030606080c7033502ce05980cd146116062c0858285e30e8c52142ef85de0bc4528434f9466041c536834e900737a4400c75d1bf206e223fc90508fd0f665188303158a0f6235dc6d50d751ffe2458af509c91f9e198835914850bc66c982f11b2914ee2e687e70a0d0bbe6ca8d9305de28f2178c2f114790b2e29d82ca8ff3219c51f40a3814628fa3fbc785072720741c947e5948e11c455a84768a2b1454572851a8c2f185c51b45a38b4616945da80ed17c22f7c30680af17920a3a2d1ca311796)))) (q (q (ReplayFast.packedGroup 6 0x1e4c118495781da0aba49ccda10a5d22d618288b491b30bec13b412b97ee04ac5fa48b5893e148229ece330a7916666b585989133023408446c580be1b1240fcddd1bd9166622587d91afe14ca2bbc1a90f7515763f484bc8a77241444c825b95a2138a0dfc1bf04b5130e2cc84c28a0f005c40f417d83b205f2040c81b0102141a03fc07d00fe14ea153c011001e0a9a15ec55d0579092612482bc8abf15742af42b58492157a0e0c1c105690a560e082948927124c2bb465b8926372a297c4931b9109d613a865a81eb03d432d429999e20a62256cc850a5d12ae2558a4313f212b451c485990b228e244bc8b51489169e2d38a3a8f4324e451d446188c228ea17ac2f5146111962328a3a89eb13d4518475f8b662362334c1d1112d1676342859c8cc319a452246018cc229122d4c8650b5113ae49f84ea806b02b401a4417882e28fa0b9c601147500e601d8038808705cc02144478ebe111a307ca330ec61cc213cca3302221e820e5c50b0395049e5fb8bf50c1e049a131c27904c519063208e5492ab268c72b4941947227dc3d9894092a71ecc4a7c6f70f1500264f88008929b3354267424f849e28ca2c2c5850b551cf605086c2889b28cc04c873c8523113414847998f3228c24a5c0010983166c2cf819e81e728cc1ee84c101e50e1e1c384728ebf327c3af49478a1e1b0a4a1ca3913ee15b43df89418cb21bf23eccd9f0fb124ee12184ca9273164c2324585884233520b5c58504fe05ac5e4490187662402021c0c7008512f630b83a68887197c2dd422f888612041c7822f097924de30b83268bef17142fb81a2926b27e4499ca47060a1482498c1b701a5247e48f8a328843121c65b44159caa395c1ac842308421052307c0050c1d1eae3d58a32925f291c0e8852088c31ed42304657858a393214ec3ab053a0e32275c6f90cad032606484ea925b361c49348e591ca28ca1bacde31bca0db61b6837514a11386677829886ef0ddc2704287893e066c16982869257320c2974929854224a2480c30b120116a62a385a892530b4c06f819a924f36743ec491f849a09ba48ec2af070d246e018803b06a916a637d85a892331bec12a4901811a0d42320c9011cad135e328899f0c821d2426b4915870e32aa489c387092124466c98d950b062154529490f9bc6379435b84e0920f35d46c344e191921382481cd9d0fb23712386c70d0fb11b7e675829086b70e1c6558cbe80670d6c01986de8cbf0a04131445f88be111a32ec5870f8a197c32e49018842108c0d04805861216f232bc6571009123631e8522808312340cd4035808200d21c6c305071a02f41c047ab81221eaa2d3c5a708cb1edc2328af3091514d61758d6a82c714cc29a416182c605841b748ff81521b2247ec6f90df6067a47bc8ad0e6523c63f9895e8c0f1eac519442b946e279421541fd999607f466640098f72002206ec0dd09d10bd627c860705e91c1e182838d0bb9134632984d0826309840d1850d02610b8e18282e289871c1c26148eb84861f5a471c8e3146d23963b180ea91c72794470c6430fc5237636a84f90d29236e0e981d109c923662d08595065628ca43fcc6710fd032606483028393153c4f281c8919f291c24f85bd117b08ec29044c38ad6130a43fc76110fd105e2a7841686e31adc0d08de306e2379243fc387094d1c366bf8a3d1aea361c386478f9bc6379435b878f073d0ce62a283388f870b0c3e14133827e04ca39ec3dd0e7a1434260cad5098121161ee8302902705a407e81a2865f228419740b7816e13a227ac59f09ea13aa3f6c19f0fd2211219ec56706791e1e3f683fc8e3b02ec0d1448d85a6104a1a2c48d06891256523847d092a11da2bfc47d090229422bac595124623e21c5c787071615d2295c38b0afd089e3c3838b0a5502ce05988bd044d1a8645e80b30e3919761c5865c8a6b1e1c29a444d816622f422645778f0e15da1a5c7870695071e05981c6897302cc45e84b8887f02cc45e843e84f71e1c45e80b30d4209ea3b0c0b30ec1117e05988bd08bd1d7e05988bd0ebd0a5e059829681db02cc0764387917a0e1a15bc8bd01660ada005c8bd0016327465941c1871607021a2c38b06891f663c38db28cb722f464d452f917a3262249c7871b69105e48b86268803291c23e84930a3d0f2e523851f153a11c21dec59307ba1762193c169064d0cfe521864f133e0cfa1b9c7490cb5010e0218034849f08e408c881283cf22f43c380b31afe093a092c417036a1ba2072ca3f14821fd4090819f021603942e84121824204941d24137913a205a034c213147a01a41598373148901a651e828903ce02bc51980bd017208441058203042610043b3876f141628343be87790796291c16c87e5148a1b3c24f83790c2e0f5422a8521155a28fc44389050fea1a3403485d1017e1aac1b7862f034614bc0aa814f026e185c367868d147e1fd431786ab03460dbc1ea887f077a04d43ec413787fe1ba42638137026a1f641a44401815e28cc05e821108011f662f586cc8a5f1bbc26c864510fd142628481ca83cf02e410881e705b1133e297829083cf28dc52082110426133c3b3876f0efa1de41e58a470fca127c30b83d30a4205f43a18a3f110e28e428181e71479133e05780bd146608441098a3d06c60acc200ca47093e233c51f43cb8732) (ReplayFast.packedGroup 6 0xb04016832d10ce0c1451b86ff0e020f6648283930a490cb616085ff146d0b06016845d058228c43cb85a1139e186c27242c1946e0b044de8a390c3605ca025c04b009206ca02dc67100b50b062d7802d08ba28dc0c2836484db1ed44a741c987ba0f620d6c34b0af106ae2a283d882ff004c00b899a82df151c21540538f22190c34c40518a9a0b02016ca4700a2117451b8053146e1e4422e86f711c60aac4e6802d0d9e10b433d89c10b8e28ca029ca3903ca129402982b1055616ec18582d3133205340ea842d09b21f9417283d30d9e20ba029ca4708ba1ca41b0817f088500b633b8a47005a06a4471829f120a0acc392816f146e1bdc3c88add027e13c444987e50c2e140c1c1893a805b0724471829f120a0acc5068a0b0966069c016867f0cfa176c029810b0fd21a240c7884a805b28dc39288e3056212cc0168a4705a60a7c4e6890505560acc0b786f70f222b745068a0b027e13c41968a3300ba0ecc3e3808d0c5d00b652382d308ba290c2298289093e0b64375851f005e00b41e1842d138206ac0d6826d14650cb62dd89050dee1e4452387b50b8a12dc0d1823b08e21fbc2908617109612ac49d884f109a0cb4337851c91c728dc523805112ba2732392ca370f22291c0288a4111c6190c4f2854f14622574159829f120a26fc318872492bb1bdc3c8845d133a1ca41b0817f13820b4c519865f0b8f01741d985c6927726cc4ba48d390ba248c4d3489383b22572317c6711125014e51b86f70f22176c3f4862f1086014c4254893896e090c303416f82de18a23d3c85d13b222ac3a743b9893a0ee40ff472582ee258a37ac6bb0d291a26159890507390aa636a86968393291c47388d311da2b74156845d133a182c1b0816f0d1228c43cb854b0b7e2904154899b034e28dc0e4864313ca1c943d383fc85531174156836111260144154454b94621c6c27f87d10a960cec34a861582ce1852344c2ad08ba0d844498729133a1a2402e83af0dea16ec51b8a390f2217fc4e085c68deb224c02882a8827b22ac09e4689855a11741b088930e52014451982a90b7628e44e08a368c171b3c217452b93ca0e5209fca370c7a1a6409f85228a0f18f44b143d78a9e10aa028c051148d0e5652089bf105d092e722852a828b1d8c086413d914e0bdc27e839482732074125405b92760402028c67700a1014e344852312c6213c337405180a20acc14f860b00b60ac4029813902fe0b4c2dd405b946e1e440288053053e273451c86f705621174159860b131628cc02e83b30b8e0514057824510e21bd404684b3027a016c173414582e628e209cc5bb07320b4c1eb8138827b04f40a285068b8f28cc2e3899904860234303498b8dee16bc4e087b5096e08ec1cc83d10fc9182e4828a370f2229044f28643137e20bc0bb860b12c6079451c463990ba18e248dc91b0341014651b805108ba28dc3a889d313ae10bc1e88365030605fc16989da80a3262c0c1817f00a20b4c2ff405194660ecc02e845d133a1e442e3824300a2023430389cc80a311744cc805105a9262e22e83648b8f06044c585c693b70f2c1b289c11471275e520806513ca2756321870293a7290c0f28a3913820de23e9c5b50fa5274640d889c8a2f290c72383310a2d273e33d8364939b28c42a78316938f0e4c37949c18b5e27024e1c6cf085d096e1a682f704b504e60ea813893831bdc3da85c69333060c4cc46ed8dda0a124d7ca39049a26ba1fbca43093e0fda4deca3300ba09344d049b79cca11121cac3950d2925be2db85b512dd188e1c98622868f290c24f86ee86870d1c1a182d493672c0c432810b0726092a468c49b11a110a60b78428935f28e4250815303dd18fe31f84c69107128444149ad8f22227427249a7920a0e4c47c49a38892129c495431b894a0c6a276ca43093e13b2042ca33021e0212032c9c3085d016e02d806505ad268651983b30f55267633d836093371174394899906c125564aa8e54933305fc0cd499787560e02239cc9f195211cc51b485b8f261684272438b99aa0a62113cd8b0ade0d2c6b98d87044e265c1c58d931b2a06dc42d839e932f362c2b7834b1ae60e2c6c386b701a6089a2e1c5c3147113d6518891709e9116622c8a44910328c45e588808c6b074c31a43f596020fd24cacda10925264e6dd853693231fd4421498f8c5628f2154c2a90cbd26360d4810a89eb13d4085498b95ba132a383c2a50e0d262606981b50775256e4ad8dec8dcb32a43f0456185ee1b94142428b8ac20d220e0c1c10515261e16988ce930b1fa42c74087810e042223dc4a505a611ea4c0ca3b0f2616844ae480b83ae075440544cf8c2e0f2a210ca390f661bdc4564291899e1084148497985320af247bc54d11ed25d635586f306dd113604b844c92e737a41664959816203324a3c7b7128d24c63fd8d8a924b24c41dd407983ae01e2456ca390c9a1d244ac47c985a61f2231cc8ad0c71143e3d986850a1e088240cca0d124a20624b8cad7069125be2e685cb033d25b632c80bb0d961b6c0d14969833e173431d83a492cb185c3f249638dee0dcc291447388e6161244cca3301562262160c6f706e61cb214ac2950581110e169844292bb28ec37b87b3096d256e49c8dda92b30d2456b86328dbb1f8436f46db8db61b7452941c9946e1bfc3c981c88463)) (q (ReplayFast.packedGroup 6 0x17f2051c0b50b62028c05a82b3042616c43be8767148a0e64315829f05561b3c51f89050d12152c05783bf146606a42d6810a81470acc05140bf920a217405f415b948a0a7c51883990c561b3c0ad8a3682cf10e421840b5816a28fa0adc90d09fe1e443e8831701f6150c131881b02b6059c308877d0675098e48684ff0f221ca42ed863d0c6e1a541c98614816b02d44e68a36844f099c13141e186221bb205cc809148902d61098211017202f405780b514662f7c2d1854101ea002c4a78a451cca0d94363843908b2314c6b589a3195e139c0f08a4506ca1164519886708e2148452383d1094a127c51c8a43147a2004020850f1319078651e83631002116c5218e4518ce145c3db867719560ba4130846d0abe291c25384391afe28f44828d6b086e10cc6fa8e870fca185c23e83d5078628dc64f84731b7604ac71a8e550f220d3414c8dd10eba089c0f08bcb0a9e13fc0b483bc92771edc49d494f8426109a49dc3330d9524be4df84c682df28dc3c8816e918319ec1b044d18c9613420fec6430e51000e29881fd00051aae355836f1182068a390ca4308aa114a32fc7b704861ecc1378a388a27066c169826b84d6197a237c49f08dd03de28e80f708cd0d261a487210a25180652281810c0124764358a3891ef0eac51e432d946218843cf854f15b20cb2475c4f70209238e27f86d88007121c3e58a39000607ec0d045d580ee0e4c2ea48e185661752285c6d50a161b22174c50d0daa0ba2202c40511d61bf2468ca450966186a45aca4509660d82262ca330ada248c3da85af0989224e0e886e5946e327c372487d847e1eaa18fc2430f660c7a1c4ca390956127c1c486fc90e31b3c1cc485b8fb607da42cc6170a3d19fe48289908bab19fc2ea484f85120ecc1ae47298bb61a4a258ca4505621ca21c1ca45005903e651f836f01f20e0a193ca3f1462168448487930a9e0c9c25841b3849a01740d9484d94860a242a8482f83aa075c259435385120d4a414c3150ba109d613a8c7901ea07b46298a9718f50bf617e8a3e904f24ec51f46f5904e1fbc41486f48a7714ec42c429187260a420f0c1e1146d096e12d8a3e903325a45204215842a28ea400c02d14890c6e18d8a468fff258c51b41f7927a07da12fc25f147905fe0bf8a448d130ab434447bd90b628ea118c231147510a62148a448f4f1ef440c46738ce629023c6c8f7147d1e2e45a8a468013272c004474f8e9e28fa3a1c1d50e85145628a8a3885270a4c51d477f947225c428e44138612104a026c24300991d863d38a3e8a771ffc51d403f856200fa261c8610985020603e808086a712a41a941af82aa06bc36442df8a7628fa16ac78d147500a616f802905a90c9e06483268eaf29141b08a91085d1cae0e9861708e118163cb86048e4b28c43cb80c889cb28ec3c885ff09c91c860e984ab0a411c164cc815e8dd726b451d42cd8eae0b32357c7970639063e02a818e8cfb12fc0d143ff8e820d821fdca4307fe2a341fd46718f3e28da245c6370e41085611f81cf04290a4e2458af3052518be3cb86770e55181633b85108ba7291c182892e8b8f0a7c51e416f82de28da2e1c01700220b4c25283508b0b1b3c213453d8c2e0f2a295c92b094d146633d84268a2f319c62984a7123913a6259837888f301f403b807b10f907de3f581f6875311643c44115946604541d481068887052c3bf443f8b0a28da212cdeb10010c8e07d86ba81d7090c075410f81920c8a043ca33021e021a202ca390f6a1bf217ec28505f90e5625286048723291c24f8478840310944268200860732a439f8cc50d5d0b9e0aa865903dd0b7651b879f11c10b06518854f12120c0a148c19f0d521752136c6770d7d07c627f89bf0d39079618a873281f303c407c873283c7153428c41e1887e0a420caca3317c21b9c3b0418f947a0b5c55782dc830b28fc43285d280d70e44382406383c60784080404d812617c40804049809a01240f8405b8a2e14f472d404b89fa1cba016ca4705820a7c51b82ad139a00b4159890500d614944de8a3911e61e440e1804b0d1216c437b80630fd21a0433b818f137a28e437b8a3300ba0d0402d80930cb21ecc2e18467032a1092089c52b148101ae16082ab0562219c0f282c110ca218c2ed8867009600b451b89cd0f220aac158845d0dee018c0c287ff04da1e2c11d84711466090c290861700d602bc43888d1072a044c08a86bd085907962dd8a3880c716bc0f285af146601742da85b10bb61eec02d81a900c507961d98a328097290c16082ad146e273448282b3005a117452381e50d1214941a08a3300ba012c1fb845309da101425982e711311096337884f0401012e51b82c105560a7c1568905056600b40f288f30b62273434483410a4a012c51c87911482190c4f289bf0c6205dc4b141e5948628dc3c882c1005a117442e886310ca176c0f284ed093e0a2451c84b3120228cc0a9c5af04d904164df899080c70234259404b948628cc02e845d02a6041413c824d084a1284031810f0c0e012c0d042c18582291a196ca31122e13fc274404b81162664025425f8766097a179c5450e350b0601682c105e628c451b86ff065a0b0451b86f71472074c45b432d9212168430f84f3113a206c3e742f385820cb451b86f7137a28e2176c2f305d90cee19d81a2865b) (q (ReplayFast.packedGroup 6 0x2cc3178cab12f21f8421f814d0cd229121c6cce10492138464f8302829b319c62984a70299049e06b8bcb04fe150407a8c6718de14ac6578611193e32a418189790dca11cc28b8127148e19a4522412797be049c65f8cb70f2219dc0a942b7947e16b40858985033d05365198be10dce0ada06bc38d0b42035c33184fb0e021bfc3fb810b147d035e3638c5303da03d43418a47148a28cc5f080af01da268c3088caf01ae16843c986f70899035e51c8cb70e7e074411f89790b561a7428b84b501ae28f41a7808b02991b1e2d08683148e29143c986c7071a168433184fb0e021bfc1c987cf147d1b1e519866914721bdc226438d8d06291452382a511ee0e3234ec1750302145a348c6430b821fd44f2895e8a9319dc35d8266877b15241de41f7903621a40fb46838b423384341869117c203b42a080f50c2232bc12484e1193e0c0a326c6110c991a0e3c9869117c203b42a083230cee254c3418a388d2319dc3d041fd8f2207f2326c2490c9a1382278c22509e11a0e4de8a3c82d705ac6718611195e09242708c9f060519f627082488c9b32bc39f464581da1502317ccaf195611b2311ca39196a121c1ab461581ea18460058caf09cd17f65198be10dce071a264ca31146e1e7c2a7861f0d4a13222f4c90d0b420c4205bc0a9016d0f7e519805d123d01d636586c900be197a039c6950c8a1b3c1ef40718b5e0f82037c07100ea01bc03980af0e82088c0e884b487cf127c1f344cb89962b7425b45db917a291a2e1ca390dee1ed42e245a3948e0c1428f459d833e0e4c2f1873d0cfd13460cf863709a10ffe1ff8a4487bb005c00783dc8a671f646bf85328adf29140c483788ac721ec52145018fe214044618a3e82d703d413a81ed0a82319c0b58c5282ab055432c83468a9728c42d087988a8b074c1188a368a8701f403b89bf09ee1ca2287c7a30f22086a1e7cde3117e37921caca45053e21ea13ecd7f147a12742b885350eb907fe51c84a1079d04360578a39047e07441ca8091094a0ecc13e8877006204340d0411184a207fa086c11100aa043227dc81d0b3913c60ba835e89db08ec12944d98c2e1372191cc67094e114a109c3230d2903f60b480fd0d7508462dc827680d301a40518a410fea28fa034c2110fca185c0348a430146290410983990d9e10a43218a36898b185c3f2420390fe1242018ca39011200c40fa406984061de452380688987005c00882d88407291c24f8213042216c42908a3f0ff2080a25fca410c16190c21444af88ea16e2059cbe1146628c437380b2893b15bc6bf8d8a891f1fc421444758766024414085c2855f09fc157403385a600ca237ca3b19c6224c36f445398de24aa14cc4e10532224c67041ab946224242cd81aa889b1ecc2f444418466090452844298e0629021f0ca3b0f6e0dea1eeca470b720b8a1b7ca3f10ba0dba1bfca4308c613b20b3c29f02cd0d5e6618cd8841b26ac4d88a5283f719344244127979609fc2a08c6718de14ac5188cd5087e1a440fd8127016500be5218a45147600bc0c38189041a0b62017ca43148a00bc22a8a3c805f28ec523835703b200bc45a8a3c86af291c521828d06c210b436782b308de1f944438617147e24145238a3d08a60f0c52087f512ea17e451b403b87c2123a018c03100760d5a19fc9090673153c2ec4265948a117414f8428841711bc52341f1948e11bc433826480d308444b28a3700d2127c19388870a4106ce4328338832f0b8c523414d948a065c22e814d116902fe05f8a31017a02bc05185b100d229045218a3714660cdc51f818511a5046e2b484be817f046c51c80bf0146084c10881b3018e082a0d9c0a3148202fc2d88a330f6e113410881b281f71e4c48686770c8613fc18b81f101f6150c35d87f10c45082e5208a3f10ba242419f820b0c5e25943e1433f947e242442e8a410fea28f4438852912ca06a42e889750a8a0e4a105c85f147906ce51f8a33124621742b181a312ca0b0a08dca3d147e046c0578a311212130c42e80bf014629041098a450f660e6436781b3042225920d9c7c3036618c414783930fea13ec42086530d06030a0d9c4410c5d046e51f885d041602fc2d88a330f6a15b449184bf05ee06cc4fb88a50ffa046c32c8744836708440518a41017e06cc518806914850996522868906f106ce51f885d03662594161411b946615b43da811a836728cc1ee84c4832f0e6452288d108ba13640d986450f3a065c406411b898a248c08d867c84171bdc51b4203948a11fc1bc40bf8426082c101837f146202f4057826506c228cc49182b3017e28fa132ca3d06fe28c40578a33017a248c0518a410426084410585b1040629141cc8455155e1b3c521833f0f6e267c49f8475103a1f6c257877d04ca04d451f87f512ca131a23aca33124602fc51f443191b2291a19fc36108b20cfa1bfc0a3148228dc51f89e5082e1fd41fa431988b60c6219dc19f0726216a18cc49d03fd0c4647a8b0511e5099e321869c84c707ec23a87ca816b245c18c40a381460dfc05a415b8fd22272051ca3d016a0acc10982110146056c3bc877d0ece235446587e5148a0e643158617147e0a7c367813f0b921a3427881a282b702d410985b102b6098c51f415b946602bc0ad4263816a291410885b108fe0c344318865110e28dc51c85ff0f6a) (ReplayFast.packedGroup 6 0x32e52280cb055a28f206fc9bf08cd032e06580a90126291c06f83ed07e20fbc08680df07da02a406580e301d2291c182819c821b28ec099810d1472159c18288471465037e5238305148e019421780a90196038c07481a7093e168c0ce8a370c2e0f5451d864307b61342065ca450196115451e40cb8eae173410e8a33047a29141b081a50152024c06f8187019628f41d780cd042201ac523849f119e168c44a8751076d08465238383050d037e51e85cd047a10bc0d280df02e628da06fca390796084430b83d501be28dc3a884be825b147c2ed8a370c2e0f5409680de87b71d4421443b78c2e0dba1c1c1db0f1508f61828a46843b291410f85cd1182087451d8a370c8617343c88542843f115451e421d92ee115c099891c833b147c51b86170c861ea20c5c7530f2e106a099ca4703a208f2096c75113a902a651b8133147228f41c18a4712fe25ec37e8243015205cc52281750eae0e6415882ab033a08ec10e8069043d02a651f897f026625ec37e8a39147a0e0c4bb8173025a29140b98243076e062c0c081870a16145c2e6875b0f3e1b540d3891914621b2425985b30152019432343b786c20a344df82b307c504b65238a450c8628f41c1849f076e291c24f8a450c8628e451e838312fe25ec0c3818905b20b4c0e9823b0a3e205428d82ab07b6019409643b786c20ac4155823b0bb60edc23b43e3920a18c21dbc617148e291451e84c306161d041cc89bf07aa208a133c2b3053e0eda0fec28907660f8a099ca3d0706291449f893d147e04cc0fe8a3b0f76099c460852712ee25fc5228a3f026607f449e893f14761eec51e82670706230401684e500be097a293ca330b4e28da272ca3b148e128451e83250f6e28cc12f8059146e13943c882d311b6054429d451385a62232133c47f0ff22174085888d1466144c51b41fd947e28f41c18a450a5e0a7c3fa89050a8104ce51f8a3d07062914099852f053e1fd448285408267291c51f84a1147a29144bf893f12ee24f451d8267061a11dc30b81fd05660a7c34488cb0fea14ac4a4895112ea19fc51b8527005a17342ce868501421d643b4813283fb07f451b4541937e04e42e68185146d14be52381d1147a29141b0856f030e0b62099c1330a4514ae5228a3d053e0acc52384a108ee185c49f8b07076d145e36a88ff0e5d126624c86ba83fb291451e8a3b147e0e0c523802d0942099c23b842f07aa21ec30588c10c2e25fc4bb893d0a4e1e4432184bf0b9a07f434c87f301421aec192854d0ed21c8a133c93d127e28ec3dd81d3146e149c13385cc87c728f425983e30335099e51d8817137e1a143c8812909ee1ab4133451394761a1423244e98f3e238a268c80507fd0b3e0d28a47093e291451d85210fca0b643fc8a3f0c2e061c21686cf07aa1d3c2e88875059d13161578912876f28fc3fa89bf0c7e209a088c3b70221119e27b81fc87231fd4482884a8707291422a8a3c85bb28e43d98466821b024c2b4856b146628e411f81d103dd01c651b854f13ca0b72018c38318ce002c0188ce102e60e441c1803102e628e433b8791148e28f4522829f18ce134443d8a430646105c1c48be117be2f2c27d80710f6e0ba401f82630e02227427484ff0f222434262809b0219131633b826309f6190c4df85cd0fd61704262895e89d3290431481710a510e461eb839089a333846298173094e07b422983a6870728f41c18a3e81db03b449584ad107e255a20bc64506450fd651f87f513ca0fd420b44cd877a03d427386230cf90e9e1de80f50723139c39f867c80af1d4402b83a70c2e0e420e3c645038d12766d1852e8927368c32d44919b46124a239c7fb093911263fd8d8c887f1d7424e43e98eba36321f3ccd70dbd09d613a8cac87af09d4657400b84ea002a07ac0f5195d0ef607a800a871b1a84248427f84fe11221c4c27f0a8103b60768448864f1b3c22c842e81f703ec518431d937e1a42108c211148d0c4647e84d085c70c9c51b42a58d5628fa150c2a10a2504de09b8a3a853713a4522426b87ae28da038c071147509961f38a4284c707442a2423d85c6291a115c29b04d5057e4f084cc829b21f4519412980f6175206bc4a5071102ce52384a503ae0c2c1f440318166314c0f680f501ae0c8c3088caf025202cc06b8c5303da0c8c37280b318a607b406b8323148e224c0188767147a0534522829f017206240c38528829b314c0f683231482238c5e5827f0a2e11ca094c979193e0c0a086c09d0779035e51e8a45053e186a059ca450b8e1c9a018c0b30062099451e403181ae2f2c13f854101ea314c4d18611021a035c5e5827f0a8203d462989a3195e18443c8814d0166291c18e81d30dee1c0437f87730eee28e465b873f12f21c24115815f006104365198be10dce1a84317847312f100c65e5827f18a6268c65b85ab147208f43c88393147a23d418888f306821fe4252810d00622f7c3508bf717ea0c4c09482630fbd08ae41e883b0d25057e52281810e1208f40e980bd0b7e0a944108c9f148202540af822b1952290c41c8cbf085233543858ccc863b1edc2d785f4829b035c5e581270f2219dc18e412799c209fc2a080f50bfa14ac32686f70f0102ce06b8bcb04fe150407a8c6718de14ac3088caf071a035c5e5827f0a8203d46338c6f0a56184452381271466))))) (q (q (q (ReplayFast.packedGroup 6 0x198c38086ff07b100163c8806914660ecc048823f10ee0404013834f05ce07d402f803700ea1b0c0d086d50ed6001439d81e30d7501be0738677007228fc1868a3700d200843b787670ef2291c3b884950c561294172830906160b8c3a0806f01c60e64367890504da172406f8a3f120a282c50682e903461fbc346816905be0a9415988d71036151c45d836910f2195449d40df9466024411f84b5022a037a073ca3f0059038e219839881bf169406f406f853e02e2033c677147e0c342528a3705ca01a401085af0eda1d943bb8771092a28cc1ef82e306120c2c1d98091047e01bc3a0814d022a0b9c02f86c308b2019a068c459085d02fe51881a30d7613e4068862509b502d63d1879106cd02261c980b5033d00e652384a50ba5008601c802114860a2422a8a4703a215bc05f40398042290c144845505560ac40e780be805324342ba4021948611544268a4700420ac441785288043290c51d8021076628cc3db85af0512038c01c402194860a2401c80210782115401440218042022451d85af14860a2401c8455109a291c07382b1105e14a2073ca3b0f6e038e3308a370786205c0e987e48113290c22a82890072213404483c3078a115452380b309661342044ca430512115421782ab0562073c05f4021948611544268021056212cc52381d705b100865198a43095211540888a4308aa0a24201802101120dac35e842e8113290c22a84a9011228cc1d9828906ba213407182d3148d008651983b3049e04640448239020600845218455109a039c1698a4681cf28fc2d98a43051200e422a884d085e0f142de87c70c4228da071ca3308aa0a2415883e481bf08a411184410762128a05fc5510a5102a63fc820a80cb09fc49584ad107e0aba031cc9f146e1f341f38487196e244a02ec13f0c06068c2e088f0809b24ac0de80ec8093244c0de838c8073290c22a83fa805726fc34f4015947a00ac51f8a45002a0a7c48282b311d500ae2e68185146d005e02e86c2802b28fc00b8a39148a115400a897f12ee23040158a4508aa0d840c38189085e1b3c523849f05a604b2015ca3b005a1ecc361805f04bd005e01c8017002a02a40498a4712fe25dc05f802b0092090c11f8325147628fc02f80a91142226c00a8a450d12097a024c0bf002a0ecc52384a1002e02a404980770092291c0548093017e01dc00a80170942291422a893f127a074c0e881d7105e28dc51d829b118210bc03286430f221eec25b804d00b20b4c020853d0ea217ec214404d8766024c026860705c2009407d82b90081012610582d903de07d4185805900c6009414d402b85120ecc2508a4508aa017425889af049a220c0ea882f0092040c16982e10056213a05fc0390152225400b8a4508aa2c1c2b587370e6a15942e680df137a0f7c51886710b66291c1bd81d1017e0b3a06fc289002a0ecc522845512fa25fc4bb83250cf2017c36582d70d76214412b4039802e0054054897f12ee0ecc06f8a31137a00e40738a368073291c0548093002a291444687f901c603fc49f8a3b147e2c1c0748a3f120a00e2074c5cd01d205ba071c01701be291c0548015147e0a242508a4501e2038c26f85cd0ae6069421e84af0a2609c423b815110da0f3408940e78e6e05cc192805f0299037e51f80df0a9e28da06fca470152024c00a8a3f121222343fc80df0e6e1cd407385cd034a12bc4b2811f148a0ecc1a98977076a03fc0868169117e231c51d8557005a1a1c5068a0b12d9039e07380e301fe28ec3cb837a821b29141bc882f12ca174207fc1d112ca174206fca470152024c00a8a3f1212032c23a8a4508aa24fc58380390b9a03a406f8a3f02dd037e51d823f0e82073445a403987660d4c5238289094211540d284af0a2611dc4b2815103e621b401c83cd0052099a065c49f05122402053ca450059029645586db0ac101de0ea81fe802f005c0528a3b015200542f685f1148a1154523897f12f624fc4bb893d11821b0c148817f096215a428981de802f29140528a3b002a02a42f98093148e127c1d98289147e1a243fc885d06a100565198015014a24f449f86a914761edc09b8a36802b25dc5228a33043e06940528a3b127a24fc35480a90126291c4bf80150bd6127c39c82d301fe238200aca33002a029451d8077127a178c4bb893f147a02a449e86a9002e0a24523849f103a25fc0528a3b148a087c00981a512f6251c2848999029e10b4438886d078e029c2dc8a37147628e456986f70a3a12dc2fb87170e26123a053c1f1147d005649f80cb146624f435480df12ee25fc0548a33014a28ec4be893f147a029c00a81a500ee24f43548093148e25ec583849f05a60b642dd8355146e074c51c8ad30f4e14742f18a39103a28ec28484610bee282c100850081ff005c0098a450e0a23044a340df80ee234c51f40a7814a28ec522821f034a066c03b893d146e037c3ab82ab1479029649e893f01961aa40548a45148e25dc58380a5148e02a407180ef0ace28e40e887e50c2e1742052c5cd034a087c07f81a5148e291415980a7014a115c1b08555030e28e40e8852881ff127c0868a47093e291418587f906120b4c51f823b0e82259423b828d085a1b3c1ea874f0ba21fd44d3852d01fe21d42f585ef02fa04ba086c7710bb628e408682ab1479043622b88c110d5) (ReplayFast.packedGroup 6 0xb5c52243878e860a6a1bfc0d712650dd651c85650e961452013c027147908d63f2889b112a1362013ca3f146e273451d8375147e28dc1968a33047e28c43108597004e29141838528811313fc044823509150dd651f8a370c4228dc51c8375147d0dee27f88c11386122c04443759462166c2cf854f0fca185c3cf87e30c6e13d43f6414f9ba2053a1b0c94314650ce62278433085d0bd60f08e32832723240c9424f9462164c3cb82f4829f37140338dd71c8a290c71a8a41100e22cc2c5824f029d0bc66b98dc5131224b20c0ca4508ba060417840c7818e009a179c05f0d990bc6259836480e701cc34d42d78bbe18a211ac4ff0cf208d2152ca310b360bca0efc33303be294a147c243002d091e6338246849f378c6f286b70516232419c8294848f314c25384c4848b061c1b042358cea022210dce3b05ad078619882f0838b0e24191417d87ae1cfa0a7c57b1006160471c858b1c96397c0f040ed83fa0e5c5228387196a28e424382a519c607146b582b51476060451e837f147e044c3148c53096211741b282ab04761f5c1228bdf01da03d431184e1087e091c1278399086e08d41ba8243051e18046fa89051cca0dec3f2814f1b76327c30b83d5078639141a58ca91c6a395436e806f04363744491885d0ada05f41a684bb0c3907160fe8a45147628f414f861a82fb28e42b689f70389001e3d88006829f127c231828905b205f40a7839b08ed0dfe1d88a4303fa28ec522845704160c2c51e837f09650ed60b18538876307f451d81db03b2290c5228181053628f21d6c85d04b50e5e0f6864518a60e5c5ef41bd837a01920e2ca390ca207140e98404871b397421a4383886a0e0a1c3ca3b03a219aa1c1c1bb05c50dee51e81fd146628ec12280af148a0c1c0c0866d08ba076c45a436b831603821a8c74909190d1613f8294867f14dc0dc41fd947e28f40fe413d827a26ec1424037946602c401b41bd837a114a19cc27f0bce1b8a173c27f0381078614581e085c709fc14a42e19bae08a448141c781da06f40e3421b8af203842c0821a83c30b8414a413d827a18f40f0869a85c3111413f42c98b160b3c1988e44839f38e4164417f839e05fa0dccde903710b16162858885af0b1472742cf8f8a1622164c7c51c9d0b1e6ee8dee857b376c2be42b99bb637ba152c3bd0ab1002e005855885230ef4273428d8016139a145ce870a7d06ee74381ba84ff3a1c1a240e3858e038a138c7910a9101460418050801b00343e440a5914e029206ac0d5148107fe0ff8a368423084451f421d843a28e2093c1271475007e00f8a3680230044518426f899628ea03bc077147104a62db81288317062c51e41c7838e24aa136c34b0af507c635981f081ab1fcc4da84c6813b03540834051813a01420f8ca390dee07c2133c5af0b62021212bca311212152a016ca45147e00b451e405d8b9a199c02e424f88661144216424d91021684226417f82fe1b720afca0b02bd092e13580111139019e6e8859100ce376a11ecdd10afa376c6dd806e80cf019c24940d387d60f3c36d86e0803f1e4404b809f0a0d007600f801d01a508a604180970775006e04e809f0775006600c801b01a5087e6b585990896124a0afc90b02bd08763a5828a8437201c743865c8423151c430873283ff1d5431e83f283fb291401641f38a663712026cc6f009907c6337877e83bf26ec34a4179996e05e20cec9270925064e4928162831724c40e74183894e018a037cd7300dd05fe253891482f324540bf414d922a0e1a08bc19314a501be224806e8223245c08840eb8b7214a203ec6c1148901ee3fc88f9060a291a012ca47093e147a008c07b00fa062a007ca37031205e40c18c5303da0c8c33d8c6703e207cc0ce8a3b004605cc0998a39147e2734008800f120a19ec0c48133146628ec3c880250046168427f87dd022e03aa007c10d1aea06240bc818318a607b4191867b18ce07c40f9819d19c203d40ef84e10892002c27382bd08e636ec1a58a3b147e27347438e6502e628e40998025004637d40074011829a065c12181d30b19003e5198e35148228f46bf83b304f2073c04386410022003c006870d023e092a08bc61f022e0cfa0f9ca3b055e255c5e586af17c107c6523818902f20094011867b034a28f451d865f14762b745068a0b146e28fc4828a3b0f2205cc07f8817026e28e40e9881b10c61fa425281970fca0b7c17288f9097a063438781ef8d360c4c152833283c71c3c388858e83bf1cfc18181731941073e49c8719093906762538915033907364e486ca833b129c6708a3702e632dc0bfccbf00c505c642e834c829b28cc1d687aa809726fc28886bb0096068a09fc4831ba2375a099ca3b0b5e1192097ca4502e218a2096c2430f6607d208fca3d08aa07f208cc62319420c0a08acd7307d104463c98338802f017c00b410d946228cc3738bcb17c233842538c53146e111c0b98cb6820724bc520410193ca28fa07fc79104d903ee0ed874081e335d422540e98486086a073c8670a41038e164808705d9034e0698a3c81bf019c24840758122213a037c49d00cf35fc6c3403794660ebc13c4005800a07445234027946601641374005800a019c5234005800a061c0c48528800b039c01c8a3f061a01bc23f802106d228dc52384a505ca19dc3c88953000a)) (q (ReplayFast.packedGroup 6 0x28dc2a782f901e628c451b879f004e291451e829f017e28dc00083f5146102fe52084390a321afa04cc23f146224243cf8a450a9e025c041809909f202fc06481c904ae16cc3af8307069e19ec0c4808b081e066c31b894a81bf28dc518879f147e153c00088cd02d2037c0bc87e281e7009c42f8a3c8093074c02440ef946e28cc51f832c81830b141a240a7851608c414a40018002291a04acde31bca0fac1e7846b1192230c4e4896c811f375c1638807083a200c1628657014d003e0d6800e805b0d2c3e6836a80032914000802d1476009c51e829f0c35013e070834a800328dc5228027000205cc0278a41011e076c0ec82a3147a08ac07d80b8811f013c0008095156a023c30b8470811f009c5228a41087228f414f8519011d02560138a45009e290451b800102e628f414f80b90312061c1698520811f015c51b8173004e291414f83a90cb228c43cf8a3f021e24242a780b70fc618dc047862b01820ff40b484dd02ba05e426086a50425023e51b8a310f3e28fc2a787e30c6e242424f84ab00ae13bc0b28283011e025447e40c19462242443180950215023e51f8863028e0ff2027c001146201c451f4011869625341b5400f92b60d2a000ca3714621e7c5228057004e28e40278a3b0b4200040278a3b011d00065208a3f1212153c1608725002203040e981d51016003c2dc82d300020f2c26784c9126e03bc12a40c1947e19dc2528a37116e0c34172829702d2137444e811d032205240d18a0b141a1da431e826107e627240a18116811f28dc518879f147e05b4484854f0495013e51c84a5146e28c43cf8a45004e07440ff8a41087228fc484854f05ca0c3426e8a3d053e08ac002839907521e240c481870e8203cc22d844f08f60b4c0478a3309020d5411f80c106da013c0fa40f3946228fc4848a4500ae009c2ca85c701e6146400e41ff946e28fc4f2864314621e7c2a783f3121228e40e884a5148a0b0c048823f03ea07fc290830d06160c2440987410ebe0322161ca37147e0cb451942978fca039c49b428d85ea38d2131c3d7051906f60de83d6809b01341eb4063829a018a067c7af05f900264908008816f02dc06786c8817f025c05b80be818f08fc06341f381e207ca115c3090455072651885950391093e12e8873054906ae0a787e4821f28c451f89090a9e219426e8169021d05e6518879f0c7a1a3c2ad81a2821f28c43cf854f0df6043c31e87490e59043e51889090b36043c0d5414f83b2076c15040f3946205a442240dd94721bec19e406594721efc2e2888903a624d200ec40d15960982001c01d0036000a02bca4500ae28e40328a41004228f2053c2f303760b9a032c14f146628c41db8a3b0b2628fc5218a47148a015c51c84a1004e28f422a829f072a09a433b86cf04c618143db827708ee219c30b8065058603cc02f834280cb015c5e48a31029e28cc3068bdf00ca0e241db8ce1074e03d439f84e11486009c51e839518a60a5c51f8a3b014e129c0bc8473049e09a43678605073e36ec1758c67196e111c15e893904da125c7198e471ba203740708df5100e0aec2e788b30e3e162c17981bb05c5037606e83b7948e290c52280571472074401385c7147a11542b7818105b10e0e42682d28697201c20e858705160d2c14a434585e606ec1a24351900608c613f86b1062d0376521878b146e074c11840579486291c24f8a3d148a009c1a88a31147e242402b8a3f146201c202bca41146e059c2a78187001e037402b82d886a328c451d8677130228da1a5c8b305e609fa118c14f146628c451d8677046106f61c481bd0389013620b864500990c5e72f89b6837739740dd42f39cba26da15ecd7508910a2e732828a854b124415e429986960af2148c9950af109ae4ca857a84bb12442bd4245922a11b211ec5330925087e2998dc68363090c0d882f2838f18ac51e40738e5e01ca0c0c245148901261a88a3680270124101400d8026003202dce471c76392c72f805b0705053e51e814f147e290c0138a31092e2904038405783b6076402b40dd946228dc3cf89090a9e219c431886501ce21640e980dc80af066c02b892882db28fc4f288630f0d03763f184c90c6e1302067c0cf01b9053e5238a39029e291408fca43147a032c23a8455109a047a0a7ca3d1486009c24b8a41146e0fd451840df947e153c12e88dd05f1025626084f30c3d019e36986d7093101960e381c4804f28f451f8a37139a291c18b8a3f146e28c43cf86210a9e245c01381d3147607440ed81d914721214032885d054a167c52284b306f6022422a86cf012a290c28c80fb13ee00041ba84c10c6e103c31640659ad6291c5e4831718a60194013846f1ae60e2407a8a3b03a2046414c84490522338c15a843f01be28dc51c8487147e28c43cf81d304d638d465a8c9f03b2076c310854f122e08f4152859f148a39940c084b3048e0dec044853108aa1b3c04a8599043e14640c480fb00ce010400082bb1b761d44260814f0c6e37d4207852311de23a41b9868102da138a18bca37146228fc2a783b7062d031e0638a32877b0dd431643b7946e28fc51d862b076e290c08943b79476009c52381db03b229140ba829a81a7034c23587af0d950ed66bf83b48763172c188439b88761bc21cbc9bb0c11011625980450ddd009e523802685af) (q (ReplayFast.packedGroup 6 0x31c0038a3f1c6a050c5204147847e0744195850f0cf61afa0a1c0bf0d4635ac6fa8c67148e07443b8830b06121d043eb823f17be105c07b40c7818e291208dc1750c5228f2063c0071482031c0028a3c818f28fc0a18007012b29040638a3c805335ac458893901c2201c71a858114821ae40148094818f291c0e8885d120a02fc252877100420b941858309069a1d043eb80c70732090c11f892305d21b3c33a81170d52046c43c4143948a001c5208a3d147e38d46b58df5017e319c3158c53094e07b419180f6822f241440d87e912e903de51e800519c618ac62981ed0c2a0ad41eb80211afe291c0e88c9f0ee21f946dd830306160c24270874101b610fc458839900c60f4c35c83871c8a043a003c007148903d64a18a33147227dc32c856506ea204431a40f38a9a28e448287bf10d622242e284ab03a623f4073855d0fc903b637982de800f001c520862b147900a64818e451bae0cc408b4007817e28fc71a8a41000e00a452080bf147e001c07b8e45066238d46fa8d6b18ce28e42438cb50016314c0f684a708a603d408c855f12862f84064838b087e120c6dd890510ba255c079806f04da160451980af13ee196451e8d7f08aa1ae40a1881f100e0b3c145829504fe0bcc0e788030a72327c02780ed01c500a652183311c8e120c42e8a471b7635ac6338a39090e32d40058c5303da129c22980f50232157c6fa8a3d1afe11540a08ce311461d9c505876f0efa28343e9802910ba319c62981ed094e114c482835b01920abc5f08bcb124611e4344837a80530e2c21f88b1028e24e4136834b103e240c0aa86b9193e1dfc4a68913048e1d2c3a38957179604f45f080290dea0b7a0a3c4211b2636542c189890776215420381f106e905065218a3d08aa35fc1988e470906291c6b58c671472121c65a800b18a607b4253845301ea04642af8df509c210fc0a0826d0696207c39083f7193e102432481fb0f9a0bc20a0cd6b18a607b463384a708a603d408c84e11162217451c8487196a241403787cd02fe03241578be1179616a423c802905660dea071ca330dce2f842538c531472121c65a8d6b18ce14c40f381631796364c6ca84ff0f3e051c0db81fb0282038c4e141478452365412d83bb069a20d41ba87110641050e51c89f7120608a400d837302221de420f41119ad602fc6338c5312862f844ab84a7196a338c0018c9f122503de6b58c671472121c65a800b18a607b4253845301ea04642af894317c203241c5843f146627dc32c848310ba36ec4828df5193e013c4a6806f04da03b406f40f39472129c2438cb5129a327c48940959ad601bc35c809481db338c45187670efa25041ba889511420b7c37a839c81bf38d42c08d6b1afe1ae451e8a410a62000c40f8807069622cc72a8e570b1626a4211828b13120a540b1827f0a72037a04ace350b0229040708807069622cc72a8e570b1626a4211828b13120a5448180ec800f36ec6b580bf18ce28e42438cb50016314c0f684a708a603d408c855f147e38d45208df51ba2327c324838b087e003c5208dbb147e38d405f8a390cb235ac6338487196a002c62981ed094e114c07a81190abe327c324838b087e37d46bf88b101de338c4518add003e282c33b876f141a001c7228331023a1ae44a68913048e255c5e58be117be13fc08880f3009d001e51c848718a607b463384a708a603d408c8cb5193e19241c58d6b1162002c2af843f1bea001c4f6810f0d722534489824712ae2f2c5f084fb09fe04440d983970111001e51c801f090e314c0f68c67094e114c07a8119196a327c324838b1ad622c432c800b0abe10fc6e88df5083e03dc3a383bb012a24e414880e100320d2c35c8007129a013c519413f881207ec2a9400f948e290c24f83311c8e35ac51e8d7f05121c84458886f081207ec2a98989001d047651c86591ba212741528581027e27b44c183351222047209fca390cb2374420f80f70e8e0eec08ec095120603846eb8807022f200c16781cf0689043e6e8849d054a0062077ca39090e314c0f68c67094e114c07a8119196a327c324838b1ad635fc45886590016157c21f8dd1120a37d43e686b900de0a942c080191c8a0cc40778913048e255c5e58be117be16542a784ff0f3e1efc02785d901e7260c2f2832481df35ac6bf86b9147a14c40018dd70572201c167828b052a09fc17981cf100610946f18de50d6e064c29b404f894e314c65a8a39120a319c489824712ae2f2c5f085950a9e13fc3cf87bf0bb2178437e40199ba203bc6eb8903003208a44878415009d03be2c08dd10572201c1a588b31caa395c2c589a908460a2c3c78351052903b613f8dd701bf122418b40db855e255c5e58bdf015e08541af82b100b2036c26940079caa395c4aa8359134a13f436a850d04b2136c42981eb04020c3c00340039206000c0f940c7946602bc06382148193105c6338c53094e255c1ad40878bce0d643ba80870daa090c36240bf81da291a05bc81f027e0b1a04cc64b0d2d015e4cf81fa804f39141a54001948e00045228027147a0a7c30d4001948a28c451b8a3f0a9e000402b802701e61e7c484885d147a0a7c05b8a3d146e03cc0778a3f03a2026405f86170fc902de51c865900e2290421c83a90172146405b818901be185c0d540bf800228fc42e8a311212) (ReplayFast.packedGroup 6 0x644278404b802a012c51f8d7f147a120c6b58df5017e319c62984a7022607b4191805d1c6a025404b809b06b2018a02eca3f10ba07dc0c289e50c8626fc3a7805d0c96052417b4015809628fc51e885d1472250c51980af002a05d401f80f502ca13b4155862b0b0a049452040159b7628fc2418d6b19c602fc6338a39090e32d400582b50096250c5f0804d082e0464270843f146602bc08d806f04da35fc35c8df518a604442538957103e201c20e80cf017e319c4a18be118a6255c51f8113094e28cc0578a3913ee32d40038d7f147a217424189051b7637d422a8331002a38d4167828b038209fc17981cf100614e464f891301c5033e72280cf147e044c51c83a300ae28fc241881f1bea0d2c04c8e34819f037c64f8912802b28fc48281f7002a06143fa89bf02720c42025c04b148d02d627e86d50cca0522025c04b019e2912025ca45147a012c01080b48097012c0038a3f19c602fc42e89051b7628e437d86f9072623ec091813b072628fc42e890513ca1d3c4758169110a07ec4a283b0827738d40a04123800e28fc42e8905072623ec52089e511161d3a067ca3f147a21740ba898f148206140618871024a04ec0b7404b99c628f402580210169012e0038a3f147a290c22a80bf038636ec02580cf1c6a0502025ca3f10ba241452089e50fea190c4df83a5098e012c0b8897481b714944ba80db146502d651f885d03a2290c25082e50f1a29043fa8643137e1d3c26388a9005e1aec05a84fd0dd20572067ca39147e070c42e890513ca1fd43b089bf0272033c51f87f5120a27941b788a9137e190c0c2885d0566206c4608311029225140fd8618819f25d447d88ad03f626ac49080ce809728fc3fa890513ca0dbc45388a9137e190c42e85d10186061451c82b307262304091804b02921e6c38a86190efe1f0410641918b661f54519418f86a639120bfc4a706b505b628181a281d328e4319840b01d104ee5228a3d10ba1fd448289e502ea089452386691466248c23c817f148e29143fa817510e20de409d868902d905fe52181f7103221c451e4179947e1fd448280e710e203b20a3c1471489049651f87f5120a27944ba81250566263c31d84290ac628f20b8c6730bf21c820b7ca45147210840b280af06c200ba034ca39017e1964090801708b2170c38e4017946601a452282070242116422d801711c905b65228175002a21ec01782b10556085a08dc41719c6046a0b4c9bf147e279448287f5104d05765228a470e4228f206dc66901b5017604d8097137e28fc0c289050fea0c7409c85cc800f057402e8a45000e26fc3218a47147e27943fa8169085217e43908a3c82d3291c25281d1020228f20b2c22502ea094c18f81dc82bb017436880071472135c5228a47012e026c0fd86e90e4228f20a3c4551169017602e8147000d052627e82a8828f291c0e88a45094a28fc51e81010226290c1a38301098605441858741053504065238a450a421f94185830907aa04020a1c90502e1049651f81850e9e24143fa89c682031d041cc405d800e26fc321805d020228fc0c289e5120a1fd4089885d04b6290c4ba8117147a13f436a82b30c9621ec34b40b5937e190c12986d90d2e19ec05a412183b6076410788b482371f34237825301910406003809900b9030e4f289050fea18e204cc9bf0c86040451f8185120a1fd442e825b022e13f436a81c70131017602e8a3e80ff1734188405d80ba291c05f8a45000e26fc32189e5120a1fd408984c700e228cc019839102ee18c40d181b500fd00ce521849f148a0acc12f8a3d00b20154536872108aa0a2420c8181006501fe5218a3d0e420a241d98419024a0bb40c74071920a26fc3fa81390c8627942638113148e28e43df85a900e2206c1c9864b11fa28f43298721043a035437486bb09fa143410280c309b501c651c85a9137e279432187f5120a291c0bb8631034615340388155147901c651c87bf043a048415b405d800e02fc0a3805d000e02fc03f811b0c5628f202eca330dce2f8400380bf147e35ac6338a39090e32d40058c9f04ea188c2af84170c920e2c21f89bf0c86129c6fa89e5120a1fd403881391796080c4a6811500ba24144df87f502720e7c0c286310b9a206c188405d80ba18ac51e405d993e07846e88c5308be03c411e82a501c2201c20e814303ce338c45187670efa05bc02e4147823618ac51e41439ba2087c6eb8dd110060b14145829504fe0bcc10d82cb1325046e6b58c671472121c65a800b193e09d4311855f147e01c45e581c50c920e2c21f89051b7604040f08dd1137e190c6fa8247129a01bc14c80c70a62338c451876714161df450680510a46012c34d82010e9a0ccc1c888df0821031e7238a431ba2291c5228d6b03e6375c15c8807083a161c145829504fe0bcc32b88030aa61c8451e407f947e00ae2d68a39137e190c4f289050b521734188802b10c6206c2e5807f0c6225ac44481a2800f35fc0a180bf147a001c5208a451ad6031c51f811b01fe319c62981ed0646120c04b809b0fce1a8c71a8df500c5036e07f80af028d018e52381d1148a12546718263056a0f5c3b887e5193e36ec185830909020c0c3a084e10fae0e6406d843f048208cc1e9806305de0e1c03786b912063914136881f0695050e52280071482050c0028a3c8287)))) (q (q (ReplayFast.packedGroup 6 0x291c003800d017208ac0098189030e03ec2944013801635fc00388251b2a02fc6338a47147a217c62981ed094e114c67184cd0ae20f5c08c84e1103a206c51c88fd090e32d46dd8a3f1ba220c41598df5087202e411584970a3206240c380fb0e82327c52180b505a60efc3f28521034e192430b84ab033e1f3428180e909d6062c49887e7073e38d413580e1004d003651f8a4102260614521819f0cc215bc0d482bf0019002e0058a3e801f03ec01a400b8016001c0898a43147a0a7c22a82690ade060415f800d930e291a005c00b147a001c52381d108720e640c481870a51002e0038ce31bea02fc51e800d0ff2003c51c87bf18ce121c65a800b10ba327c13a862309c2092414f84390052290c0688e451ba2217c28c8c5310d603cc05d801d03da042c6bf827d0fce36ec1cf832309d606b43248e350059003e14f8439148e0344200822b1472055428c8a33076602bc5238399085e03ec3a0844f08b61f9404684810ec6041c1478898801b28f400680bf000e0a7c21c8a470052290c068822b147205543df8905073214640c4818701f61b2c079801d01760b4c3f286bb0bb6185c3f781610956035c16f817b0a09003651c800f147a001c5238497148627dc32c8439053e10bc22d844f0732061c0c48a33015e146448283b3029e0a84169801b0fca0034046840111f2120418a80130ec608d457881e9020d003e67180bf18ce2f8402684170232138451980af196a291c51c8487023635fc4988645099a11cc0038a3d094e0bac6fa822b193e003c6298957122614c4483819d049e291c11580af08720e6407d80188053291c0b3818703120b4c0144027892e009a014ca470456127c0b381890bb5006e5238253000e227c0aa888b11421f9416f88110c2e20dc41c87ef0f1a1aec3234019948e1f9430b822b1b7610e424b8399148639143a08019001a20a471a4013948e08ac21c829f0a3228cc1cc87890312061c07d8741089e116c16987e5001a0234200861709020c543b18273018a042407e81b0801f010c2764007948a291c007801303a2001c1598a3d003628f40098005001d006e5208185072606a419b8a430ade14a2003ca470026001c00d8a3c800f28fc52087f513ca07444828007137e0c3406d401b802600140074013948e003c0098a41030a006c1598393147a06a419b8a4308aa15bc09082d88037291c0098a3d147e24140078a410fea279451c879102260414321810300a213f43748720802728e451f801310ba02fc51e8c67193e09d4311800f10c621942f187b30dee121c65a80070f2217d40a985a10f7628cc5f08bcb0dce105c0ca817f04060e2c4a68dbb1ba235ac6338a39090e32d40058c9f04ea188c2af843f00de0a6451f801f0f221bdc31b85230e960eec3d985f50b422f2c0a98be1094e291c6fa862b18a60c4c22f839f00c635fc19b8028802702fc0078a390f661bdc2438cb5000e319c009898f1036314c07f8a3d1afe129c33b87910bea07b42298153049a16843dd83d7023228cc5f0835b179618dc1c586e7062612e44a68dbb147e0e7c6b58a39090e32d400581ed094e114c1eb81190abe10fc037826d0f221bdc4828df5193e148c3ff845f0e96006c3f787e704b6031c6e880330051004e51e800f147e24141ce8a390f66291c0aa8013113e228437e40139ad628e424380bf18ce001c51f89050a4a003c3c28bcb032a32d40e28be114661b9c0bf8c9f0026253451e8a471afe1ae46dd81bd02320e2c037805d1486002c2af843f1ba2032c14c8c9f148e290c22a83f7093e1c841988e47147e24142928be10f0a2f2c51c8487196a36ec6b58df5094e007c09f898901c2201c20e85871206375c401865700b606ec16581c10a6e09fc0b1838d08be396462986b102ea0e6c71a804513ca184c0bc405d817e28e40078a3f120a0e7400388f30ef628f46bf8d6b18ce121c65a800b0f0a2f2c0de81c50232157c292819517c228cc373817f071610fc64f8013129a045435c8a390dee1ecc1978a3f120a37d40e180331c6a291c31580ff147219641a087b30dee36ec51f810f1c8a127c198828908aa047409089f303320b9437e80bb01f2024c1d040159bc637941cf88c3026a1ffa007ca47148a005400781d1147a017451f811280bb290c1a38277098605441858741028d005652280bf1ad6001c51f8015001e074425280e7120a37d463385210fca0c2418587410fae08fc5198bdf0a4a105c159842707aa129c71a80f6801f291c0078a44809736ec03786b9005f36ec51f80e105720b841cf400f947e00bc089800f0c5628f2017c00f02ea290c017825303b2076c14d8a3c801f28e451f8905001e012c0c287f5137e00cc09c886300fd012e67180bf002a28fc0898dbb1c6a03ba019ca3f120a06144f287f5137e015c08b813900fd003e6b58ce3017e319c51c8487196a002c15a8c5303da0c8c1eb811909c210fc00a8dd1147e36ec0038df50066327c32487cd00de0a640318531048e2f2c2748e35001d00ce51c8a3f120a29044f287f50c8626fc09c810300ba01c40258a3310c600cc072863102ee05b2031ca430662391c6e88a3f1b7635ac6fa81f3011e04fc3908a3c80bb05c451e404b947e29044f286430fea040c4df890512ea01c40198a32802b291c5228a3f10ba001c00a804b0cd2) (q (ReplayFast.packedGroup 6 0x38448188071bae00aa00ec2c9003900ae401802a8053161c4b9802880132834004402b883a195c162801c805322cc00ec28b003900960028a3b0bfe16ec00fc01104dd0076179827f0529005e51d85af0f2217fc1f04015946602440028a3b0486110c3c14011800a28ec02c80ad0cbd003e48381f30a6a240a005c07901160272002c005147a28fc008862b0225001651e8005148a36ec51f8011055a005424380bd017e319c62981ed06460f5c00e86e70016015c5208a4700721c1c1828c9f003e32d43118d6b132e10040078ce302d619241c284e10f9a10fc08a806f002e121c52280571482327c62981ed0646192400f8ce30f9a38d404d809706b207ec04f84a718ce19ec0c486bf004a1e7c7228bcb048e14c407881f3049e00a43df85a90b5a00d4098402997c2079c29c82c70576161c145829504fe0bcc16688b2802f0d941cc845b0d4e1af2005c01d147a00145228a3f002a004432c82ad017a291c3838305132e2414089838f070a00e4200800f002e2914002801d148e1c1c6b580bf18ce314c0f6832304c60f5c51e8a3f0022044c01c86230abe00542438c9f196a19241c5843f055a003c1828401017a265c1c78dbb0756196433d8033005a37440d6800b19c61ecc1078209126a0dfc290804f0126126c4a6802b0c1d002e5228005003a291c3838d6b017e319c62981ed0646098c1eb8a3d147e004408980390c46157c00a8487193e32d4324838b087e36ec156867b006600b46e881ad060a06240128e45094e1f34037802b01c22f840148a45000a007452387071ad600542438a3d147e00440898c9f017e314c0f68323007232d432487cd1b76129c6338be112ae244c29881f31bae0f5c311838b00de03c401782630abe10fc14c80bd055a0c144cb86e707561964041874b073e25cc20e800b037214dc0f38bcb09d2036471a88b30b160a2c14a827f05e6105402a8329101e024c1a4402992ae0eec4898d7f0a6207cc0b18dd70a6e25cc0dc8028802f0d941cc858508b61af41118237063e0fe410c87910cee005c034806502a61fbc47388ed01d900b651e8005148a28fc0088a4702260ab40078305080200e405e8997071e0eac00a865913ee250c0168ce30dee083c10482dd0a42024c24d860e805b28f40028a451b76007452387071ad602fc6338c5303da0c8c1eb8a3f0022044c01c8623002a121c64f8cb50c920e2c3e6806f030e062433d82630abe10fc48282ad060a1b9c25383ab0cb202f44fb848310ba250c04c8031009e09b45f08e351c8a35fc29881f3103e0aec01683bb02c614e44b9800b116606e42c5827b05162f2c14a854f04fe18b417980b5064e021a019c659073e02d44e289bb064e034c3e080ba805728fc08980391ad6291c1828dbb148a0ab43df8065005635fc1dd8e350d72012c48182bb1bae00ca016c3750e561e3200eca3d000a291451f8011055a005405e80bf14661efc01681fb00ae29045238039060a0a7400f80dd132e1004007806b070a16b401a801d0cf619d4460864b0b0a0e4c22d87e91086088c345804906cd00b605f8c6718a607b419183d7094e2f7c4ab8245002a00445198d7f0f7e098c51e8005148a36ec51f8659055a121c05e8a47060a0a744cb85a91ad60e3c2d681130abe00e42008c9f001e32d44a18065005605344898dd1077638d41c5894d0ae201bc35c804b0532240c15d8dd700660d941b483630b0a116c1928e45011204ac2868bcb073e117c4b98163005900d64b3896101020c42019ca450cf606241748359073e25cc167828b052a09fc17988b31c8a009633088cf07a20092018ca4705f628fc15684550062270c05a834d0e562b441de4011800a28f405f83ab148a0ab45218455030202f45238011060a198424f856f04ca0fdc3908157119e0e0428f806d02b20f141c7803a8063291c0e88430805b0cfc0054029883a002e32b800a802b28e401c8004801f0ce4522400b8182162c14680a6800f35fc35c4005800e28f40058a45053e28fc00780050022044c5214011948e29140e8830108aa130c18583fe801f2914523800f0016001c51e829f08aa15bc0c0812105b1003e51c800f148628fc08980bf0cb2291c522800b0f2219dc3d986f7000e028c21c802d0856088418a805f147a0a9c14f822b0476225c080830b095611a426a400f9482001c5228439001e09a451e400f948229140038439017e002c33b8a390f66290c016822100be003c4a189411466024c51e839904120ecc303400f948602fc00580290cee28e43d98007148a290421c802d017619643658e451c6a121c65a8c6718a607b419183d706ae1e4425386f71b7628fc0188df51ba2327c324838b1afe00445218a471482291400384390016028c05f867714721ecc110805f147a0a7c1cc800f04560ecc217889704121f94227845b011a11f42408144802300545198bdf0b8a255c13e8359122606b4008402d8f4a0342014c00710be28f2005c00b1489009e65b8c6718a603244ab81828037050c51f401380c2246a007c22b001e053a006c2d105b5002e006800b147a001c4198831103620ac42f801b001628f4003885f001a20cc418882d10560acc21c8519016a004c00c401b948228fc0c2885d0c960b7c05a801305ed00661d68a3e802718f442b400d801628f440e881b0566) (ReplayFast.packedGroup 5 0x28f401f807508aa0e0a00dc37d005500661288318802b21744d34013866e0cea008c003000a28ec07f86770f2209bc0e986ff0e020e4c2528a3f120a2174499839d11160b7c3f487bb033e0a4c5058a3f120a072c27b801900361d4430b89dd05fe01ca001c0051476090c3db802f147a004c51e8011076602440198a41000e000a009c475094a02441d98011134216e400a80550f0604b4722804700260b4c01e8025025e001451d81fd094a04b400983051bea0dc43db8dd11b7633843d98c6717c2105c0be84e10c8a0e9c07f8027131211cc0d683990fca10e41e18d6b1caa008a012ca3f0225008e6bf8022803b104c2dc82d3063600a40204007894a28fc42e812f05a616ec20982810ea20d7445782de800700146708a3b03fa1ecc63387b717c2105c0be84e10c8a0e9c51f800304fa35fc6fa8a3d0486268402a805f002212940198a411c6a21742418dbb0f721eb457780270f2204a40c5826d006216047228007141604f416f87510fd2104c2dc852905ca06a4108819e800f001451d8791147e35fc6fa885d1b7607f463381c3005a04f408682df001e1fa405b86eb100e099c45986410039000e01c8dbb0e0e35ac0028ce1147607f43d98cb70f6e2f8420b8c9f0c921b9c51e82ad060a17741d9824301221cc406c8bcb04060f9c0038003147e319c0be84e100de02dc32283a7087e120c08a825d0162021442e84cf0f1a249408683b5004900c651e8011076602440028a3b0f66090c03b82d30d6a0b7c3a88041016600a603c861703c900960198a41147a001451d87b70486268402a80b1010a190451f8305099e0ab402f84a51c6a120c57780ff0f22006c01280b50daa168c01484130502161419381af079221b4722400b80620ab41d780b1006e08bc0158757010a25641e5844f070a002c23e857f05ae1d8c1168227006a068201cc0331482090c51e8031000a28ec3db82ad075e02c401b822f00561d5c03e808512b2113c1c2800b0bbe089c0d083cb08fa15fc3b1822d006b07e40df4029857600a2019ca3f10ba24140178005147607f43dc87ad15de0cdc0fb815f0ec2061406187f513ca1eec19d839306de0bf40e588a9014a0bdc4e489b90c9e1b2405082708063116c1dc402f805e047a00ac243000a28ec3d9809100ee12843db82d3050e075c0558014805f28f40178021148100be5218a3d08aa290c1d980910022213416986b5147e21744f2874e805b28ec2f487bd103a2742015c89100f9008e037802a801b28fc4f286430cee291414f8a430e420d1c4df8379051203540a8814b00a61aec16981b50046003200fc00503a6007c2dc402b8d72))) (q (ReplayFast.packedGroup 4 0x68c2a68733031a231403385d703bd002e16f81e3031a07ba004c011001636ec51f8007012212940018005147607f46338ce1052604cc2d085b717c22f2c20b8127147a35fc1d980090026074c37b86ff15e62274499817d02161fa46fa84e105be09f40f1800f007e005409782d2802b00142ff8a3a801f33840998be1082e319c0be84e11ba204340138313120e003c15e818b082a243c1bb82a5031e023a009c00500061632008c00b147e044a005c007023d00260028a3b052604cc2d88278800f001451d8677000a28ec001800915ba001c40e881b026d001e0028a3b0022004c5208a3d147e002c01f885d120a0e741a080068013001451d81fd0006005451e8009147e0a4c2da85b70036206c1c9889d0352195413782d50f2a0064008803f147e217400b401b947e002c0028a3b00060a4c482885d147a0e74008803f147e21740028a3b11160b7c3a887e90aee0072003c091000d006614280a50399005e16f87510039002e00280110026290451e80b1055a0ebc00d8757019a00642278385079615fc11c800b002d00560098a41004228f2009c023147e21743fa82df1116223c04884a5115e24143138315030a001451d8337002628f44b78393034a0ecc00a807b07ba01e445c835c8047129451f885d0fea0b7c45780111486) (q (ReplayFast.packedGroup 3 0x140008a3a800b28c42d08793147e153c38d4003800628e400281728007291451f8905000e001451d80090dfe1c041c98af303a628f40018a330b5e19dc18681331416283425281970bfe0b9447c830b06120b5c07f85ad02b6002a003c005147628f40048a3f0dfe1c041c981d3022629044f287f5120a290c003820b015203fc00689bf12e900260028003146628ec3db85af102d001e521834702a221ec158882f05b1000e0028a3b0cee001c2528003000a28ec51f89050022002456e8a0b141a28f423a800f007e04bc075400f81fe1e4440b801f0dfe1c0449982e5061a0e4c4d3800b0fd21fbc09b81cb09ee) (ReplayFast.packedGroup 0 0x5238a370006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40400080060000000a0000000000004000004009000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40400080060000000a0000000000004000004009000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40400080060000000a0000000000004000004009000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 84, 87, 98, 122, 173, 175, 205, 206, 219, 234, 242] 0x40400080060000000a0000000000004000004009000000010000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
