import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd45a1246)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13ae6e4da)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x107607262)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x188f0a2ac)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12a8a4)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x159eac292)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11ee36270)) (leaf 0x1a233c64851)) (.fork (leaf 0x19226444809) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xe05b9370)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14968b288)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11161b434)) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xfbdf025c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14e8ec)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x13d84a)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 13 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 21 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdbdb024a)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14267d4f8)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10ce12266)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61dc39863) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xf3de0258)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x161ebc576)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x126645274)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe65c5250)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x15069928c)) (leaf 0x1181ed))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11762726c)) (leaf 0x1b232462889)) (.fork (leaf 0xf61cc3585b) (leaf 0x1f63ac5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1308b0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x17a6ed2a4)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x134e624c2)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1722844c889) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 12 4 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 45 6 (by decide))⟩,(bitC h 53 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd7da8248)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13ee76282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x109e0c416)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x2b7)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x12b8a6)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15e6b5294)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x122e3e272)) (leaf 0x1e6354698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xe35bf37c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14ce9228a)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x114621440)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xfedf625e)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1508f0)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x132e5e27c)) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a815) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(start h 3 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 28 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 22 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12681c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x145e84506)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x134838)) (leaf 0x1121bf)) (.fork (leaf 0xf21d439855) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xf7de825a)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x165ec4298)) (leaf 0x2023e46c8b9))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12a64d276)) (leaf 0x1ee35c69857)) (.fork (leaf 0x16224447889) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x129822)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x148860)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11ae2e26e)) (leaf 0x1a233c6388f)) (.fork (leaf 0x14622c41803) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x103e00260)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1816fb2a8)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x137e684ce)) (leaf 0x1d639c71863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 20 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 51 7 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 23 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd5da4346)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13be704de)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x108e0a264)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x18c7112ae)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xee5d5254)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14a864)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1398c2)) (leaf 0x1a233c48851)) (.fork (leaf 0x19623445883) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xe25bd24e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1458da)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11361f26a)) (leaf 0x1ce324638c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xfcdf23e2)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14f8ee)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x13065927a)) (leaf 0x1c23646a859)) (.fork (leaf 0x16a2744c895) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 21 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdcdb224a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x144e82286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x10de14266)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xf5de4258)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14c8e8)) (leaf 0x3ec3f87c0f71e43585b076))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x128649276)) (leaf 0x1be3646b857)) (.fork (leaf 0x11018f) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe75c7250)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x152e9e28e)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x118e2a26c)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x102dfe260)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17def42a6)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x136e664ca)) (leaf 0x1d6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 29 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 58 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd9dac248)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10ae0e41a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x2bf)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xf1ddc256)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14b866)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0xe45c1380)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14685c)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x115623444)) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021e434859) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xffdf825e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x176ee62a2)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x133e604be)) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(start h 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 18 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 22 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xdf5b736c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1448d8)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110619430)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ea1d439865) (leaf 0xee19c2b847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12e8ac)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x168eca592)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0x105147) (leaf 0x12c651278)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1a224446889) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea5cd252)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1576a7290)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x138840)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x13224444809) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x105e04262)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1857032aa)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1408d0)) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 13 4 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 27 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 52 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 2 (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 47 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd55a3246)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13b66f4dc)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x132834)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1578fe)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xed5d3254)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x15aeae292)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11fe38270)) (leaf 0x1c234467851)) (.fork (leaf 0x11e23445883) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe0dba372)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x149e8c288)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x111e1c436)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1cc33857) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xfc5f13e0)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x16ced229c)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12f65727a)) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2744a893) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 10 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 48 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 27 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xdc5b124a)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x142e7e4fa)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x10d613266)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xf4de2258)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1626bd578)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x13b846)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xe6dc6250)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x14785e)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x117e2826c)) (leaf 0x1b234464889)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1025fd260)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x153876)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x13666527e)) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 12 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd8daa248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x142854)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10a60d418)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x10716f) (leaf 0x2bb)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf0dda256)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a844)) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x10f18d) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe3dc037e)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14d69328a)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x114e22442)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021e43b869) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xff5f725e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x173ee02a0)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13365f4bc)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2644b893) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(start h 5 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 28 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 22 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xdedb624c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x146685508)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10fe18268)) (leaf 0x118a2f)) (.fork (leaf 0xfa1d439855) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xf8dea25a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14d86a)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13c8c8)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14224446889) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe95cb252)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1566a5290)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11be3026e)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x14624c41803) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1318b2)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x15587a)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1386694d0)) (leaf 0x1ca38c52865)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 27 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 47 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x124818)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x10c151) (leaf 0x13de74282)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10960b414)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x2b3)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xeedd63aa)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x121e3c272)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13a2444688b) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe2dbe37a)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14c69128a)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x113e2043e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee19c2b837) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12f8ae)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1706d929e)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13165b27a)) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(start h 1 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 17 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 44 5 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 28 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xdd5b324a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x145683504)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10e615266)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x12d8aa)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1656c3298)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12964b276)) (leaf 0x1b235c4b857)) (.fork (leaf 0x12223c46889) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe7dc8250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x153ea028e)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1378be)) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1035ff260)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x154878)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1376674cc)) (leaf 0x1d639c718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 51 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 23 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12589a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1338b6)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021c437831) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12c828)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1616bb296)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x125643484)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1288a0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14f69728c)) (leaf 0x10f1ed))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1368bc)) (leaf 0x1d232463889)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1005f93f0)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x152874)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1346614c0)) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 45 4 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 22 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xdfdb836e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x148e8a288)) (leaf 0x3d03e0780e91c832054068))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x110e1a432)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21dc39867) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xfb5ef25c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1696cb594)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x12d653278)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a228448889) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xeb5cf252)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x149862)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11de34270)) (leaf 0x1c2344678c9)) (.fork (leaf 0x19224444809) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x106605262)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1568fc)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a66d4d8)) (leaf 0x1d239452865)) (.fork (leaf 0x17e2844f88f) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 43 5 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 27 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 21 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 52 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd4da2246)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13b66f280)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10760740c)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x15787e)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xecdd2254)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x15a6ad292)) (leaf 0x1ee3cc69873))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11f637270)) (leaf 0x1c234467891)) (.fork (leaf 0x1922a444809) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xe0dba24c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x14968b514)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x111e1c268)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xfbdf03de)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x16c6d129c)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x13d8ca)) (leaf 0x1b235c64859)) (.fork (leaf 0x16a2744a893) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 10 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 24 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 21 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdbdb035e)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x142e7e284)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x10ce12422)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61cc31833) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf45e1258)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1626bd296)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xe65c5388)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x150e9a28c)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11762744c)) (leaf 0x1d232462889)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x101dfc260)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x17aeee2a4)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x13f84e)) (leaf 0x1ce394718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 29 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 23 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 57 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd85a9248)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13f677282)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x10a60d264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x10616f) (leaf 0x2b9)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xf05d9256)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15e6b5568)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12363f272)) (leaf 0x1e635469893)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xe3dc024e)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14ce92522)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x114e2226a)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x106a0b) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xfedf63ea)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1736df2a0)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13365f27c)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(start h 4 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 14 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12689c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x146685286)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1348b8)) (leaf 0x1141bf)) (.fork (leaf 0xfa1d439865) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xf85e925a)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x165ec4586)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x13c848)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1a224447889) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1298a2)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1488e0)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11b62f26e)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x103e003fe)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x181efc2a8)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13866927e)) (leaf 0x1e63ac71863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 51 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 47 1 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 23 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd65a5348)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x141852)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10960b264)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x18ff1862e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xee5d53a8)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14a8e4)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12163b272)) (leaf 0x1ae354698c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe2dbe24e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14be9028a)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x113e2026a)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12f82e)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x16fed829e)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x130e5a27a)) (leaf 0x1b235464859)) (.fork (leaf 0x1aa2744c895) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 17 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 44 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 28 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdcdb2362)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x145683286)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10de14426)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12d82a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x164ec2298)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x128e4a276)) (leaf 0x1ee3646b897)) (.fork (leaf 0x11718f) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xe75c738c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15369f28e)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x13783e)) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x102dfe3fa)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x17e6f52a6)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13766727e)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1762744d81b) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 51 5 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 58 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12581a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x133836)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x63e)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf25dd256)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14b8e6)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x125643274)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e27c4788b) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x128820)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1468dc)) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x13683c)) (leaf 0x19231c62889)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xffdf83ee)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1776e72a2)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x13466127c)) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(finish h)⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 22 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 37 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xdfdb824c)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x148689288)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x110e1a268)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ea1d432855) (leaf 0xba16c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xfadee25c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1696cb29a)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12ce52278)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16228448889) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xeadce252)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x157ea8290)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15224444809) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x105e04406)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x15687c)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13a66d280)) (leaf 0x1da3a472865)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 27 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 21 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 52 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 47 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd5da4246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13be70280)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1328b4)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x18bf102ae)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xeddd4254)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x15b6af292)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x139842)) (leaf 0x1e234467851)) (.fork (leaf 0x13623445883) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12789e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x149e8c516)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13583a)) (leaf 0x1ca35462845)) (.fork (leaf 0xee1cc33837) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xfcdf225c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14f86e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12fe5827a)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2d44a893) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 17 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 21 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xdc5b1360)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1438d6)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x10d613424)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0xf55e3258)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14c868)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x13b8c6)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x10d18f) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe6dc638a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1478de)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11862926c)) (leaf 0x1d236464889)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1025fd3f8)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1538f6)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x136e6627e)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d893) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 12 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 23 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd95ab248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1428d4)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10ae0e264)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x108a0f) (leaf 0x2bd)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xf15db256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15eeb656a)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x13a8c4)) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2444788b) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xe45c124e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14d693524)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x11562326a)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1021e43a869) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xff5f73ec)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1518f2)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x133e6027c)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(start h 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 18 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 28 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdf5b724c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x144858)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110619268)) (leaf 0x2023045f8b9)) (.fork (leaf 0xea1cc32855) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xf95eb25a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x168eca29a)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x12be50278)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16224446889) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe9dcc252)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x156ea6290)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11c63126e)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x18624c41803) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x105603262)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x184f022aa)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x140850)) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 27 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 52 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 47 5 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 24 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x124898)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e675282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x109e0c264)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x2b5)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x12b826)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x15deb4566)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12263d272)) (leaf 0x1ae35469893)) (.fork (leaf 0x15a2744688b) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe35bf24e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x14c691520)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11462126a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xfe5f525e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x150870)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13e8cc)) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(start h 2 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 44 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 28 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 22 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xdd5b3364)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x145e84286)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10e615428)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf21d439865) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf75e725a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1656c3584)) (leaf 0x2023e47b8b9))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x129e4c276)) (leaf 0x1be35c69857)) (.fork (leaf 0x14224447889) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe7dc838e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1546a128e)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a62d26e)) (leaf 0x1d633c6584b)) (.fork (leaf 0x12622c41803) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1035ff3fc)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1548f8)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x137e6827e)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1422744d895) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 26 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 51 6 (by decide))⟩,(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 23 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xdb5af24a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x14267d284)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10c611266)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021c434851) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12c8a8)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x161ebc296)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xe5dc4250)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14fe9828c)) (leaf 0x1121ed))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x116e2626c)) (leaf 0x1a232462889)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x130830)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1528f4)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 12 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 53 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe05b924c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x148e8a512)) (leaf 0x1101e9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11161b268)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21dc39857) (leaf 0x1b235c2c857)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xfb5ef3dc)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14e86c)) (leaf 0x2023f47d8ed))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x12de54278)) (leaf 0x1b235c6a859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x12a824)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1498e2)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11e635270)) (leaf 0x1e2344678c9)) (.fork (leaf 0x15226444809) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x106e06262)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1887092ac)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13ae6e280)) (leaf 0x1da394628a5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 27 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73c0e48c08998b015c1e986d899871b7415082a916ce0b246064cc18da2111c24b4cbf982a10ac2368426997b08d41188c0c997704bc3684cb98ade199c2b94cb787ee1b3a65ac347064932ce1a586a70da932b62dc8cac99631b6c12f8248995f2fac2cf8cad8b7a303a655c3f90d9d32a636a834700c6057a653c349064932962c5858f18152fae36c859b17d6167a651c1ff04063032650cb0b1635315662a8992993f31544c84c9d98aa263a64dcc551319326662a898a986330c44544c979862229a64acc311149324e61888a2992330c44504c3d987a226a647cc3d1131323661e8896991730f444a4c89987a224a617cc2f10f9321e617887a990b30bc43c4c83985e21da640cc2f10e931fe628886c98fb30ec40b4c7b9876205263ccc3b102531de61d881098eb311c3fa4c4198821f92639cc410fc5310e62187d6986f310c3ea4c4b8f8e312c61b87b898e3312c3da4c6f8d9210e2636c6cd074931ae364839298d31b2c0db4c678d8e0162632c2610db5318e0d285470db9318636f869d18bf155c3074c5d80d209dc0574c5b84b2092262cc4410935315e4d28559134d31564c38c1713112ece09586d0967302bc59c80b4967b07a459e81f098671fb43f78c2d87a21b4a617c871182a21ca61ec88f112230e661c844d089e1b5407c86de98731b4407a80f70daa114436f4c3590fe1c8c4404c31913a307444f4c3f87d61b5a627c85d10b620c438e883298a702a44234c5198a2215c4238c4518a2312461d885718a6201c40b882918a230ec623885718a6216441f8841106220cc4128815189e2012622c81b0e362072629c8470ffa1c443ff4c5198a2314c61d88191892202c62287fb18821fac61f8c31186a30e461e8c2f185a2c6458b877a985b30b43c44c2f985e1e5a61ecc3d0f4130e661c87ae986b30d43df4c3198621f3a61fcc3f0fb9314e61d8c49188e3104621882d105e206c40e8817100e20243fe87f70fca1f5c6298c3718661edc3dc87b30f4e2ecc3d24c538f8e02ac3e04c51987631246238843108a20c44198c4d1052205c4048c4f8fea1fb438587ee989b20cc418881b0e2e2072625cc4b0f4630443d24c4b98661e9a61dc80d1836203a624cc47188a1fe2623cc47189230ec61b8c330f921f2c3e187b70f721ecc3d38bb10f49312662187d8988f31043f34c45988a310c61f87da988b31043f44c438fa230643e94c418fbe304c3f04c3f986230ec3e64c31986a30c43de4c35987230d43d64c39987a30e43cf4c3d987a30fc58b8b150ef130fe6168786987b30bc3ca4c3b986230dc3dd4c31986a30c43d54c35987230d43ce4c39987230ec58a8b130eed30ee6168784987330bc3c94c37986230cc3d44c31986a30c43cd4c35986a30dc5898b110ee930de6168782986b30bc3c84c3398621e646198c35161e2c343b84c35985a1dfa619cc2f0f1930c66188c3316222c3c3b94c33985a1e02618c78f185f1b2c3c54c2d8d8e1df2615c0090e9a002a614c0090e96002a613c0090e92002a612c0090e8e002a611c0090e82002a610c0090e66002a60fc0050dfa001a60ec0050df6001a60dc0050df2001a60cc0050dee001a60bc0010dea000a60ac0010de6000a609c0010de2000a608c0010dde000a607c6cd0d921ba2606c6cb0d8e1b9a605c6c90d9a1b92604c6c70d961b8a603c00b0d8a0022602c00b0d860022601c6c10015300635f800a97ff1ac40054bfd8d5e002a5fdc67900152fe633b800a97ef19d40054bf58bba002a5f9c5db00152fc62b3800697df15940034bed8ac6001a5f5c561000d2fa62af800697cf15740034be58ab6001a5f1c53b00152f8629c800a97bf14dc0054bdd88ca001a5edc463000d2f66230800697af117c0034bd588ba001a5e9c45b000d2f4622c8006979f115c0034bcd884a000a5e5c3e1000d2f261ef8006978f0ef40034bc58776001a5e1c3b9000d2f061db8006977f0ed40034bbd8766001a5ddc3b1000d2ee61d78006976f0eb40034bb58712000a5d9c38700052ec61c28002975f001c1c18004975b001c1c080049757001c1bf80049753001c1be8004974f001c1bd8004974b001c1bc80049747000c1bb80009743000c1ba8000973f000c1b98000973b000c1b880009737000c1b7800097330dac0044b9786d200225cac36700112e4e1ac800897230d5c0044b8f86aa00225c6c31f00112e2e18e800897130c6c0044b87863200225c2c27f00112e0e0e38004970307140024b7f838600125bec1c100092dee0df800496f306f40024b77837600125bac19300012dce0c8800096e3063c0004b6f831a00225b6c18b00112dae080800496d303fc0024b6781fa00125b2c0fb00092d8e06d800096c303640004b5f81ae00025aec0d500012d6e069800096b303440004b57819e00025aac07900092d4e03b800496a301d40024b4f80e600125a6c07100092d2e0378004969301b40024b4780a600025a2c05100012d0e02680049683012c0024b3f8092001259ec04700092cee02280049673010c0024b37804e000259ac02500012cce0028023000d2cc60028021000d2cbe002801f000d2cb6002801d000d2cae002801b000d2ca60028019000d2c9e000801700052c96000801500052c8e000801300052c86000801100052c7e000800f00052c76000800d0005) (ReplayFast.packedGroup 6 0x387e30c86de9c3b184c36f4c27984e1aca70dcc1f0ad1386630786de9c2f185c36f4c2998520d9270ac09f0d9d384e12886da9c23093c36d4e0f849a1b6a706c3f30d9d382e1f886ce9c13306c1f14e078b421b62702c59d0db1380e61c86cd08a5380660b81949bff167c36c4c239846177a6fec2a10db937ee60a80dc9bf3087436c4df784361b626fac0a30d9d37ce04d86ce9be302743674def81421b3a6f6cc11005137ae09886d09bd30aa436e4de7853e1b726f2c2a50db9378e15186dc9bc30a9c36e4ddf857a1b7a6eec2c10dbd376e15f86de9bb304b43684dd79832013a6eacc15084d374e0b186d49ba3059436a4dcf82c21b526e6c1670da9372e30486dc9b93182c36e4dc58d121b826e3c4bd0da5362e19386e0988b304c1df4dbb8a1a1b5a615cc2b06d931be36e80e3179e2f346374c85990a36ec432885d10b631146dd8865189e216c42e8867081e211c42588371b16206c61f881c988b03043674c41810e1b6a6ddcdbb1882211c6228dc71b7637146c58839103e31dc6b88c3318e630dc6c38c710f621c0c3d94dc79b761b3c41988371b8a362a622c831106e31146c54dc59036020440e4d15946e345451c4d418dbe0d3436f80f31a81370e0458089181137063678515079e32da6dfc8df093e23826c3cd870f893106620884e99b333645714dbd99b22b826ddcc4110a130ce61987f09ae335c44004db98daa01a40c08d769b6f1b4c1e68db58da613b42604db3958e19ac5644db193ee08144fc4daf926213c44994dad8da613ac21784c49b5728dc2df8a3896732ce46064da9895a053c6078da7983e30326d2c96d187625aa6d1c93f128224c449989250e6224726d0c5c90dd9367e26f86d49b3b1b6c123871504a1366e0d982c29b3307c438081ec9b2f1b6412c821c9b2b04cc3684d9381e203bc36a85230da13646126873b048d363e2dd85b70dd936362c68cb5996a1b82625c6dd033a0b241524c7f8dba068419b82a098a70c1408482e8989b11b42398c0a98771b5c0c3852d0da13126368844b1a3d311e12085bf0db1314623e847f181535061848d4098f730441c54c7d88f611dc6054c2f8da613143ad84c0987b10b425e4b7596c62dd46044c3181661c3c05b4c35846608bc3754d899b1230d46188c3d190e22346178c7d18f631446238c49187621b442d886f10363134629881d1036217442d87ed0fde02341f786ce98a71fd44048c531036216c05287fc98a7205c4028815105620fc629885298f731ec4128c7f189e20ea63ecc7f189e31f441f885518a221ba61acd79116d362646488c71b1230d445c4d89990e22246478c97188735e445a4c87990e310c62088551b1231f44204c4390d63104427884710d2217438f885a9883362441e883b189a362e63c88209b1331e463d882698f331e46c48d8b1882310c6c38c4a9b1730cc3f94d899ae2200a6c3c7c11a6a1f0a6c2c979184225ea6c1c9b3183e26d26c0c9c11386075c36d4d7f94ce09ec5324d7d957e0be45604cd999b22b7c69d8adc99b31b7466c8adf1a8a2b7266cccd90dc131d657d8c2915f935ee5818c2b160931f663d882b18fa35c4624880698f731ec6bd8c3318e935ee6b8880498671fb436987ef186633143674d7991561b5c24088ac98af269c62b86df036a26926bbc15f0da935d621a84bc9ae71b54225852309c535c63fe806b0ffd35be42d885d083610546074d6d93e2280c50289f713f227ac39e89e29ad70e3c1f94d69981e359e60d8c0c9acb351433e832c9ac7305c0e88d629ab715f46ad4d63833606526b0c4c30da5357e21a84c29abb18bc30c4d0d8d9e098412c8d0d196d356e2c18c0e9ab319643284d559a7a35526abcc3900d613740af4d558ade337a6a9c6dd0c0e1d8c3044d518b321b626a7c4bb0da535360a886ea97a31b4468f8bd10931352e1048207181935260308c0c9a8f28dc51c8cf70b9a1b626a2c3391a761b726a1c32b0dc12de61118b79044d35060d982ba9a7f179c2f48c0a9a7b097c36d4d3b8d2e1b4a5b3c409181d2e060f88b3d0dba0aa41508b8116ce303269cc5150a2e1b3c018809c9a6f15ac2b68c0a9a6b0e8c02086d09a670b241658c0c9a630a6414b8c089a5f1b642cf87630b4134b62cd86d89a57181436e4d29882e10643764d278c46187c30e8621181e1044692c4130dd9348e5538625155134862e585cf181d347e24b86d09a3b1b7416580e10549346e36e82cb01c20a9a68cc3630db5345e572835115cd336656e8adf19b21a3436c4d158b8e170c6074d138e4a04c2688c6270c561bb2687c5ef0bda302a686c3cb0db1342e47288f89a131b5c233850c9a0f168c36c4d058502339a681c5551815340613886da99ff1b4466a8727197533f630987670c2d33ee223860e99f32b3c6128ad099ef28dc11b8a3899eb2a9c554862f0c62303a679ca13144533c65388c2314e533ae5748cea99df091c36d4ced89ca1b5266bccd715e533ae66b8af099bb337436c4ce98c3e18743764ce7866e0cb2672c6150dbd338e19b832899c310c46074cdf84921b6a66ec2190e6e086a66dcaa7059a2aa266ccadd06762b7a66bcaed184e2bba630c6df0bd6318266ac1350da1334e5e58bd7181d334612386da999f156436f4ccd84961b6a657ccaf0db1332e15f87390581332619486e0998f)) (q (ReplayFast.packedGroup 6 0x237c25288e09e3f1b7c54d8cdb1d1a2a7c5568f0a9e130b1c7844bbb926213ec4994c49889619a46248bbb1c4d3c4e7428eb51d0e29447448c731e253c762748f1c9be733141e78df29e3b13bc3764f1b945e290278cca4114a13c5e4ca8eef132d3c565c386ea9e273a345428f0b15223c4654f8aac9e1f155c333857a988f311c6064f0d958e0c2c5644f0b9cca35fc66b8dbd192e33ac6504f09858a1baa783c4ed181d3c1648789249e033c043b28f03873219b42bc4f01873219b42bb4eff878e3112714c4ed07ae38a277ec3c318893bee36a843f09d638c277cc2ed18a53bde6dc8ef51872386277ac6d5069a03cc6dc4d3b8d3234ec36c4ef38b0e16143764d098a263422778c083010a3022777cc6303461b62776c29b053a38d2775c2ef006207a2774cdd30e4a3742773c083010a3b0a772c6d9033e08c46fc4ee382163022770c27100fe094a67eccfd0dbd3b7e142828318113b762f986e1052a17c436f4edb83d61cd40f74ed98866303a76bc4331c593b560a1814719793b4e3108623181d3b4661686ce9a271b446898cba9d9f05f40c186ea9d9b06c47004d059a0a1b825accb5916ae38da765c6e1069238dc764c15502a6302275ec02b1d793b1e09c813d19793b160cd8c0901be0a2c0a98dfb81da37ea761c29305223022760c1150e52045a75fc139027a303275ec1a105ee07a269dcd3b06761b7275dc02f027a046a75cc3ed18893ade2a88e229d6b29045218cf71456285450d4c33950229746194eb39476292a758ca1914593abe50c8a289d5b27ec5064d819b02279a755c9d313cd360e4e989ec9b0b36146c14ea9926e252a72dc93712a1398e6c389209937242c4904c999216249a640cc8111f1325645e88d69af335e44684e61917a23426d2cc571b4a27f262bcd8118ae27a26c0cd811cc2325464c899c9b0336044ea4e619cc2326c73189629cc3397c730894c9cbf397472f89389cbb361c72e89229b0f361c72d890c9b0f32046c388fa9903322464088e6991335e464488d29af332446bc88be9d4f2c7c58e8c110076331c0144d69841216042c482071ad136a6252814b1b513a9623a85e5182a111c21684269d4714d41d54ea18ce6115274fc6ad0d553a76356843a9d371af431f4e998d7a141274bc6bd08453a5635e83a899b31aec2594c75831205ea6bec317062931e61a981b8991f323c63c4d71991e212c6b88d7d10c532466478c9118ea213267cccf919b139967328cd89d272a945594e9195462aca747caa515613a365518ab09d172a1c54b4e89950e2a52743ca55186d3a1651a8a469d0728cc5234e81946a291273fca33148939f65098a249cf727cc5034e7993ea281a73bc9f5141139d664189de98ab255c62a4e7392b23152738c92f128539be49689429cdb24bc4a24e6b9202245a643c903123136266c488f2990b36244784c7990963242647cc8f18f2208a647c81f1071328657a8ca0992f2bd457c4e699cd2236a621ce6911b136267348d8911b9324e64988c09cd339a46218c97191e3214643888a9cd3324c4624e679926230a650caf71941335e5758cd699b32b6c66c4dbd95b236f267ccabd19f1399655d8cf898e32ae46384d7f956e31c261bca63186d31ce5308c7299e3297c6788d7f14d533c66788a769b4b279462bcd8113a1320e4d18c82991726846454c8d933e32326c1c99b1929360664c8d811b06266462b89a89b07360c4db4d819b02271262ac96918a9327e4b38c9e993b259464e4d8592c2326a64cce63193236144af8da512dd36166c2897c9cc72524730c9351cbf247c72ec9091cb723dc6c3c8e31903233c644cd79117532464308d709af335f46bc8c911912220c42f8c809af335e44574d7d909231d640f883498ef1ecc63b4d7b8f6231da650cca11af631d45804d7b9af62c22650cca11afa31d457f4d7d9af62c1a67cccf9159a35f45624cf999f22b52638cc71159635f45614c7199f22b4a61bcc371afe29ba61bccf114f531ce6398d7f14d931ce6788a78986730cc6bf8a68986733c453a4c83990630cc62b89b09867360c4df4c839b022732645cc8b1906315c4d74c839b0626f2645cd81139532366468c8b18ae26b2645cd83137532366c089c8992b32546468c57135532366c189b8992b36044e34c5598aa32546d28976992b36144c24c9f993e32546d28974992b36144c14c9d993a32546d28972992b36144c04c9b993632546d28970992b36144bf4c939926325464288871919324e6bc88b29ae335c46498c8b190622126b8cd79116131de63b8d71186631cc61b8c711b0d396621b86d29caf296c6328a589b4328dc51c8d471b41357636f854d1ab9395660983c1077d394e36d82711b21394636f84cd0992183a727c6db04b209326cdc6df068a366a686c25f1a19338e67186e09a4f304c03380549a53187430f8d291a4d393660b819b05060652725c6550cc61942724cc3b0a5d391e65386e09c8b089c39c82289c8708ac38782249c831b3c1fa8751195538fe36984c50ea6130a71ecc1d059603a409c80e1020538ee60d807a9c7312643684e37864a1b8271ac32d0dc138ce15d86de9c63138c36a4e2f89821b4a716c4bf0da538ae26286d29c53138436a4c21984214f2713c49b0da1389610b86d89c47305c29f4c25984a19ea710c6110dbd) (q (ReplayFast.packedGroup 6 0x3ca433386dea013148c36b50078c461b6476983cb195d401609f813b0dd531161e28c44a0071bb427786911c5d40060eb8cde9fff09640d08b3c9ffb287c5568a2f153e3fee5208fd51f4d3fe636d826f1fcd3fde45c8c9511d223ac79a88cb1cc13fd66328dfe9fcf1b6c0e58fe69fe72f5c6074c7d8da231f468f4ff1947a28fc6d58a271d5d3fbe36f844b0cd238627f6c03318f53fae2a28d069f5f34dc7d74fe984ba1baa7f3c2591c25320e0a28149197932364ff8db11f1139b63478c269ce339c47368931126624a448e873112353e060d6826f04452ce61388b7916713a1e7438f80986f30dc7c04e89986e3a2264ecc9d1919310e62188ec9d1739a44774f819f023a2a78bcf81152533c66788a3b149d322e6458f17190627827f2cc8b13b93e0e64589da99e333c47c14c7394a631ca7f1ccf70db2348425584a71b413ca63388f289f671b4c28e81770d9d3f4e5928fd297432e847d94fbb97463eea7e7cfcf0da5317e62f86de9eab1b5c2948f549fc31b6c13781cb1c213dc60878f709daf3b5c3694d099a121b5a75cc3c71d71339e2f586e10bc217c467386dc9faf076c7eb4fdf8b02352c2c48f409fbb0a0c0d88d629fb710ac2358dd49a8b3ee46a2867f1a85319e6628c66992b399c64a4fd98856371a7ebc28f1e993f565288c7297a31b443348bd09fa73b0c7a64fd1885a37527ddcb9f0b1615547dd4fcf885213ac7154fcd85120a2c6044d2b9a561b7261fc38d18f531066208c3f0d9d3f2e7438e889f93273c4eb4fc79a461b7a7e2cc891902342c79a88ca9f8728f47e0cf83149a33c27dfc63515513ba677486d49f7b2174062885a9e333c646394fbb9a7e150c7114c3393ee1cf44fc4eb39d6630ca65dc6eb05fe04fc65d4fb986c61b6a65cc55719713ede06084150d9d34ee69d86d29f6b0f7477e4c5f8cce317a6f7cdef0d9d34ae21a86591a553ece6528efe9f631b5448d8daf1bbb249449d4f598d9e20cc7ac4b7b9c662dec6ee4dad8da6146c6d64da39282368c48d89249f5f0e7c2348fad871e31ea7d5c9311eee24ca7d4ca41155a294454f8c731f4f3e045484e438366390a7d2c3cb181d3e8e16786250dbd3e86057871301613e7e2898dc69f3b1b7c70f875d1c393e6e03482269da314541e78e0c998b33147684f999eb630646064f97983208ec6064f9581de38ca7c9c5551c45373636a8dcd0e1a374a6f5c6d11bd61c1c6ca4f918c66386a7c7ce5902353e3603480b09f17038416582aa9cb3038c72c86dc9f13278c50089cf1d553e1e46f88e10296053c6064c9384ee3c4e034822296cf101c5b34f0b970630327accf5919213d0660e8c0e9b6701fc3678c3f1b75341e36c8d071c093d9e7b38db31e813d9e36e8db315423a4c7b38f0a9eab0f946dd4e579b66395c7aa8a05142227fc7894f0d9e1a233436888b91e6a324c46a88e89e3f36cc78f4f859b663c2a743ce571d0d30ce7aa8e57186533c672b8cf09ccf3c347334d859e2e3612646cf171919322e78b8c8a9ceb3c5c73a4c439e1a310a62bcf0d192539a67868e689af73c3478b8d7b18ad36066bd8f0d1e2e3602731cf0d1af6398a72ecf0d1af639726d2cd7b1e1a3c5c6d28a0c9af335ec7868d789cbf35ec7868e5f129532067868d7b190132267868d7b191132467868d7b1921323e7868d7b191d361e7868d7b1b0e249a735cc851cd5321e6428c869ccb36cc7324cf99b6633e2638cdb318e135fe6d98d7e9d173d547454e899eaa3a22639ce5718e530de72b8a57186d3e0e7aa8a829f033d545424f7f87ce0fa46054df58d9e02ec0168df49efb06c41114f7b9b4624144874f798ca6195c3764f7789fe13ec6074f758da613b46174e158dbe303c769854d19c9333e0da8cce9bdf37bc37f8e149ee716442c98c0a9ee30c040778bb299bb1b6465e8cdc9edf27dc6b489f8998b33143694f6d83a207546044d919b221b6a7b5c85d081e216a6b8c6d9142e33dc6b84f698daa0d340798dce9ecf2ab45578d2315362a727b2caa71eb62aa263bc3630dc21ae436b4d898c4a0b4436f4c859e1a32146c48f35119536266218d889eab29f476e8a7e9e1b21fc786887f01c62202786c6dd1cb222026d9cdb30dbe2b247868f549af735ec0198c769ec73d2c3674f619b7e22e27afc6870d0638627aec6e1068a34127adc63b0c72303a7acc85d0182216a5f3cbe71c2d37de0d9826f045538a671486d4985b30b41e78df698c71b6463183cf1a59341e3a88d069daf3d4c3a78ed69eaf0c041744f558cda1b4276bc6d309d63b5a7a9c6d309d610cc6b04f518aae186a5fdc6df0cc62fec70f4f4f8cda0e842b94bd79b8e2f5c7174f4d835e38027a5c2670baa1b627a4c02b1bd93d1e5e38bc31c152f9e5f38e189e8b09bc6ce4f13941e28845178f129e8734cc6f24f4195423a4c7858aad155e336c54c8a9c9e7f15047114d71943628ac51e4c4f8da638b43ac8e2e991f323c6278d709e7b2fec3764f3b93ae27aa79cc8df095e238279bcaa70c762aa279ac8df02822382799ca37047e28e2798c34d0366088c39f822c9e5f2a3454e4f2d80d202ba624cc490da13cae46f84ad11c12f6e483890e9c631b4436a843f1c622f6c7134bc99792303a690ca371a4228e2794c30b0da13c9e0ef81d918113c962bb87650af13c8e2158c0a9e43) (ReplayFast.packedGroup 6 0x42ce370832f067a38d2804ccf714293f1627684eb1e3a15fc607501789a6134470c4f03978e3c0a675c39f1fd936f66de8cea9e3f0cbc19986eaa04b34ec34a8dfc97232e4436d50b18d7242c2833c8f520cd345e68b90249ecf345c78b8f671e3e405a82bc8f520ae3f1262aca0b1a2e31525a1cd171ecd395e5058d171cad41ce68b8f1e9f0b345c7c24ead94163ab273eca0b1cf933ce5058cf29b03415c47a8d809cc7415c47a8e629cbb415c47a8e5c9b4b415c50588f51b4935e682b8d789cbf415c47a8e5e9903415c47a8c809913415c6444c8fa0ae323a685c8f51a15361e47a90571b0d39ae47a8e6a990b23d464289011231335e68b8cd699d7345c6754e479416283a849c8f511fd340647a88fca0d3282c5084b898db63fa437582691c2542c616d82e105c60b7c8588b8b17121b4c28a83cf20d21a546e38e59086a046c08e80991a02425e84b81f0a0d32e1c16e82db1bca1b4c28a83cf1cb20b7416d8b871bd234ec6e34eeb83e23d2c775906903d942c617082df1a020b6c16e86d3079e145485790b121261b8416e82df05c2391c85181531a760ccc36d9073188209c466850738da6145416e82df079e371c16d82e105c61b6c72c86d3079e14548578eeb213241cc7a582551ac641f470681a7091200cc0f68f8f022e16045a150b18daa1b6c27684eb05ba0b7c28a82db05c20b8c7948eeb2132394c7a590b1201242dc26684c90da2192c8598c0e9a0331046808cd0a16f0f3c28a908b177e3832845c5151b82422c720509385b60b7436982df0a2a0b8462986d121261b5429186db04de33446208c74a0e71b6c138907298eb193c6dd4b6d9a1e112470c4f479e8e15d25a1cb4316da082c0bc8c75041942d62ec839d0ae5424e37082df05ba428c36983cf0a2a0cbc69d8dc71cb20b8416d82df06060b8c1e785150db63bac84990991e963fa4706803309123e3c5b68116a1673d5c5f350b18c9e36ca857cc2f202142b6370832f067e38d2855c337214d42a67a38cad181e2fa470350a79bd20ab471a50a58dbe1a842f085571c3d428e3708e350e5e362a850c27319a1427e5eb8caea13b3d1c781509b97d641ea63ec6d10a520e6c63e509999be1c6470950979e9641a284acbeb20f9424e62082731b21424636f84410c462d02847c16b1b9d3c1e2758f06a11b0174058508b806642267a581e8a10f1a847f74ea78056022c75350119c5e38fc69d90109bdb00ac6f64bcf8dbe2f4c6a78bd9179e2d02842ce591b8d3d3e2ec8f4ea1071b6c83b827102a63d6e6e18cd0972309c46774bd397a62f746724f159bca3c546fe8b911bc93bae12f8eea971f1b74370832f1c6a2e3c6f44d7b91ea282c82b8d7b1d5a320c6d24fa39f46306c7ad4e5b9cb639a25b5cb8316d6303261ac2751855320e61989e29a2f345c64186df15ca1a945734d179a2e1b52641cae5069e2b9a643c8f511fe321a6d1c92b1b453b5676a8c8318694206278816f0da941fe36d81d7188209c4668507d896e37047068bbf19a53c8e1c78f22a0f7371c6698e2e9bf7037c6fd4f7b8daa24744948f7aa0f31b8419b8d8aa0ef1b841a49046a0eb2e741cf905aa0e7370c66850518db2367470986cf18ca4142823c6e1208e38da838c0c701612cfe59f8c0ca0bf1b6c12f905e966b06847e68b3503d141be7d38a9ea0db1b743108dc89dc70434771506b9d523612834c0331c19419e82b8f871f7a3f12832c93102da24ca831c16f120a24cc4878ddca0c33afc070811aa0bf1b6c139905d80fe384282dcd371e4941661a48db89eb33d2c7094c91a0ae32447ac50579036310440e50559222249480c50539f0627ba828c3cf1aa1413e36d825b209b01fc707504b981241260338222a08f1d0c6a14f6b8db60d847fc4c919922323c7b58846a08b19a42f086509f2b1b7c76181b31f29410e23e8dd4968333943b48e1696772cec5a081ec9fd309547f4503780be40da7a0c23b0b963d02789c34d1e2541060d9834d1925391611a805f1c8940fe72c8dc69a9727dc6a589f8a07b280c6b689f713f2406c4eb85811f5640ee734893b129d40e64fb8fdf13f140de11f8e44a06b2d746bb503383ee07d40f64ffd9b06323264fc44b0c353fce6da8ff2993b037c6fe4b519c4a2d446fc4e699cd2327262ace691ce224ac62a893f1cea254c73d8c9f19e63e0c73f89ef1f96280c7468a111ffa3e126c2ce691b0940c67348c9e9ce739a4739502f9cd231526bdce691af536067348d809b4b39a46d2502d8dba0cdc1408de8a05710cc5b34f419e823032814c1a71c01409e7178dc71c162ee4669502595321b7c78b8a9f1ece3a4c5468f851516348c5564ded811600e46f64e3386620cd48024d9b8dbe06cc6cd8b651c652d361158b4d04453716370868b0b1a3712811c5e91fa140865208eb51b56289a5edc93f1b4636bc5ed501f9f721ae471a4d899e66348460c8d329f473e8c6c48c0ca03b3ddc3694e278da211042508e26a03727dc2c489f8a03324f44828c9aa02f2a245464f999b123e6280ac6df1c321db4710501395320ac454d50119cb237f27d2cfa50db13e667d18f989f4b3e946574feb8db216e47f54e5587aa3952807c06904e2088a806c411082e33d2734c95d1f66256a745ce8b1cd2402c46a4e699cd223b2805c8df11c2233439688ca9e53)))) (q (q (ReplayFast.packedGroup 6 0x1b826c5c2711b22022c0448fcd1b16428c8128e351bd2037c5cb8b8702ae0c446be81589d4f1b84369851504de072c7538fb90dc13a9e6fe8d910ec236ec61d85230a4a1b447538089020a444487b912ca1df1b5c36d8a49139e22e462b8e8b190e424c48289131ce2251c8178e750da60f3c28a8ad71b5e289c55a8e2f1b6e2f5c87789e3227639ec7868fb90dc13c366fe87611b76148c29284cf1e1a211c48d8d01191e24a4487911f127e3ec464d8953129e3aa48188e691b0a3e0c4eb8ffd1d5635b487d4dfd988209c46c850ef8da60f3c36b85151c5e371c36d86e11f72450a753c27105ee072c753870921e643bc87b8dfd01be30228a3cd3518d9388e36983cf0dae145436f8f290dba178434a8c2f1b8e10b47118fb90dc1388e3b091452232388c2fc8f7f1b7613242668e16a28b41fc69b8dbb099631128a1c3cf0a2a09bc0e58ff91e8a36447098c4118ca4252833c9f70b0a27e283ccfcd20f1379e7d98dc69bcb37943a18de6a24b20c445c91251a16307c8335141954e2aa431882d91edd358e7e68d62a27f22e47fe913d1b0a2eac5d68ea91ade415c64d513d91723ff44ff8d8513ee27e47548fdf19363ef482b513b93ee27e480d8f3c9f133cac6854ffd939e3ff2750cea11c19447e45c86d1119a3cd488f4c339c8e30cc7c4513993d64482899d02f121e44ca89bc271223544d681791339cea4412898cc1d181944be7ea910d14813c2e15782ad05963c2a896c6db1b862e42895c9532061438e01890e29efb0d147be8c08a25323a468051279eda3b32892c8310d9e22e468590571e4235ba891cda911c144864ff8e4698bb060462e511f9cc2342a7a2cf450db544760eb86daa237019411151198ec2194288bc0ed1b71445613891139b863642634cfd5147a31a25ccca271ede3e5c881ca031cfe41a47e58a1f1d1a28bc8814c799a16244286dc47d21b63142634cfc11a2d2de67948069201e02240458b79199e07e45b98c0918d22d7463c8d7706262e641874dd39a16326a5b2cb651ba544465b086db1f9a3c9c59b8ceea21f28f4886ca3714723ccc7a0510b9cae44264ec89ea9e83173c7a05107993641aa865c9ff1c8e286a60dc8df11c23e1c60d90caa20b289c4948bdb12a640c47c18925127639e44f7894f140639a483489d71cfa27ac72b51039f523e12718c6d11c621b7a6a4c22b044e06a46a45101a076275a87fc94f1cd143f6685891112493c2e1158b4d1e1543ee7238ead20d228848048e7d145e3f047428eb51faa30dc68b50f981961baa87bc1ad1c0143d60f8870503dd43ce0448065015d43c67468fa71e233c447c250ef85163f347b68dec9f472a9c7d18aa8a01328745158ff1201228f2876c32f1e3e40140b981189fa311247e85043885210f48214dfb82a637ea74ace9507293e860348fa09b1734ec6c550eba1621b3c17082df0db609c46ce50e98d261a4437650e787b63ae2872ceab1d592f965f68be519c9438e12f81e8a1c3151430650b59a6e42d286fc6d3079e337c6574d758da61a546ba50dd926242044994cbf888e32fa86ac6df0a9e43525e2cbc51c15436e69b8e22a1b31ae436b4e3b80be030c11c8e3aa1af27dc77989f89e7f152479f4ee184be3b82842cde91bca34ec84250d58c5e38827d7cb9b1f5d367e34d86ec9dd71b7c22086311681380e21a8dc6a16342c436d4e9f8ebe33f2869c8cb21a61b42750cbbf196d39261e78c3d8d2a30f26b9c3cf0d2a3a945fecd2d0a863dfa5b3c3e91efe32945e450c3a1861b7a66fcf4b19bd408e23b84452045421e2ab9086a1a334dc75b4e5187ba3112858d0b105c20b7c5c850d39af2434a63accad079634ba7acc39f18f533367a58ccc9d6f150c2f38eb69793150c75b50b1a1621ae436b4f57a10230325f8c6b90dad42c68588bf121621b74369869505ba0b6c17082e305be1b447ab86df0bc22f2436f86d3079e310416e82db1e521b5c7ac85150a9a31d472890ae979342c436e86d117920b6c16e82e105c60b7c7ab86df0bc21b843698695079e310479486d50e5e054c36b851518ea42bc5eb8dc71cb210d4868908916ce370c7008ccf17fa387c3108d729b93153c3108e1e97e31b743698695079e310416e82db05c20b7c36b85150c8a192c63a90af1b8e148c03f90990daa3d2c851907d042215146a88bf11b912ff62168bdf0a2a1b7c6018bfd1c9214cc2988ea11d3e380c3548b410c4234a42e9907c96cf2f5c18282db05ba0b8417182df1eae1b7c794840716ce0ffc1fe854d1dd615d2868c09121a12f2616d82dd05c20b8c16f8f570dbe178437086d30d2a3ca471b83490daa1a9467e8f598da60f3c62082dd05b60b8416f86d70a2a371c857807f0e323d6483e4d73a1323d2c83e4e319c6235cc5f38bc91b3d434e6858f6120ad33f65d48bad19f9434604781169f2f28dc51c8f331f2e3482836c6dd0a8a41b2711c5430aa6388a867d091219b3fac7d250cb894a12b460750c99a6e2f1c5dc8c3f0aa615e2863c397187f314461f8c0a99fb1b7c7698e1f19fa15342218c0ea18b24c449d50c38d42317a860d0071c3d3c5612a8f14a11339040199089196d3bae5eb8eeb1ad22cbc7ef50bf9b023ab285ecbb91c1542ee314862d0dd92db636f8b6d181542c685886d6a173333c7004f3d8b02303a5facbf51e79) (q (ReplayFast.packedGroup 6 0x24547388947205e39d4482890f1b46254c8188f8313de39dc73e86cf0da614541e785e10dba0bdc2f785ed1efe17ac56b8a8b1dba2ad45bc90af0a462f2c48e8cf520aa326c4a78e6913ae27ac89f8e4714423a047e58e8d1f0a2ab454f8fa71faa29045188a1b0692339c50a51558d721b8284bd09703d9454e36781f5212e40ca7becfef0d9e1b5c7118f291efa310436d86b91f72454c36884790dbe455488e911916ce111c8888b40a2ab31045c851538dba2e440ea81d1170d396e49d8e5aa22317e46ea4f1994623c62708ce110db53df67f786d10dae388c79486db1efa1b7435c8fb92222319484c81d503a22e1a888c6d30d721b3c28a86dd1b823b440198bbf222207540e88b86a2231b3c36983cf0dba0bdc0f48259227a3bac6578d3b069241dc5c88e3502a644426d2caa7155218b48064d259f9a0554780500d955233d480686291a4944f636786d3079e1b7483b8b9102aa022c7e6908496eb2dd482a4f018692411a888c2891b853df636d86d10dae388c7948f7d0d6a1adc7dc8ea90d9e174463286d30d2a14541e786df0aae1b4484c911d22324444781cf031e022f0c72051118ca61b4c28a86df0aae1b4484891110a2a1b4423c869b0dda14846dd5111a222387c6078ce90bf213d46a74ea98da61a543678515079e42447688dc1219e2efc12c8cad2132169488e85452232303c2ff8bcb1a9d3df67948e230dae1b6c7dc86d31ff2072c36890cf18ca43d40f98e12a19f1b3c7688dc1177e433a6faccad1da637d46074c8d9e063c045e18caa97b3439c6f94eb9906232447fb8d01121e232c45c8e610da2249464c891d224a3ae442350cf8d2a433a5e9c6df17a611045ec8e3e9c631a547f54c499d4a411c36e4ed19da21b3a7f7c6cf0da21b5c36f8e231e521b542918fef189217bc7bf8bf30da5312636f86d108f21b542918c490d4238c25eccbd9168142d62ab90b4a27f20c4367913f20ca3232878ca990dbe1b745448d2321e13c467468f10a28b3f348514c558dc20cdc8514d0b9a1632628a1c9051cbd37ce69b8df29e87178436e4fef8dbe1a842aa85ed1fdd37d62a785451c3537ce2ab8f4e9bdf0f3c6628def01721b746f98df50222044c7a14d899d6a31cc7e08fa7151a2d0a798c26f1e6140467fb8d00a297360c890514f9402391a711c6db18ee388c12f904c9c471b5c35c86e11c460d14369914f0dba452c80f8d3b0db631dc6828a1505ee347466d8a8b14922b5c4e788b918ae3a2c84989051226289c6438ab50d9e20c41e78515192242148088dc717ae3fdc80982af1b12450c68089e3121e3dbc4a38c551b5e403c36a514f8db631dc8a7825f2099453e36986950db61b5c35c86e11c460d1456b8c770ec2289c79486cf10620f3c28a8dfd229e1b6c36b86b90dc231dc7118291052644528a7ce37185e371c8a189e316f2453c42382711b22022c044914502a601a47be5145939e22e462b8e8b190e424c48289131ce232447fb8d01121e368c7398e75128e254c8188f8313de39dc36985150d2a0f3c6e3842d185e292455a86d512363ec46d78f75228a148c492894f0da2233488f903d1cd23cd464d906913ae3aa473e89eb227a36147238eab1442369451790091d0a3ad46398fc1186e3c5c7b38b430bc22a3432891518c022a228a7c5250daa054c0aa8f6d1d9a44b28a6c6010bea44626f4c5d11b8132364ff8c8d1ede36145dd8ea89e133c246f4514b850241628a4cebf19fd43ee48286d31d5a35ec4fb89f9203616047d54ffd817e1b741408f1f198544e64eb913896eb2dd449d4f0d8db6384612c8e1098fb3f547e08c371ecd37a678f8de8a0c7342c60f90631f0d360642e80c710b53f7e46f88e11e42052c7b74da59b4a3ab442e885b1f7a27dc4fc84151fbd446e13b911a9bd337a436e4f419d5a28dc51c8f331e8236026f3c1191f1e379a6f4cde90e42378a7a0c85d10b6106c0638f4098530bd4199826302ea30a275cc5ed0da2112c75c8c7d1a1d3ae61ec8eb89e5736147d58f2b1cbd43e642d80c921f12ffe69d833721352f9e78384cd09922f9a5f9c51516f31d846dd4c45988a302a718c6d50dbe1b4423c8523089638c282cc6b90dc1442e5018ea920d2361473e910a96bb1b4c1e7841d083e400e80186d296eb36bc48e4d67954e2aa467a82d905ae359a711c6d70d72388a7abc16d1ead444636f86210a9a387a711c6db1c46097c3708fb9209937ee0828dfa9db33b646a9505d84e24172711c6e10db61b5c71186d51f72444483b815502a63db45ba8c6521312dd636786d3079e0bdc7dc8dfd0a2a42241a48e0d216e00cc0f48259213634ec80f82892259444636d86e11f72388c36a911103aa074476581d103aa1b541a482711b2202246e18b7516ba41645bc51118dbe1b5c36d86e11f7237f435b911118ca4262888c6d30dba1a5436783cf0a2a32dc7068033177e444417c81e904b23fd46968bf30bfe353c5f18bff1ef1444636986dd0d2a1784836907a970f1b8483b8ecb02aa2dd270acbaf17522eb470a4b978866354a7c4c91d127640647c48faaa04b36147548d8b926224cc7d5816f02da369a753c931126605bc0b68ca29c471b5c35c8e230d9e1b6c12f86e11f724136138904ca1df3c5c54f4e238dc21b4c36b8f291c460bdc36d90ef1a761a547538d8b1f72) (ReplayFast.packedGroup 6 0x1b7c2ab86a11f6a40cc8579085218e3c1c86a84c916f130fe0fb9152a1371b3c36d86df0bda17bc7bf85570bd61b8436985e1223a15b469b90331f72426c36a50e38bd61b8436986db0bc21b7417b90e30d9e17b42f78f7f21160f3c28a8edd213630fc70990a318ca2ffa61fcf7f177230fa697cd2f20b21b5a697cd2f1f7233f436d4d2f8dae34bc6208e230dbe155c75c8f290d9e1b6c1f283e90d6a3ee4864911916ce31b46c84ded83aa37b2636c2f904f609cc787857317f234d45de865b18da3a8c3304b678da60f3c3ab8c3d16cd43267dc8c41223a2e4261ecc3d0da542de36f8449218534be69786db04be3ee47f7500782a605547b64cfd84be3fba77fc3dd1dfd34be3698f290dae34bc88c8cfd0dba401c36d8e2322aa1ae435a86b71f7242dc0ea81d10e762e1c3678515079e1b7417b86df0aae1b5435090c3088611248648e1f1e7e37047208bf717621744019865b1e4a400c0f3865d0b0235a46038e9b05b218f285bc6cf0a2a0f3c35c86dd05ee1b6c84590c90daa37b484c8c65216e2ffc69290a2a19314541e786dd05ee1b7c2ab86a121863ed422184491c3e43245fb8cad0cb6197c74e8c6f1c56405c78e85d70b693cfe3678515079e1b7417b86df0aae1b5479f90c31a0640cc6e08bf71f26174c2ca865b1b8e197c74e8c6e9e7f14541e786df0aae1b5435090c31f6a340c819844321922fdc79f8c0f20f610442098e290d26149c8014d2f9c461b5c67e91550d723ee43698f290dbe155c367856b0ada40cc36a911d0dba0bdc36d83cf0a2a422c6f6909918ca42dc5ff90a31f9a0554780509b8dba0bdc367908b0a2a0f3c6098ded1f9a426462a90a318ca34ec85b909a99fb33f43694d578dbe2d0470f86a31aad40ce36f86a1206533f636b8e230d9e45547948cfd1a5e44647dd8f291c461b5c36f85570d9e401c697911905f21a5428a83cf2116425c5e78e2f17963cf42c490cc9f771b7c2ab85150d2a0f3c5e78fbb0db638bc6e385f90bfe10b470f869f0d3632cc60590c7195a16942e88f7917be2de2659c6d5182632cc0a98f6c99671b5434a8c131dfe3db403580ed030235dc25e8cb30bf2387a866cbb91e4934be71186d71f723ca4697911d21321b6a77ec107020a3022697c6950d9e1b6c36f855718ca09646978ed11b823bf45df8d372086433272fce5f1b0934be34a86cf079e1b7c63282591da237046978bbf0b56430267ec6950a2a0f3c36f85570d42430c8528cfd1f6a112486d8d370ca23eec2fc8b6d098e431c78350078dae388c36f86d30d9e1b6c0fb81f521ea09646328ed1079e14546e09153177e0be417b86dd0d2a43348038b96a0bf072c82f4ded820e37b284bd0970d9d300616a82d31819380689682891c01340e36f86a11f6a340c70f508d818a42325e9c433097940ce7288b6c9d733ae47dc86db04be3fba75cc6d31c463ae436b91550d9e1b6c79484790ca23ee481990870daa1ae40918125079e14545e986cf0dae14541e78e230dbe3ae48aa86db1e5211e43288c010d6e3ee48198557024604948488fbb1d4a3dfc8678f031d52174474b803319563df45bc4bd38dba2f4c6208c5b03aa07445c34c5b8dba1b7c84386d50aae3ee43678ded18b6337c84e909f1a760d248518f491a892f4e36e90870daa1ae47dc86db17a607540e88b8697a71b3c28a86dd08f23ee435c865105f21b6c84c8c651da200cc08d81ed01c22f4c84386d5173641d46b48eeb22793d260aa8fcc9d2f1a5417c8f8f03ce353c79e84f509fa3de2819c2f9039640cc0fa803321ea31943698ed1039631048504eb98da61b5c3678eb90db615ac74b8f7f223a4554094812518823d2471190870daa1b7c22383491e52318409383e51ae61b7417b8c5f0eae048c23c90431baa39647c780331e2a1b3c1e786dd0aae319412c8e0b172a09ec1218c4902aa3f346b290df17d6409c7a34f159a3242625cac6dd016602bc66880c900c62e547e68f149ae71b7c75286d29d2f388c75c856d223a455409181250dae3ca474b8e230dae3ca46b986d29d2f1b7436986db1f7242645e9c6cf05ee422c28a83cf0db6421c36f855718ca096476890b7006631ac7c7811b03da0e547158dc717a6038474b8e9917962f8c3488cad1ad2140c6078e072102307c5f28c0d0926111c59d857517b2175c2105089928e43fa6b9c6db223a433c7dc90989d7344743679155024e04a409286d70dbe388c0fa81f903f6421c36d856b21ea1b5463282591d7231041f28f7f1e9202bc60a80631812380414486dd1ae61b4a75cd11d03ea43d46328f291d721b6c86786d29d731b7417b903300663b443694f1584ba3c527fbcc65049d3df636f852b092234a45a050cf98ca096486751558dae455435c86e0a2ab455436d825f1f723fba79ecf3d1be93fbe82686daa10f421c36f51558dae455436b8a990dbe388c7948fef1efa17842f586dd1fee1b7c7be86d70da61b3c2f785ed1efe178436d81cb0d9e14541e786dd05ee454a7fbc6db1f723fdc0ea81d1170d3fde36885ef0d9e17b47bf85570da614543248f031f72273c4a388b918ae3a2c849883119223fdc6808915120a243c6d1895320623e0c75c89e313de40f483488cb1cc22f64423912514920f3c2f086dd05ee36ac84489cf1172315c7458c87212620c46488ff71a02))) (q (ReplayFast.packedGroup 6 0x22e44188c91192a44a436a89e30d9e30a42928bf29853292436e89472079404e36e8a9920260a048424d39818e30327fec3e517e543b636d807f1ca537c6018825f1be134be8758ab51e7e1b5c8a08f3512361b5445c8c571d1632146978e231e560c246d586dd13c60a0436989051a3a36bc4898e6f125224fc52489cf1cea43b436b8f3f1a5e3cac8a0830705fa3ff436d86b900fe1b4c12f8d3900621b746148281216643ec7798f09214d43b6367883117c614541e78c9109d6421464a8f6f056244a473d890f1f6240c47c189ef140641a435c8ad7215628548498ffb143644844f589d7128e43fa784cf09200a43b40b98def207e04527b9c6df1ee63054224912d21723d7a5f1cbe30da53c966798b9897ef38bc83e8dc69e7f1b8435c86d69acf3f546d58a409d271b7c2c5858f0d42155c5b6503d908e1b5448d88b918ae3a2c48a892917b644ac3698905121e3ec487f8fe5190a39c473989ef1cee249481e906913ae27ac5138daf15321b7c5458e931d56441c82b885d10b63ef420d80c7082a359c81c91049d47280c8344c6da0d636bc3694d2fa1d634ba5b3c6d31cc636bc8354e9395161b7454c86df229e30fc5178e851d6a3a4a864c6cf18822fcc3694eb983b243da67ec6d30d2a0f3c28a8ff3185e41662be8fc499bf1b6c82f82730d9e337c6c850d584be4262854c6db1ca601fc85450339efe2fca854c6cf18822fca66fc5151b653bce36d825704d6383a7f0c25f1fc131564878fb09ff72a2c36e8e8114623fea8a0c6d50db61b448a086e11f72315436986cf0dae148c6fe8bf2a2831ae436b50ab8dba0a04855502d859a40b27fdcfcb1ff53a4e7e58fd51f4e345c54f8fc11d2640247c28ead22822ab2883c91b220e1b52839ca1b14613fee7fd907298ab097c7dc8fee9e33286c78c4ccd999a1b4a5f1c3cf0a2a42ba780cd3b0d16428a676c6d50a4633b287dcd3b0d16429a87cd0f910b93cae8758f2a9c03333c2ab900e9fbf09c47cd4bfd9fca27ba666c3cf0a2a2f5a676c6d5087e13ac6764f9b86923e6a88bc6d50692054c88b4e319e0e38fa77dc3cf0a2a371a64ccc9916e938562a18f9299433c1c2634cd799ae328274fc6df1d3e3852862c6d70a4636ea824c34920913e267c490c499db33b43aa8efa9e9b3ec487f4c8b8942128c3764e498da614547244bc98bce2f22795cf2b0db6097c7dc8fee9f2314547aa4d6d991e39827a9ca0321253cae36d8d2f1f721b3c79586d71ea61b540a990070da61a541e78515187a38bc6e38d6d0e4e1b3c1e78eb718a2305c7c890989adb1b3c7958f530daa1b4c1e786950dae14546e38e2f187a1b6c80381531a5e388c7dc8eb71ada09cc64582911eb5322e36783cf0d2a322c7a68e311b8633345fe907c9adb273c7958f530daa251c45c8831192232544658e611a02247436786d70da614543b086d11eaa211c892905521fe275c4f189eb18ae3a2c48289131ef644ac7c18d6d190a39c464b89f11cee41a464d83cf0d2a2f5c36d900702a61ae456b8a491c4636ac6978ab51f72285471890931ade3f7c7da8e81143a28c47588a41147a3f547e08c371e2e3d9c5a182b9151a38045444f919efe319484a4f538dae1ad435b86cf1c4639443698695079e14547a94eb784b24262795c6db1a5e3ee4795829105264452795cd2f1f723cac3678e230dae1adc35a8e510da61a541e785151ea53cae36a86d70d7232d27efc9050da6278c4e788b91fbe3aac795906a9ea73d4c61e8e2f1a6e13a475b8c0b218e3fcc656854b0a8a16942e890031f8a3e42645c1cb1fce09646454fdf939e22e47568fdf21f5308e6ad8c22a1c70d1471b4fb5a242453c80d8eab1f5641aa883c6d3120a36bc8834f099e121b7273eca311481406646f814d11c1314636a8ded1812418e0aa9062984710646114ffd817202f405d8ffc9a0f34ec68350d188fa434462850638daa06046544f89923a1b547c4906320313e965d58ba51f4939461f38e50a247448c46f4f99954e3e645544cef8db609bc6774ccd98ca3334645c1f321e938266078cad1c11425636c84b52129431e1f48b9b218d3fde7fb86da9f2b2c8c58f8f94a08717bc8214e739ce6322a817d02f191539d67398e74992f40bc73a4cd799ae325a834d0691cf930fe8348a20a12741a450f4c439886424a745ce8b212540c64aa90309a0323ac680509b869e1b7c35283510da943b619990eca0fb12d483e5079a0f21b82806d00d154d361688a86daa1433104850504da09a1b6a5f9cbf30dad2f262c58bc89f5f2e747d75075973641d25d0cb9b17413f4e5908fd2a0bf417c36d4dfb851637ea614c35b18513f462f28fd096f32de436b5099a1321b6a5a0cb410dbd332e66586de9ee33dc43685009a01235c25b5cb5516d531a67408fcb18d1450e8a18d8498d3286c5188a411d6231a26f2cde50db945562918b789c4f1b442908e26a17742ec5544d2f8dbe34bc8aa85eb0dc23ee436d825f1fdd455669786df0bd61b8436985e10dba0bdc2f685ef1dba455436b8e231e521b3c28a8f7f079e426c61f86b50d6e3ee47da86d50bd61b842f086dd0db6438c8038f00a1c717ac36986cf079e14542f086dd05ee3b7485786db0bda17bc7bf908b212e438c5e58be304f63c3c38c8c551de6337c27c90a89f6b1b4c1e78f7f0a2a) (q (ReplayFast.packedGroup 6 0x361e6488e6711aa44a44888d8716ea1b4a789c1b11e2537266bf8dc896f71b446ca8b7b1d7d397e48e8e5ea17742ec5534dc999f236f48098cd69ec709947b14ead80d6100c0574db98daa039c6dc4fb1a00a046a883c27b0ae53b8e77182ef05d133261a38cc8a0ab3d2c84c4d2f987634ba7adcf5b0db53b8636e86590bc23b827b2ccf31cfd36de0d581ff03f93b8636e84310c46354a854c183186939d61a1827d185538562f18e149c6310bc7184cfd879e35d2670c6dd1da6372c8368ce09a73423469c4bf7981a328c01b81fc9a5f30e42488bb29aef1b540c08d769d9b3cd48944d9b8dbe0d146cd4fa1807e06047d04ee79eb61b6a7dfcfbf154d3bc61a086ea9aab33a430d4c35868230d26bbc6d5068e03cc6bb5141921e3a4e6ee90fe98a70bbc6294f2b869233227cac6df068a3e527d0c2771f4143ae01f834918ba01a47c08dc29eb709cc7ad4c99920a243c64c86d2a0273ee435c86e09df73bec3695031927640c2711cfcd0db9300642e885b018e30027a1c2f905ee3d0c88c5127a24e302279fcf3f1f72388a600cfbd180243e2672ce1f0ebe339279fc6e10d721b5a711ce231e7e404c8758f2b0b1e3ca436b86d51d2634dc60a82f70dba450436d911d1aaa3bc47738ecca28339243674f2b9e560bdc36e50eba1d6404c17c8f290dae450488c8d2f06121b7c2f082f70db934be87590130dae388c6978bf70dba3ca417c91190b1e34fc36a858b0db61dac67e86cf00fe394a5fbc2f7202534be79f90131e560bdc36e4e959d2a451a711d0130dae450471183091a5e447436f82f90da60bdc36e85e10d2a41b483f8f4521321b3c7a58515079e2fda697d1411c460c2436f90eb20260be479486d72232178417b86dc9c471b5c79f90eb20260be47118d2f05ee1b743428ad715121b544e7907f14921b6c88e89e3156a450479a891b1172315c7458c850da624146d78695122639bc494893f1cea42a47709099128e148c367883103c63d2c4668515079e32444fb8ed11b8223546db8c2f1b8e447c5df91291eca41f44889105153617848364d2f93c63cfc8758e2320260be479486d722823cd448d86d51172315c7458c850d0a446456b8edd1a5e0d1471a86d3120a34ec6d789131cde24a449f89cf05ee39d436e86db1492394c8548947188201fc291912b0d9e20c44668f830a2a0f3c6668c9111aa27bc6db8dc72276447c8948e771406415483491069a5f43ac794901305f21b5c88c86df0bc20bdc36e4e938ada3a4a876cba708663282809d0130db643b43678d2f1e521b5c8a086d50da6392434a8515079e371c7178fb10ed6162c2c78ca51efe33f418481cb0dbe3ab42f086a11b913ec679486d70daa1b4c87686cf0a2a0f3c80986951c5e371c36d91411f620c2413786df0bc2072c6fe8d911d5a2ea45f390c89f6343b436786d3079e1b5479486d70a2a404c34a8dc71c5e1b6c79f91411bfa3ec488e90971d5a307c2a28e9f1f8a0a4c14891149f8b3b347e2827121323adc7a581e51aa240dc6f34fb193c6450479a88b921da20c46488c9522521b5448d8c571d1624544948bdb190a39c43698905121e3ec48188e731e521b5c367851520261a546db8ccd227639ec4e78f8313de280c8348f3f0db637f48758d2f14920f3c6e3868515ae441a67ec6d30a2a0f3c34a8e2f09d236dc6668e491a6e431c60786b70d6a15142a58cfd0af6386c2eb91518c66400a81bd0371d7d3a7e36f85e11d3d3ab6367907d1e964262883ca270daa2ad44a38b7921fe148c4eb911f13d6441c8908eab187e3ab451790091d0a3ad47e08c731e2e30dc7b38b430bc22a348a89118a027404c88e90ed0d9e1b4c1e786d70a2a1b6c7b990a122a53dce8a08f35117243b44188c91192a44a436a891b18ae3a2c48a892917b6321473886d3120a243c7d890311ce61b3c1e78f290dae1454697901314921b7479f90eb156a278c2b689cf1f0627bc73b8f731b5616347498ca515ae42ac1408d1d1f9e28548428f6f19e60ac450190931ff6286c89089eb13ae251c87f4f739e7e1b6c36e8f7305160a2488a4f73a1da1b3c36983cf21d6404c88e8f290dae145479f8d2f0db6450479a88b91062324464a912913c615b436e8ab5210a3dcc76690fb1f8a371c72c8ebb04e23c2a7b9c6cf139e20c43698a490dba1b548548f73128e149456b903ca027404c36b8f3f1a5e1b6c8769141061a1b4c0e590a10d0a1b741378e1318ca3b440198b8f05160a2488a4b8f839609bc709825d04aa1b745c78eb9200a3f1408d80df22293f160829114a0271b4c87686cf079e3ca436b85150daa450479a88b91062324464a91291236315c745891512522f6c6428e71139e39d452489e31e7e43ac697868515ae1b7436d8ab5120a243c7d890311f0627bc73b90131b563f1414090ab210a2f8c68e8a15056213ac7b78cf31406424c7fd8a1b224227ac4eb894721fd3f1636e8e93173a162c36790c707d2304436f85570b5e42a47298f0f0ae6149c0448bb10d6a3f347688be30ba23f12809c9cf22823cd445c90ed1062324464a91290daa246c62b8e8b122a24a45ed8905121e3ec48188f83190a39c473a89e313de39dc79f86d70d9e14541e79013149243ac697868515ae2a2c36e86db156a37f46148cdb050242ac5f18d1d142a13ac7924c299e6a) (ReplayFast.packedGroup 6 0x2d22811d0230dad429e1a48e00998f331c8534cfd99fa1b4a7c9c5ed1f2530ae13c8c2a9a3f03bc68f50a9861a42a287bc1c921ed431e5ce90c69cab163c72a50b5973a42d270ac58b1c2940765d3901c9cf3097c8264f039ce23c0a817d02f120a39e2754d12b205d3c0e73c902ea19f323c7334b558daa246c6d78b54972f1b5c7fec5251ff9436e5448601151545067778d5098db03a45fb4b5380be2d4c0584cc18da211d436885291981397672e8c6c9cbf278c4f58c329f2715ac7c950bd976e42f2697c6d1187630e46974e118db6072c7084b818dba1b640d08b8098db31b472f4fe19fc21b6a615c18506820d7c6154da79f7a36046d38d6e96fb3f3464e4b659bfa1b6a5b5ceb11fe1317601f8c5c9bcb1b7459580e11bca2dac5b2503d942e1b64758903c977b2ef42b94bbf91be23845968fa3095a3cd43684c3398664482755cc3901de03b486186d49c431b841b08e34963f2c9c58f8b230dc234c4710514fa242453c6418eaa97d737047688beb0a2a2efc83d4c6796a2319c7124ddd8bc2356258eca89151a404c5a14fab83a60d841744c29871a30a2892cf910da5367684d869d1c6d3ede42e885b1f7a3edc81c501d975e4072844ca370b9228e26afc6d30a36357a88fcded181137666ec8bb299630a64173912ca0231b444658dbf17bd39e65ed912a996b3b2465a50d3a1a6326a61ac30d1869374636a8061169637426cacd950da1347e61c8d931a3d39de73b8e79190627ba84bc27700d206b484b4e619922398264cc6d31932404464888311f721b6c03f8cb09933326436a90070db532668088c911066323c4238c990dae0f948664c99a022324441985150dad43b628a83cf0d2a43b2808c8b92022326488f9089119639846ce8847224a3eac58e8ddd18aa3db436d4ddd9f7201f45c84faba022430464c911f117242244658e611b3a211c8928c551f5530c604b8c309f572c9436d807f1f5536768088c99223e1b6c6ce81d503a243026cec6d70da611e47dc86db04e236747c886ce98ab2c7c59390c0a1134044844894718aa43fa7d5c6db1eda34646585089a022326488f86d711721b4c23c90890a2a3e4442386db1f56404436b8c99223e422436d894721fe24144878ddd030201fc5be84790da63e4405a80971f72383a7d5c83120ae217442d8fbd1b02106c7d591410a4634646d982711b21408e291902320652df613886daa1131b3c36d8363211205540a98f6d0db5422636d807f1721440e7c18e7b13de33cc8815141923a24144a391409f133e2487f50d5a1aa1b6a860d0c121112dde5bb8b7d045544c67de8d81226235ba860cec918a92f7e46a91289967251c8954ddd82ba056c48e89311bb9326664c894721fd3c762938f1ca1530d7c8544e218dc20d84653cec9194d387636f8e1d0ede3882866c6d70a4a2de27cac6df06123e525eec6dd08662f7427c84f31ef2372a5aac929127d2d2e5a58b55044d2f3e0728cd49f770f3c1fd4e299dde3cfa75cc2b51d71327e3348c9ea0573de48154d9581ce04e46ca4d038a321b4c21a83c31b8d405e65386e0977b2ef42bd4c6f8a2a42ca74ecc0f1e0e0f5c2734d258da203bc1848bb29d3740746a74b478dc20d1c71b4b6d9ca22db26a9c43509193f4623e8fd0a0571b7434a906d2056354a59ac6d903421d0c59a8b471c493eae8328da71f55301e2478578a0e300d48384d978342365a7afc2eb21620ba265fc5ef197d3f667ec86d2a17309bc7095029832e40a281fc47918a61b426d4c8e111be24c449990dd09fe36a27dac9eb22423ed44fc4c19a1ba30626f7c0e71b9d429e7e68c0921ef066c87b4b3fa1361a748234c199b5e3eac36a8c1920ca30325b4cb69167d36563688d950e123352672cce50dbd3cce3338d370ca13156369890518a9345668a8c191e653c2636d82711e193bce69d86811c6942ce36983c91ee93c9636d81dd19dd3326370833705023322614c39718f53e1681a8f6ea2a7286c5188e851f963a348a98f8497c7072c65c4eb9856e2eca7dad1211f6a16044fb4b8f9f8240f667b8a3c979315ac5e44cc18da20e843378cc09de30cfc7784f0b9fea3bbc0f44c439886237c7458c5711721cac4704d878da205042584c6b806631aa84ac4b92129422e84586ce9a73103c69c4c819902361a819d0330dad3cae79586e0a1db2ebc8765115a22a1b6a863cb9f218d42d65cd90b49be337c43674f919f221b5a629c1cd18a53d0e1778f429dff163c77f50e3a1c61b8287dceb70db53e965d68fa49ff73ca41884e4d83923932756cc3b1d5939462c78e50a1cf163c8734f339e6628da623c2591d793e1e36d836103a63ada596cb2d16523e1a81acb33165e3e1a76dc02f1db5359684d8d6496c72d8c81a4edb84063b6a670c65919c13cce51c8f33188d33ee67d86de9b6b1b4c1e48db4a16b199c85a4ffd9ffa1b5a697cd2f1bb31ca46ec4fcf9d6e1b6a726c1af1c9942ae80986d6a2a72ab454f8fa71faa3dce67b8a40a12f0d241114cfb8bde19a467d4cc38dba30340ce8cc29b0f361c87f4d999b32425a64ecc9d0db92e065a88b809b1f14842958d8e999333243704de78692324a5a4c199198e43da5a9cb531692089a5edc90f1ef624ac5ed5037965e2ca402f8cbd044d380e369851b1c053f166208cd0a19309bc5bac1b31699))))) (q (q (q (ReplayFast.packedGroup 6 0x190442d8d6f090a2d7420f8d11184944f65dc900d079e36b44828daf15162a64524866721ae38ac325913d1a1e2ad44f58d831dfe278c8358fe71ba6285481a8b98a2b3394c35a8bb9079e14548ac8dc71c5e3c1c2448ed0980b22e474a8f3505ee35b47688d0b1e9617442e9903b2132400c4eb81cb03a607447b68c05213a402c4f18ab51d963bf406f90d713d6246c75d8c7f224242048868a15187e31a2612c57f184938ae1e78dad17721b745f38e2b1cb2120c2438de11aba303c20990030c5233942b88c24a27b192c6878ab51dfe44f2783c5d10a9a3c1a85dcdaf0db609c46c8808b128e2b5c72989cf119a32147be8e71079e292428a8dc11c823d2c2e885d317623a5484c90bb08e244740e581d303a2278c55a8ecb12362414801890f180a392c86b8d0f1dfe44d2838c6db04e243cc3708d9101163f3461883cf0daa0d240348f8d20ee3c048038ecb213238bc8148f4b196e41c469c8f571bdd3dc672986db1a6a30ec13890f3079e125428a8f710d2a30c467e8e951da239047a58f6922b2426460f81d122913dc636d89cf092a233442390cf11aa31247be8a491876145469a86dd15163dc47ee8ab50d721b8456b8f5d18620d141409115142a411c85688311c6a364c88b8b5f1a4a31544a38153120a34ec1998bb31b5e278c4eb902f12362d546da8ccd060e0bf44f58cb3227643e489090531f06424c6bc8a1b1d4628c474290211f963f547d38b43151a3f045b590e520d63cd46e94f6980be031405851499dfa45225c4c6df079e1b6c24a8c3b0a2a34d45c486951ed2149428f85271bfa09c48798d9100fe33f461784ef1d2a39047688bb922b23d2c2e885d321323c747bc905903a219943198efd189630927b4c6df0daa0d340798b89079e1b6c24a8c3b0a2a34d477a8069185e3da484781711bb20c1c17e8fe90d721b8480390989897050467f4e9597623a5276fce491b8e34dc8a64b898dbe1b6c24a8c3b1a6a1b747ee82f7171214941388ded21e63b7c6c28efd1b26037c67f8dd9189604fc09d8ebf060e31ac86c86e11e3e359a5c4cd35092a1b7c36e86db1fba30ec36a80f31bb20c1c17e86b90dc241dc1408155200e42b48518efd066633fc09d8b889ca731047294e1d8daa09c40348f2d011643646bb86e09ee31b6c7ee8c3b1ee23612849d09d212530c66188fee979f04e45e74fbb8db60d845c84eb79d6e1b6a7d4ce8d1f51454e36c8a1722a544e628a89052166243c89d8f4d2271405626d84d720292da636f84db09ae429c80a510189b2135480a4bbb939e211c64790931ea6275c7db8c951e993a4e56b89cf15121b6467b8a170daa2474705912b120a3e0c829890f19e6249473f8fcb21e23f545208a2f1d26424c5dd91009dcb1b640d083371bf22d44772821f04422da40584bb797722edc7dd4f078dbe3c1c26684c91e3a189c70e4e95976e3a52618c093186132761458c9ca2b72edc6554f8f9f1e38aa635c05f018609b405851578992455a6fcc6d903420cdc6fc5157a2ae1b7a74ace9518d545665dc907aa2af1334783854d202944461e18c2e9c4b1b640d083371c49388e34a8e231e0143a6293851f21d1339e6c08d8a9c8f415c83589cf21ca3e146bd4d6b973a2e7c6b550dda1ca419486e8d4aa27f42047574d159a2a2a32734cf150dd93ea67d48dc8990f249474c4bd99b56289c5155137a26e37b47614b3b881e03343674dd7827a00dc6eb4d678d721b841a2901e98b7275c62d4fbb8a2a3eea839d12120e6359a637cc6f0da53c9636d83611e4942067308dd320d6278c8728fb71af52e0636e86d9066e09645c04ddb9ec60964696503d93b2360a616ccbd18592dae5b5903c9bbf1b7c6ef87451bb5448e82b8dd31f7a448a6dbc309007e09cc6db4e07954e18dc5544fab85de3eaa5bac34516e9402e7518c8320d1404664890111171424e7a990931907320c4f54d01942a165c50b4d679f96395c7888a271ace3e9a894c1ff033a07b263eceb114863fc463e4c91992244a4680900b1cc1330e1228cb49a37346c6614dd99bb21b4274cc9050da640ec87f8daf123a374a6acd0471c6e1b7476e8d589e8f31dc0e88d84a04f3ddc27b85010afa1bb286fd09b068e387a870cc0f1da6438268acfc11a2a28f2624cf3522513c3613781cb1e193e360c08f8c972b1b6434a8e049aef1b547648d769dab1b4476a8deaa2370d140d9911a9f3f38d43698d3b086a3e7a6b5cf7f0a3235aa705ce971ef53c5661385c50b82303a5a7cfd5207a2d3a6eace611ba5416682c8f069ae73f545a7cfa71f822c72847c6d502fe423a701c6d3079e1a547014cdd99ba3b945a78c0c9bc3378439a8de29a7b447469e909898c309c47894e93939e3d4c8498f6f13d640d483289d718f23a4a89eca271cad323e64791291a02402c6b64eeba19e399c781c8471ffa20ca735ce6b1e0540be64d8e971ce240ba754cc9b1d2e39c45aa8ea89e93326c74b8e711ef63aa2849ca05212530fe5028c3ea0d328148344e77940630fa7f2cfe51ced42767f289f09f073e0c73b4c5b9f0627c287fc93d21fd310e62189129efb310c48a4c8598863212745ce8b12253a5e745891499373a2c6425057a0ae326a64ad057122132466488c949ccf32447334c8f991e325284ac4b7212932d665a86e099630b946584b49964a) (q (ReplayFast.packedGroup 6 0x147c4668da11ada290463c8fd51e9a3e9c4eb8b1d13d63f04682890521024022682c91b0daa278c619912116cf3edc5b34fef8cce1a548a68efa9fc71b6c35c8d4b0dc1322e6458fe29c631b3c36d825f0d721b847dc904ca27f44fc7594baf8a262e9c5d78e309ecf1ae437086df068a3d9c36e8fef1f7234127f7c6b90dc23ee436a8eeb120a3a2c36d8fef18fa11c452486d9079e1ae436f8f670dba336c545891b1b5e326c73789470a262a6c4f18ad7156a37f45bc90c520ce233446a89cf1d9a44ca7f7c6db0d721b3c12f86e11f723fba7b3c6d51dd6251c63e84710a261ae437086df068a2a6c6d7891b13c62b5c55a86db14923d9c36c8f391f7237f47ae8271206e431454488cd11aa24146378ecd1d1639ac48790391f32273c8824f398d721b847dc86cf18fa1b6c35c8f670db209648264f678a2633f43708fb90d9e1b6c12f8fee98fb1ae437086df18fa3d9c63e89471172315c79c883119223a5c5aa912b1d523ea428a86b90dc21b6c79a86df068a2a6c36a8daf1236278c56b8ab5144e3ee43b08a491bfa341486290cd151223344238d6d04e240dc63c8f4d120a31bc5fe8fe51ba640e47cc910a9ecf1b747dc8f5c98fb3ea436c83cf142a251c45c8c571e7220c46488e9716aa44ac75485150d721b8436d8f350daa36bc48d89e315ae2ad45138a491f721d846fe90c51b76433446688471ada31e47a68fe51bca33cc5178e83120a419c6e9906b1866286c75a8a2b18fa3f5485f8c371ece217442d8d811f82106c8874f398db61ae43708d4b84be3ee48264fa98d721b847dc86cf0db6097c8264e4793c6391a886d10d1f512cc66518dd71819324e1a681b3192540ae36e8407081210342058ed32055417682e86da9aef01a41a68d770362403a619c9d913d630ca5bbcb771d7d447e7ee911ea03b24cc80e893096672ccc5988d4a9c1b2e945d3913aa25f2eb45d7913a96572ca45958d4a9d0b414c80d89d7145e27ac742912e9bcb273c80d4b459cf21b6a897ca891532395c7e589f713f243c4104912e967b0c041468faaa14b1b7c33390a49843143c28f84e918413eae0848faa9b8b1b8434e8dc4a1eb074c75b4b819a163a62712ce250da9453e8a78a1a98bf404c62f4e2583023cb2643c91d190d317e5b28b890a2a2de25eac6df0aae199c70f8bd518bd440e7058f492256440a6cfd0fb222e07446c24d579da6355a5a4c905121d2c9e59382891691300e6018d9e9f9f2c9c5928f6d1f9d45163708337228938461398e10a1e7275c8794df984b21b746fc8e2516a2068417b8b81188e43d459e832306423f345bf8b451bca303286ad0d51c19396e36d90a11c19398e7318e5aa1d344748038d589cdb39b43764b5183420cdc5a850f3939e43ca80dc9d72125383682a8e0ca0cf27dc4fc9067203616042c390e91fe543ce8798fb51e72374a879c9cf13d63ed48908f851ba5433e2c58f92990f31e4643515b98f2342a6c1cd83229d2ee65dc915a9713404c5c44d358ba2400a796c2710daa445c6e18f2c971310145c486d91ff2278c36d8259139e33dc50b8a49092a23346428c3b1a6a211c138904d1d6e433c8798d91106244740e981d103aa251c46a8f6d156a31247be8e71192e364c33390d90bc2446417c865911723cd477e8bcf1ada31e46d1912b1f0633cc35c86e115ae445c75d8daf1ee61b8461d8b691d72330a7b9c91b1ee543665c486d91a6a125436d8eb703aa30ec13890f321b23db27b9ca891ada278c50b86d9120a342c74c89d721263a047e590811ba63ed450d8a311ee62d3a75dc6d901be37e475d8cbca1b31b6436e81a104e243cc12c90d90dc241e419b8fcd16be2d6c5ab8de3203e3b9466a4d9398761b7c54d8d930db242ec50b8947119a321442390cf11aa31247be8e71192e24145ed912b1f0633cc13890f30db2145486c8e1d0dc22b5c7ae90b3068a3b0c5448e351c6e32d469d833506622d7c8608ed719fe2ecc4eb913902762e2c18390930dd6454c6358f98a1771b7435c8f5c971310145c44c31852632d27b8c345050238d25c4c495119a321442390cf11aa31247be8e710db634d461d827121e62e241e78a490a2a273c7298f7115321ae43708ad71862251c85d85e10d2a348c8388daf0a4e43b45db8bb921c222e474a8f351ada3b4463c8f4b0ba64264694911d0396074c0e88f6d13c62ad477e8667214a2f3c5b48e9f22323dbc48d8ca121b644d25dbce530a2a390467e8e94a0e342ec34a8b890bc234d461d8e530d721b8461886db04e243cc1e784950a2a1b5488b90711f1a3db484c8f4b176e32dc768841519c23a52870c6950bc210d432c84c709da438285dc9cf092a23346428847219e23546248f7d1ce22e2472986b90dc2251c64b86db04e236440458d35187630c44188ad71ee22a6487983cf1492145436e8a8b1f9a41c46d7851f0a4e42ec5dc8905121e2f6c8958f83180a273c24a88cd190a211c86788d518923df47388b891ca61ae43708947192e34d461d8f71153230c436e8a8b0db609c48798d9101163f3428a90710a3e149c85d890517b644ac7c1890f177220c456b83cf0d6a36b469091591a763c043488d6512363d3480689d7213a402c89e909d14921b6c7a58d012132424c0e581d31d02278c55a90d713d641ca89eced11ad6199c89e8e2b1af2) (ReplayFast.packedGroup 6 0x361486a8b211c4612246e34e018d721b847b383490dbe1b6c8238fdd200e054c8964b45968a1b3a628c9471ece278c35c86e1156a289c45c8c5718a23ee45248e011cae3ff473c883119223d248868e9318a21b747d189cf1c02395c7fe8947117239e44188c911e6a1ae43708fb9221a321c62b8f491c1644ac69186db14922b5c55a8e0d0d721b847dc8c311ecd383654c8e0d1b3e2852749cc311d2544365b285151cc223342948b789cf31ae437086db1f7239e272bc6b90dc21b6c7dc8e790d9d38364f189d713d6289c7c190531bca33cc5178a89144e3a0c7e58e0d1cad380662886dd1f46273c69186670d721b8436d8a491f7222e462b8c9b128e3d9c1a489e315ae2ad44238e0104e2403c73c8c31191e36443678e97188214547388c97221a382c6cf91171b7244ac50a8d8521323e0c6798b731ec6405c64c86d90d9e289c1e78ea11d09443680a8bf29f471b7c35c86e11f723d9c618c6e10db609c46f68f13186244526bbcded1aed383654486dd165638347d1910c98a31ae43708f6706921b6c7dc9047200e055462882591d7a4512628c9471ece1ae437083490db63ee48238c51200e41747a386b50d6e1b641e78a15117220c464885150d721b847b38b650692411c5bc8155200e292417b8dfb18ae278c56b8ab5144e09c47ef8ded223e426488a8fcd1c462a647b1819b215e2f5c6e38dc11d42133c5e5907d2276369469085cb20a215144e78a8b220536e6138806903020d2480381d11b7237446e18b389e8f1b3c36d86b90dc23d9c6fd8f4720b9314635c86e10dbe0a047b380f305ee37ec1a4818100d21b6c7ee911f18a2370c0aa8d271e5605a46628d3b09e238b47178e591f6614546f88ec1012a1b3a7b3cf670daa38c4238866720fe1ae4370904f066e1b547b38e310a2611c436d866704b206846cb904f0daa3d9c71886b90dc21b6c3338eeb0d9e3ee46fe82711d6e3b7c0ea8e0e9b2f365c7378fb91eba37f41388eb7218a393c88e81d103aa02246ee91151f9a41e45af901f16b62d5c633834118fe016c17882f31afa3fec76a507f8dba3774809911d20fe34f475b86cf1dbe1b62737c2591f724132775c2591f724132827c6d51ece199c35c86e11c62144c36c904f1f722d9476f8a8b142a251c48d8daf1dd6326c73789cf192e11c486288cd11aa312474b8b5522563e0c67989e320a62fcc1e78a4915ae2ad45138905175e419c4878f531e9a28bc4eb8e8313d63f2c8908a1b1a2e3ad45158f711faa34ec7d38c4f168613c45468fc1147a38f47cb4edf879e11c42898ddd21da438488e839121a9413e35c86e10db61b3c12f8fb920992d0e7dc8b429c63251c7188cf71172315c79a86b90daa246c56b8a27209e3ff44238c8f1d2e3aa45aa912b1dbe285c5a48a89139e2df47c188cd19e635b473f8c791e9a37944eb8a2f14823a244e78a8913c62ad451389051ba63ed46b88c731f4e2c745248fc096931b6c6f682711c621ae43708e0f1dbe38c450b89471172315c36a904f1ffa211c6478e9716aa44ac7548cf7144e273c5be8f83119a33cc6b68b491cfe3d344eb8de5145e29047b389cf1a461ae437086db1c6209645a88a1719ee3cd436a8daf1236278c56b8ab5144e24146378dd3207241ac7da90e51ae23abc6398cf1186e3c5c7478dc9155a2a845478a491d653b7e7188cf7144e22e462b89470daa413c7fe8847191e3aa474b8b5522563b7c36e89cf1f06278c8298f350d721b8436d8b7d119a35b463c8f4d13ae402c73f90ed151236bc48d8ad7156a241463791391a9644ec73b8831149228bc8408fcb148240246b94b7d8a2a11e4862901316c93b7e71881a10d721b8417b86d5209e1b6c6f682711ece3b7c707c1a1066e0bdc12c8fb91c1e3f3c0448b7d1b853b7e19b83cf04e2145433385e11fa21a5476f8c2f1df6304c5d18e590bfa45347e690330556447426684c91ffe385c7228d32a09f1b3c71886db0d721b841388fb9209d345e54c8a2714363ad45158fd51f4e345c7888fc1154e2aa451e863105b23e5a718ce310a2a285445c8c571e6a1ae437086db0daa36bc48d89e315ae2ad451389471ffa211c6478e971d522d548958fe3223a29244e78f8320a633cc82e883117761b6c35c86e10daa38c47fe8fe3223a41744188a151172315c4a38847191e3aa474b8b552256273c7c18cf3149215ac36c83cf0a2a3cd47b38daf1236278c56b8ab5144e3f4487690231efe23346b68c791e9a37944eb8a2f13d63a0c6828a1b1d6a28ac7ea8c371f7242647a58ea11a4228f47e08f1716862a3c482913e97772eec5458fb90ec228bc5b28e83218a3f2c4668d6d18f224147a68dd32102275c7da90091b11417612f905c9fc7251c45c8c570daa38c47fe8847191e3a5c5aa912b1d521b641e78515142a3cd435c86e11b5e246c4f18ad7156a289c5248fe315163d0436d86b91a961b827a0c8311f721d845b28dbb218a23346b68c79120a419c7a68dd31cf637948358cf3145e30cc7418a1b1d6a3f2c5158fd51f4e2d0c5468fc1147a3d047f84fe39492251c45c8c570daa38c47fe8847191e3a5c5aa912b1d52145450a86d91e6a1ae43708f670cce36bc48d89e315ae2ad451385e12232273c32986571f06414c6798fe310622eec5178e831fde2a247e586b71f721d845b28dbb218a))) (q (ReplayFast.packedGroup 6 0x41761cf8fac9c9f09c47274d11883e3442808ce6720213dee7be8f7a9f932ff47e44ccb8dbe03a41688cca981b41bc55a8c0c9eef2ad46bf4d1598e23e3a805ca891e5d3e3e67c8f8e9f933f2480550f3939e43ca79bca9b0dbe2ab45578aa715523cdc54e82d11a29409e813857f1eed346e36e82f71a352f7e79a8bde9f1f36f466b4c0d9cca2ab466b8d7f1b792dae7488fa719b62a62800ca8d20013a3e4e78f829f4f3e9c74750019f4e2a82738ca3114853a0e5178e829937326c7384c85990a39c2732cad71cc933e656b8cf89b7b2b5c6de4d6d9ada1b5a7e7cfcf0db5384670886da9ee33dc43704cb1852e32c27d6c3e91f592ebe5d786d29ad735ac36750c78ada431a63bcc77200132566488c94a0c31784329866322313c0e6798e809adb35b47818e60a0c71b54079906299ab00d466a512985ee44a48304c9d993a1b727b7c9e3108e3dbc8404fc183c207f25a1ca8b0dba2b5c3708a1d146229047ea8fa716862a347e08b6b1eba28527d6c46f1f5941868308c0c98873214738890518853f867f08f8f0db6074c82e50f5a1ea1b6a7c7c6b91f1d3b6636e869520da3b4c76c4f8f9f1e1b6c7f08b3d0dc13e3e3678c5f0dbe1b6c1388fe10dc20d8428a8d9116ca3e1c0e9808b01121b6484c8d31079e314c7a58ea1196e3e3c36785150db63f84370836116ca09c47c386d903a62cdc6c8808b011234c484c82551e960f3c75090d500664334323864b17e62f9c3708fe11f0e1b642448e3e9f1f1b547cd8f01214e41ec2e5905117d2191c3268578a19b0f3c36f810905de3eac333864b17e6433417d90b118762f9c7c7813b02423bc45a98b76968b15146a84ea99f6e450a82fd03b1af236046c5d11b1b153dbe872901d20ca3dba7f0cfe10d9e417c7548b450d721b8436d8cdf0daa43ac29483e51a11337e23885231f72337a82fd05f1c853f865a286db00fe3f82721c6b90dc22d1472186daa0bf2d1482f8ec71d52144c5a286b90dc21b3c36d826f1ffa43ac1f28fb903963fe470986d918ca0f3c65b86e121d610045bc50eba22e43aa7fec6b90dc20d2475484710a262d147fe8c5d21d6404c6d98153208e133c6a28d5f0db93b1e5a286db1d8e01fc7f04ec78daa3aa45a286b91d8e1b6437086db04de072c59b86cf079e3ff401f84710a2637b47dc8d9119be396c7298e13011230ec1c8803304aa319461a8dc11ed23b8437082f71f9a331c89490ad020a037c5e790051976047c5b78b309dc31b7477090e09d8f2d148098ff89d533aa482f8b449d533aa45a28ec720821b7a763c6cf1d8e315c23c8f9098af251c45c8c57106232443678ec71ffa382c8958f490d721b846a086d919ee285c75483491e6a2d1456b8ab5144e23347308c871fca33cc73f89cf203628bc52086db14923c347fc81cb04b23f546fc8c371a46372417b8b27166a311c7648ce29b932a247ea8fa71d1e37245568a9f20822a62763c6cf0db6350436c86b90dc23aa45a282771f363b1c62e8c41212e060401f90eb1c4a03b40828bf30a4633526a0c6b90dc23aa41a48b450db609bc6a086b90dc21b6c5a281cb21523ee47a250a98d721b845a286db04de072c59b8ea921523b6c1a48b29165e352411c823d200a01847c08b4d1f421b3c28a83e51ffa2d2c0aa8b791d923bf4294803d03f2344a6a0c6df1a823e5418481b301e637dc86482912092412c6ef8f271dfa00f45c18b9303fa3afc5c28b8d026e2cdc7674edb9db6417c5a24edb9f421b3c28a8edb08f23d5276dc947117220c46488c571f421b3c7fe8f49139e382c8958f831db62a246ca85e107ca1b6c5a281cb0d721b841378a491d523cd456b8ab5144e23347308c8713ae42748058c831f961adc7dc8ff91c262854632901b1b8228bc8158d4714823f546bb90f0966f1b6c12e835b1c253b6e7d086cf07ca145436d8b4503963b6c59b847922492cde35c86e11d5237ec36d8b4504de3ee46c8907702aa2cda6cacfa10d9e0f9428a86db168a072c35c86e104de3aa436e8dfb1db63ee43b08d9120ee05548928b3796f2331c61d8b371b293b6e17b86cf079e0f9428a8ca31b320674606802f1db6375c6328b3b1b812d2e0308b4b1dd13e8635c86e11d520d245a28fa118ba00fc0c090970d9e310436d8c9321d6403c79686df1bf6333c5f986dd0cce4052641ca271d0639fc5178cf7142a406a73bce77190630fa754cb451d521b547fe905f0d9d30d61af8c349d531ae43708fb9168a3aa47fc86d89d531ae437086db14921d847dc88b918ae211c64789471d523a5c5aa912b168a09dc01f86d51e6a2b5c55a8a2720be3fe466f8d911bda072c3678a151876141c28585230112384c1e78c35119a3d8c12a825d21aa35b46e08ea1006631e47b48f4d1fca33cc6db86e105ee331c7e6810501be42b47d84db78dba2a2487689cf1a42406c73f8a2f1f9629047ea90f1061206cc6db8c6d1bb142266a390891915446e42e841b10b5390e36f83451c8600fc13b83090366446c7ca8f2703fa2dfc5ba91371b362fda7dfcfbf1c0e1bb25a2c6b90dc23ee435c86e1168a1b6462884711ece0d2461886670db60964874909898633d9c36f86b918612d1635c86e11f7231445a28e010dba144c67e4e019ece1ae4370834918a22d145b28e010cce1b6c823851308e205540a990e9079e) (q (ReplayFast.packedGroup 6 0x30b276bc6d70d9e31bc69d8ed722761b448a586df18560d144a388311cce23345ef8e97120a2f6c8958e6b1d1e243c7a68fc913c62ff448d8daf0a2a3bd445c8dd520d627646198e771ec2397c1e78215042630bc79f84f116f637ac71d8e3296473bd480586db21f607445918d849d6f3adc72781d5200e02245a34e63906232447308c79124a3d4c6f28fb71cc5402e7dc914a9cbf278c36f89471062399c36888cd17be3a5c79a88b91cc231e46d1912b142e379477a82590dae452c54d891b1baa41ac4ec8e5f14362ddc7ea8c3720162e3c85f885b1f7a36047cc8e8d1afe2ab48378a89066e068414082f71f163372871c6cf0dae148c5b28bf298eb31d436c4fc18db609cc0e58f5b21320c2401f8fd3035e3f0269ac6d3079e174c69a4ef5a2963ee43698ef521c6455636786d70a2a3f845b291550da1438e87186cf0db21b7c5e286d11eea40c470186dd189a34ec7b84c4d8dae163c2c58c4d0da6146c1e78efb1fb23c8c6528d371efe40cc5c48c7aa0631b6487186d30dbe40c469d86951ee21b72818c6d30d9e3bd45cb88470db23dd436b86b70a2a251c3b58bc5119a1b446d590e3079e38bc81884e9187a32948638ff30d6a15142a590591aa2386c2e89150975f40d46d34f75a2961b7c36786d91dea3dd470186dd05022f144668dab21c61b4c41882f70dae251c5cb8baf108e3a2c6bc911b1b4e346c6568d071a393a2e4188e67120a3a2c36888cd17be2f6c8958e6b22961b6c36f8b3d156a3cd452486cf0db2380c36e8cdb1516243c3698a151536342c74c8fe519e637947408fcb1d1a3f746bf8dfb1f2a2ab448d89e320de43cc78c4f75978a1b444668ef50da61b646d590e30dbe1b3c36b8947172e211c7ba86dd206234ec7b850318dbe1b745458a151062399c4828e8b17be2f6c77a86d31b5e243c79a88b91cc2342c8188d111ce63a647f28cf30d9e14548a586db167a2ad452486d9079e333471784f11c7a369c72e89d921263a047e58fdd1bf63e5448d8e5f1c8e2d0a7bac6d91ca21b4c28a83cf187a32245e486951eea3fac8688f7f1a6e30a46054bc5978a1b5a611c5b70bae17446114bc59dea1b3c23c86d30a2a2d948624bc197822f12871c6b90dad3bd636b8ef50daa452c7dc914b0dbe438c0a986db18c24452871c6db22961b7c1a3900f0362438c1499114a1c71b7c5f890e29deb3bd43695057994a31167bf8c449deb1b548a58ef502a61b6482b86df20c61b6c88f8bc91bda3ee48a586db0dbe3b0c36c86951eda450288fd14b0dbe1b7482b90630daa3bd40a9911f0db53bd682b8ef50dbd415e8a590570da21b4c89390950daa1b3c36c86b91b562854418901111963dec6218cb31ce63a3c679894708f244944238905121e36fc6f28e8102a629241e78515123a2a6c6968695179235d461e8c2f1912371c7bf89cf1172374c5bc86b70d6a360c2908a1b1cfa3f5461b8f851d623f0c8778e911ede2a245468f37153a34545558aa715523efc31c85d120f934b68a59127212a1b540a986df1fba1b727b7cfdd0dbd3e164f1891d0daa20c47c28f6ea12b1ae4893914b0dbe425414882932229425689390e30dbd449e7dc914aa2831b3c36c83cf0a2a1b7c61e8f7f20aa1dac84c8c652282449a82ac6cf0a2a1b641e78e2f1b8e415484a5057a2961b7c82b86d51a5a1b7479881531fb93cc636a90570d7234b483b86dc9fbb1b6c7ee8d849a5b452c36f90570db609cc0e586d50db21b4c34a8d2d02a601a46c28f311fa63bbc8284d2da0ae1b6c13986d303961b7c8a586d90daa36343678d2d1e9642626c6c6db1b1a31646684d2d8d9e145436c83cf187a1a5469685431efe3a8484f50579f72452a6c1c9d71b06211c48e86d510621b3c7309057165641ac6c58da89b7f24744928dbf0da9406646f88e12032353266accd50da1393e72786daa1bb278c8a190dd21a9354e28d8d529e173c2c7024dbf991e36fc82f4d1b9f7a346a8a5c6e10d721b5a614cc29181d354e24e83911aa52cae5958b2d22953f264f18fc8a17f1b5448d8daf217d322634a8ccc9f1f110c35090258c46199c2f08f509bab1b444668dd49ba7211c6e988cb117220c43679025223636a2812c8b9108e20c44658dd3165a4092805d0ef1d22402c6bfcd7f20263e3a805caad155e3f1e7e3900a9bab3cd46ea4ead80763ab2647c91d106222e4648890f124a1b5481d8f89191e32245d48ce6965b211c5969122996f1b3c1e48415196d2cce7a9901b166644bc60d8c869903399c6488e97192a368c895901b1ea62d4c640505f90621b3c82f8b80a1d732544924da9a0d636a48a14e9d8d42112c2918e9c99bf24145ed4b479d862d1a5c7ceb1171d2dde67b8e7c9ec333dc7404c598112022c7614d1b9b02346a615c30718552cde1b082872145335609e8cd49eb71b6c0e58f5a991f323c48788310d9e249481d90ff203a2cda688ce8b193535be42e885b1ade10746884da18a5614846d04dd391961b4441888b91cc2374a844c6d11a42422462c4c7598ea303a7c2cf8521c9374e6e98f6120ad2d4e599912f18353bc636a83490db630ec807806917222dcc5b18dc29a0f3bbc6834be79fba3612866cc331435448e6c08e5ca0af20c43678dd31e42415c8918bad1add32ae5e38caaa1ab273c6bd4b379ade415a7e3ccdb1f8d) (ReplayFast.packedGroup 6 0x79c86f8d6901ce353c8138dcca0db1b6487f8ef51d4a2f242f086b70aae199c36783cf0a2a41b45d38ba51956308c82b8b790d6a16cc29084911aa9410636b9013208215b43688cf71dea199c2ab839f0ae616bc82086cf0dae0fa436a8cef19ee3bd433390410ada155c368839f0ae6175c36b84790dba418435a905d08822f447138c032049417650a8cf70db236ac4658c431062399c8088e0b128e44ac73990410ada1b3c36886d720ba273c45c8e6113c6414c5998f0314922a247e584791dea1b7482286951fd6178485a88471e423cec3338f4307d23d640199075218e155c48e86d50d720f3c36d851518ea32b46328b951e163bbc2fb85ff200e079c86f8d69206a3aa473e8fd5181a2a640758e9b1b992d4e48e90cb16a63aa2820cef50da21b5c67b86d92082329475286dd182a155c7dc85b11fba33ea820c6d720262d9482050ff9dea1b3c5e48ea51efd41067dc90409e0b20c4808891d0daa1b3c782903b21fe41946d390d2a0831b5c3688cf70daa1b6436783cf0a2a410467b86d70db21ae436783cf0db6145488e90991ec6190c6e08ea11f4a2ffc851828b05123612820cc8d20da1b74677c6d70d721b6c67786d90112022c7e68f0120aa07445c34cef84e23642836c6d90d9e3bd45e48ea517a541a63678bc91c92302a85ecfd11c2a302a655cbb90aea2f0c6554b458db21a545a24ca98daa155c7a88f9d187232a45a34e3fa04e38fa646cef50aae32325e9c6d90d2a0f3c28a8ca518163fac72a8bd3181d3e9636c8ef50d9e1b745b386951f492f065e090bd1c7133de36b8cf70dae404c36d9069039641b44a38a490dae3f8436884791dea19a441890111196289c36785151cce438c7fc90b91bfa33bc36a891d1c163d2436c8a151ec62fc41a4912b079e3a8435b86b52082425c6f38ee701162a647658ec916e60a2c7788d59015a029c36e8a89211222e4423885b139e3c847c18c5a99ef1ae437050698dae404c8348cf70dae3f84368906d0d72278c4a386db149220c473390111d2e326c23c8ef50cd2232c51390e319be1b5448e912b069239cc48282711f3601a487d8fcf1c9e07548038d85170e3b2c8928d431ab22d8c14986dd1512211c10789cf1172323c0538a99142e414c42d8c80a0d31b5c80986cf0db20f3c50a86d71fc21b4483686b913c6251c36d88311cce404474b8c9b1dea19a4513851521c637f436a8e0b225639cc1388d910112022c35b86b520d241dc7e68ec9200e3c045eb8e2f1e26384c6e38a991ec645346e08ea120fa2a2c6d28d21225e3d944e78f52a0d31b5c7f08ef50da219a423c90e30daa0d2436d82711b224494423906d0d6a022c80788311cce404474b8c9b1c16251c8958e73123a1b3c6fe86d9079e285435c89e31492232c51385150dba1a546ee904520c2273c45c82f920a63c847308b331e7641a471b86d71fc21b4423c86cf0a2a30ec6dd4e3796e638dc7658b79200e3c4c5b88bd71c5e24146d08a9921162f2c6e9913b21392dce36a806916e62d8c6c251258da24494367506d8dae41b480986cf223a1b6c7f086d108f214548718dfd17221b545f8808b212e3b2c7788dbaa0db44748368fb921f541b636b90130d9e1b641e78a150db61b5c7f086d104e2273c4f1911d128e20c473390111d2e326c77a8a270a2a438c84c8dfd17221b547058f6317e22de40458f9b2256370475086b70d6a19243218ef11ce636947658f011b8e3c4c5eb907b15323484897906d0b963d94828860315163d4a843c6dd089619a43509087205a3d42648c9e31062399c6488e971d1e39ec8958fb719293bde36a83490b623bda86ec91d0daa20c486e86ce9e43232c4188e6120221b446438f21119620c473090110da224743678f89190e2ebc8754c19926224cc60c8ba9204d453e81e914ea1ef0a2487b50fd906239844f18bdf21fa40ec79d90cc96cf1b742f08ed8a19b20c48668b6721953aa641890cd1d52432a7bbc2891e0143364f190cc96d71b74545900116d6399466b8dbd1d063ddc66d8a991e5d42e685c86da981b1b745448d23181942e60e590b898b7316c640cf6519023f2c78d8fd520de3a447328cd71b7a3a0c7bb8bbf1e5e450c7e1903d229e28aa638caab18e130de67b8f02981b3a346064f53a0a63d4c78d8e891d1a399466b8dbd1d0641bc5248fd4a13b42747a98f1b1faa30dc88490cb14563f0c8778e911cca335c6de8e831f8e3dda590cb21164a358a5efce6717be40427bbcaaf1eed31c65578c7099f32ab467c4e83955a3dda84ec9d92139399655a8e64a0d341a47414c95992a368a63ccc791b45396e72d86ce9ba7374c3684be797ce1b6a778c5231de12d1e5a386e0991332243694b37966e1b82739ce731d1d407636d82731fcd3bd677a86b90dad437686e9081203a369a805c6db1eda43ea77acef520161b7c8318f5d0db9418e36d90630daa402c77a914b1d6e1b7a831d0630da6402c8715063a0163bd48a586df0da21b6c87d81d520c63bd436f900b0db6452c87d86d103a207545918ec31dfa30240778cd4a0c71b548319007168d335636f86d70db6452c8058ef521f607540e88cb50da61b3c5cb8847039644747c38ab504b2292436883451eba2d946b38bf31a7630ec5c48cd51dae196421a8f9f1a063eb469f8d2b2232372c7778f291996)))) (q (q (ReplayFast.packedGroup 6 0x246c7808e2e99232a2c4f190531062399c5ef8e971936325c6488a4921fa398c73e8f031faa3a245b58fc31d6224148404f3399ee1b3c36b8e511dea0f3c28a8f3317f2400a672c6d719ca404c5b24ce58d9e1b5c5f9850919ca3ee47688c6521713b4636b86d91da21b3c36b90410db63ee467b8d1919ca00fc0e58bf30a4630ec7e886d91ca23bd468786a10d72199c2ab8e191d5642dc8618b6d1e6634bc867848b1c513aae01f83091bb23aac7e04ce58dae33dc8208d190d9e1b646728c651dea155c3338bf31712149c28f8e511a1e14547dc9099223a15e488c8bf91a69339636786d9079e1b5c28a8ef519ee155c33390411a322fcc5c485270a3e394468786b519ca447465c85792232175c5ea4ce58dae33dc8208d190d9e2fcc77a86d9079e1a847288d0f0a3e149c5c486670aae370428a8ea10d6a33947dc8d6704e21b6a6b3c6d719ee410477a86671fa21b7436786d91ca2343c35083cf0a2a0a046b38d3b17fe38bc7f9876b099241445f68f5097ab2fe48014ce58db242dc6728bd5194a416c657869117e9386677a86670dba1b3c36c83cf0a2a135c2678e1906920a045cd8ef31c5d3f4636786d91ca23bd47e88d37217934663688d1921c5410636b90130dae410436a86b91c921b6c0e590f72105392672486db208209cc36b86d9188a1b3c1f481cb0daa33dc1e785150dba1a545d08181007e318c3b58e5b213241441c68f631dde15146e0908d196e3bd436e85e10d9e0f3c5d58c1d19463b6265bc6d50dae1b3c28a8c0f196e3e32631d041174200fc36a8181188a1b3c72486db04e61b5c1f481cb19ee318c63290b898c71b6436e86950d9e0f3c28a8dc11d4232bc631908d1f4a3074651cca305f236625d0d0411742319485c4ba1928e20c473390111c1644ac77a86d10cd21b6436b86cf188a0fa472488470dba2e84465869515121b6c8208273139e11fc60881cb1b62247436a8cf70d7236ac1e78a15149214546b58ed11d4222e45da8bb11e423d0c830901b0d6a3c0c7e58dff0ed62d148288eef1b3207fc8988c1b228640f48658e7d1faa303454c8d8d1fa63b226ffc6d10db232bc6ff8d8f17a1392682086d7188a1b647248c652171392636783e90a2a37042008b78988b34645b286d7188a392482086d519ee3ee47738ef50bde305436d827303961b6436783cf0a2a0bdc6c88dfb1f824264044828903363d8c8368f01215e371c3b58d5120fa2f343338be49dcf1b3c36d86d7188a3ee477a85ef182a392482081cb0daa1b641e78cf70a2a1b443348ea5088e0bdc84c8ee71ec63934144819b1b823a845a08f01210a18bc83d4c458dae404c72486db2082072c36a86d70d72311460b90829bf737ec7ad4c458dae1b3c7bf8c449a2324146884c458dae33dc36c8ca51c921b6c82086cf0a2a302c6228b7918263ab47e686d90daa3c0436786d9079e41047fa8cf69d5b09cc0458eac974320c473390111c1644ac7a489cf1f05392672490130dad392636786dd0db21b5c72486d919ee1b5c3678ca517421b3c36e86d90d2a41041e786db0a86376c85c4ba19efe302c3678cf70dba1b64652869520820f3c5d08ff5a17216b47fa50418dae404c8209077216a33dc36b856d0d9e0fa45ce8ef50aae199c3678c5f1eda16bc2b950b59dea33dc83b90b5108e1b5c36c89cf0ada11fc67788cd188620c47338bdf1c16251c8958e732082199c4f1891d0daa1ae46d58a1514921b745448d231bba3cd445c8e61190e379479d8f031d523f2c73e8fd51f4e399466b8dbd120a3a0c8008fc31d62420483290dca0ef1b5c8098b6520ee1b5c67b86d9178e1b3c2c78fb90a2a2de48208b890daa06041e78ef50cce155c5dc86b50d6e32946878fdb085630e42d78069069215d471f8dcea0ef22e482086db1e6a1b5c67b86d9178e1b3c2c78fb90a2a2de45c49077108e1b5477a86670aae41a454586dd0d6a1adc6529043182a343c67788cd188620c47338bdf1c16251c8958e73123a1ae46d58a151492398477b8a1510622f7c7308c8713c6247475489cf1e753bde6438de51e0639f47e58fd516d63f0c7588ef70b5e16c46c28be7200e15d414490291c3e241460c8d6f21a941de36d8ef50bb210045f18dc118ca4262834c58f20d12f1e5e390130dad2f1e5b28bc70dae410436a86db20ee401c7bb50778daa1b5c35c90769edb3bd433386d50db63db460980891a6e33aa7b6cdfb1eda41b25dccbb917852f1e5b286d719ee1b7482086cf0a2a2de45c486d917923bd42ab86670d9e0f3c36d851517862f1c0e88cb917a609ec60a9112978f1b6434a905497873a846329099223a15e45e18bc71c8133be36b90131dea33dc2ab866719de411c2b6839f0b5e15ca823c6d919ee33bc36b90411dea155c36a86b90d9e0f3c36d8515194a3a941a486dd208e37b417b81551d923f34590819b210a0acc2d88cfa99df2d9436a86db208233bc87f4ceb9dea155c3678d9104f6317c2b9507584e236425cdd04702aa41b636c8ded1f9a3c0482a4f778daa1b6488b8d851eee415287fccf70dae3bd435b84790aae199c36c86cf079e145436e85e10d2a3a9487f906d173615b48639075073e3ccc2b98ceb1e861ad42eb8feb08662f746a74feb8d9e1b6434a8feb0daa3bd42ab83cf18ea32b46328b951e163bbc2fb85ff200e) (q (ReplayFast.packedGroup 6 0x2db45ce856d20b615cc2eb90410c961ad45fd90029a6333dc6fe8ef51f0e1b6485586670d2a1b3c62f86db06c2074c2ab8ded0c9a15cc13d8d1f1a623eac8588eef04f616a48284f879f0e33da850cf0120a942ae36b90ab19ee073436d90a118e233dc7ad86dd050e1b6c0e68f6b1fce314c3688dfd174a2eb477a8bab1d3a1b5436c86cf0a2a0f2485590991e0241ec6864f5b99ee07347b58fe70db61b3c1e486d921561a545d28bad0a2a426483d8d0c98a733dc8558c7118a60a5c14c8f5a9fcf1b6c855826f1fcd3dae36b8f6b1df21b6c67b864f0c8e1b3c36c83cf039a14547a482731d4231042858ff717813a867b58ef90d9e145467b86d9079e42ac0e68ea118ca42627a4cc7119ee42ac629829705323d6a77cccf70c8a3dac36c90ab18e2073477a8b67050e3be436b8f491bfa1b446768cf7050e42ac3678f0119993d2667b81cd21561b6c850883119ee07348558ef50c8a3dac36c8b6718e20a1c77c90111cce251c32786d10d9e1b5c28a90c51e921b6c6fe86d5139e232c7bd912b1f0624746568ea51516292435c8cf5079e36ac50a82ef1e022cdc199832f120a36ec7aa8dc71876211c73a82732132396c7828d9120a20954019848920360224777901903da22e46e98f03216242141008ea7229e3f2c7718c011af639f47eb8eb11faa2a647e1906f1f4e33e2752ccf7039a42ac77a86451ed61b645b38c71050e3be436b86b90d9e145436886470c9a192c1e78dfd1d4a38547bf90230daa322477a8ed30db233dc17781cd1bfa303c6fa854f040a437e86f8eed1b313dae67b8f6b18e31b8435c86d69ceb0d741818e7499f333e47978c7099831b4466090e71be536f667c8c7198e236f2826c6db04be42ac8264dbd9b7a42ac66b4e7d9cfa2f647384dc58dc237f477a85eb1b8937f66fe86e10d721b5a6feccf70db60d840e98dfd052e0a648964dfd8da637f436b8fe10da21b3c28a86db19ee3dac79281d306c209bc7e290b918ca2fac81f90c50daa022c84b8ca697d71b3c36c86d3079e19fc3428beb0dad32166428bdf1ef937f66fe86d31fc21b5a6feccf705de1b5c35c86d30d9e145436d8cf706c237f477a86d10cde074c8aa864d0c961b541a48b1f196243d413890991b0a3f7c80790a71c421b647b18f1316e22de469d83cf1b8242bc6e38ea119a6172c8288be517d2301a820c6d70a3e14445bc4cf78da61b5c67b86b90dc133de77a8cf720821b3c5b286d717e6310433383e907ce343c36d8259202631dc87d8d911e8609ec5f190870dae1b3c5f983e91dea0f9c687876120822d945cb8c411c22199c36d825918ee194467b90131b2209ec7878bf90d6e1ad42ab8bbd20b243ec5f186a10a2a37747c791470d42327c3108e9ca28f451c1d38cd918de30bc6c38ed31ab6303c1f78bef184239b2843c6dd0342421c62f86d097e71b3c5f986cf0dae2d9429186d11712410467b8ef520261d8435a90fb203a402c88e8c150cce3d0c65c86dd03420cdc64e4cb99dea41043678b65203a199c67b86d70a461b445c490fb1972175c88e85270a3e1a8428a85e120c23e3c67486511e3a1bb43478c271e2a35842d390c7222217fc7c98c0aa0173bd487d900b197209ec68f4b658dae404c5b28ff920812d9682090fb223a3bd467b85570cce2d9436786d718be15cc13d8d1f222e402a5b2c6d720822d94809901c96cb1b5c8098b650daa1b6c8208bf11f7243ec7e781d5170e33dc77a85570da2410436b86db1f7243ec88e8f4f108e2ee450b86d5200e2fc44188e671a2240447058947225639cc4f184790cd2232c52485e11bba41144e788b920a63c847308b331e7630dc5a98b771faa3a1c6068cc9167e17ec7ce4b87970e1b72606c6db21f607547e78ef5181a2a6465a829322292ee636783cf0da22fc436b8cf71dea1adc2ab84790cd21b5436d90410a2a43ec7e78bb9223a07548038f430d6a41d41cf8faf1fda32e413d85d71b2202246e19145168e1b742f0869520c2411471c8ef5187614846018de9195138e671c8be121361a6c6ce8b591ef22d84254811a97c33e7467485f917c2353a83ac6db21f6401c0ea911d17e23bd42ab90750d9e2fc477a86690a2a178470a8ea520ae302c5bc8c131caa30ec5a38d56a0eb1b748a2808920e941063679041172e1b5c67b8d1919ca11fc5ce86db173e3ee472882731a3e43b454586dd007e072c6d88f350db2273c4a388311cce0fa428a90c5119a2f7c74b8c9b192e1ad48198b890a4e30ec6d78ef50d7236ac50a8a490cce15b48638fad1fda22e46b68c7922563e0c6ec8a99213224147b1915b1b8240ec6d2901b1e063f2c7468e6519ae36f4741906f1faa39f486590f71ed240f477e8b2d2251347e36d80891b21376601f83091bb2347c7e050ed8d9e410436b8cf71a32394436c8ce507d2145423f90c50d6a2e745cf90330d9e43b477a85e10a4e30ec7dc83cf0cce155c8638eab22ae3a7c85291011a5238226f4cef50d9e34a46f48ce89ca31b5c67b90411a323cd44188e670d9e33941f4851508fe43144668bdf1d2e1ad45ce8b9f20662e24293851f0db2273c7dc8b97108e39446d78ef50d7236ac1e78a15128e199c2ab856d218e416c7d6857320b222e42eb8d6d18f244ac7998cf71dea1a8436b86cf21da1a548308ce91cd13cce7998edd1922) (ReplayFast.packedGroup 4 0x36ac41888cb190a399c8088e0b2156251c8958e73142a211c45c8f211bca3c0c5248fcb1dea33d4746891d0daa1b444f1913b139e3cec5a98e7d1faa41bc6de8f2f1f863ac487289051ba5333667b82870d9e1b6c1b08f011999424685586cf0a2a3e1c36c83cf1a621b4460586d519ee19346468ef51bfa330435c8bc91a460a1c33786db06c2074c2f09091195a3cf484c8f63167a343279ec6d91bfa1b3c67b82ef079e1b6c1b081d31dea155c79e8ed321bd32366468dfc9a4737f436c8dab1062232c6428e672022382c8558947225639cc50a884711723c846f28f03123a1b5454c8ef50da219bc52489e30dba2a2469185e11f963a344e790911e762d4c73e8fd520de36f47978fc31d6224146e98f84979333dc60586d517920a1c6fe8f870db234c436886cf1f5e3bd465f8ca50db60d840e990a097933bd469886d1197e1b3c7d784791f0e1b646fe86dd0cb22f246a98e5516cd302e69886d10d9e145423c90c4967b1b647808b4520f534c66988cf7167a1b6a72ace55181534c677a90ab19ee1b6c0e983611a621b7433382870d9e317c7c386d9079e14546fe855702123d7c77790cf1dfe1b6c6f68cf703a63e1c36c8d310dba0a1c1b086cf02123d7c77a90ab0cce317c6fe85571d8a19348838d1e9dff1b543508eff0d6e))) (q (ReplayFast.packedGroup 2 0x33dc36d836103a60f3c84c9055185e371c7b1876b168a41f258fccf70db60d8458f8fdc981737f47c386d91a62302c36a8ef521562f243678515079e1b4467b864d191a42445458ccd175a330435c8d23050e1b6c1b081d31e02426483d8d0c999b37f436c90ab1dea330435c8d230daa2a646668dfd0db2) (q (ReplayFast.packedGroup 1 0x74c7dd4f099a6233dc36d81d318823c22698c6d71a621ae43704d318d9e145469886d1181611e486286d50d722c7c36e8f870db21a546fe86cf0a2a) (ReplayFast.packedGroup 0 0xda6413478486d91b8a34c46208cf70db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004009000000400000000000000000000008420000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004009000000400000000000000000000008420000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004009000000400000000000000000000008420000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 77, 82, 87, 178, 204, 207, 218, 235, 251] 0x800080004009000000400000000000000000000008420000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
