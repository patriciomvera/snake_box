import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2744688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x106605262)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12a824)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb355f2bc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11de34270)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21a433865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcb58f240)) (leaf 0x16a29451825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xde13c1780f)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x130830)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61cc29833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c678c7)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1368bc)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12581a)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba16c2684b)) (.fork (leaf 0x14224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1338b6)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12c8a8)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xbc5712e0)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x125643484)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x18620c21803)) (.fork (leaf 0x2022043f879) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1e61d439863) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe25bd24e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x110197) (leaf 0x63e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c64869)) (.fork (leaf 0xda1ac3284d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x20230440841)) (.fork (leaf 0x13e2444788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b414)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12b826)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11b806)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x121e3c272)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1422741081d)) (.fork (leaf 0x13623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1035ff3fc)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d439865) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1378be)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdcdb2362)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf75e725a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc05792f0)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11f88e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfcdf225c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021c434831) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe0dba24c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd4da2246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44e88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x132834)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xeddd4254)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb5563234)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee15c1b817)) (.fork (leaf 0x1922a444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c678cb)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x117e2826c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10d613266)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x85)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf55e3258)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11d80a)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x19222424809)) (.fork (leaf 0x14622c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xff5f73ec)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1e61ec39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe3dc024e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e22442)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbe15c27847)) (.fork (leaf 0x19e27c4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47b8b9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb956b236)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a844)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd159b244)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x13a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1318b2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xea1cc32855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb155b2b4)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11be3026e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12689c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10fe18268)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf95eb25a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce19c31847) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4d82302)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x640a813024043084)) (.fork (leaf 0x1021f43a83d) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf03de)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021c437851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x123896)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x19a2744888d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x107607262)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf21dc39837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xecdd2254)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ee36270)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xd219c32829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x121812)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x101dfc260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c668cb)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11762726c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1a224446889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10ce12266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43a839) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf45e1258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbd5732e4)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x126645274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc8589310)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1322240c809)) (.fork (leaf 0x20220438861) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfedf63ea)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac568ab)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124898)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xda19426845)) (.fork (leaf 0x19e27c4888f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x109e0c416)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xee1cc2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122894)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x15626c45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x103e003fe)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1d439865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11ae2e26e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdd5b3364)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2744c895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134838)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5a034)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf85e925a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc157b2f4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8623e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3783f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12f82e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12781e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x108e0a264)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1dc39837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee5d53a8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb6565234)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xce595242)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x102dfe3fa)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x118e2a26c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10de14266)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x87)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12d82a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xbf57723a)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xca58d240)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14624c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xffdf83ee)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e61ec39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe45c124e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba354668c5)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd95ab248)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c2b847)) (.fork (leaf 0x11018f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ae0e41a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf25dd256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x124e42274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd1d9c336)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2444688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x105e04262)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeadce252)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb255d2b8)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x79072)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee25c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12c651278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xce18c23827) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc4581300)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021f43d875) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfbdf025c)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021c43786d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9611421803) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19a2b44688b) (leaf 0x151872))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf21dc39857) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12a8a4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a804)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11e635270)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xcbd9031e)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x420740c815)) (.fork (leaf 0x13224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1308b0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe5dc4250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a233c668cb)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x116e2626c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1942682d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12589a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1a224447889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10c611266)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1021e43a859) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf3de0258)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbcd722e2)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125e44274)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc7d8830e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12222408809)) (.fork (leaf 0x2022043c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfedf625e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe2dbe24e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee39c5b8a7)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c54869)) (.fork (leaf 0xda1ac3282d) (leaf 0x141852))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xba15426845)) (.fork (leaf 0x19e2444788b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x109e0c264)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb7d68236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12263d272)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x122814)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19416825)) (.fork (leaf 0x15623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x103e00260)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21d439855) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x129822)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738e3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11a62d26e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc32863)) (.fork (leaf 0x16a25449815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10e615428)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5702e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf7de825a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc0d7a2f2)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129e4c276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc658523e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfcdf23e2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba372)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2744680d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1328b4)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1dc39857) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xee5d5254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5d64234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x139842)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21a433829) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcdd94242)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x102dfe260)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de3ac678cb)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11862926c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3582f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2644a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf5de4258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x11d88a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18622c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf825e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe3dc037e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11562326a)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa248)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ae0e264)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xee19c2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb9d6c236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13a8c4)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd1d9c244)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2444688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105603262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d432855) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c63126e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdedb624c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2744a815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110619268)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12e8ac)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021c437831) (leaf 0x145e84506))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd45a1246)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44888d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10760740c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xed5d3254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4d62234)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x121892)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x19226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac668cb)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11762744c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdbdb024a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb215c2a853)) (.fork (leaf 0x1a228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf4de2258)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xbdd742e6)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120810)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15222414809)) (.fork (leaf 0x12622c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xff5f725e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc5a8b3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e2226a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xea1942a845)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101f7)) (.fork (leaf 0xfe1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12363f272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd0d9a244)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x131832)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1d439855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe95cb252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b62f26e)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12681c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1348b8)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e80c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc758723e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x14620c11803)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12f8ae)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12789e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2026a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10f18d) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10960b264)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xeedd63aa)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6d66234)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61b435863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1035ff260)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6b8d3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13783e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x20238440861)) (.fork (leaf 0x1aa2744a893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10de14426)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12d8aa)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21a433865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcad8e240)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1341680d)) (.fork (leaf 0x18624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61cc31833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128820)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13683c)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd9dac248)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x12223c46889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x133836)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c828)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xbbd702de)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125643274)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd259d338)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2744688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x105e04406)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeb5cf252)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1388c0)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc357f2fc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12ce52278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128a7aec4a31eb70c441878eae9eb323dc0e5893b038d3d5e47c88ef1ea60e44757825105693d5618182ff1d5d3d4e47783911ea301fc0634f4f860e0c147574f098f5a3c227a6c2d905be3aca7a5cd811b213c067808bd69e933c045ea4f479e022f4a7a2cf0117a13d0e7808bce9dd73bac5754f419dd62ba279fceeb15cd3cf67758ae49e773bac5714ee39dc62b7279ccee315b53cde7718ad89e6b3b8c56b4f339dc62b5276aced5157d3cc676a8abc9e5f3b5455d4f2d9daa2ae2795ced5156d3ca677b8aae9e4f3b8452e4f259dc2296a791cee114b13c867708a569e3f3bb451d4ee79dce28aa78ecee714513ba67748a1c9dbb3ba450d4ef3941a3bcc76e89fe9e373bcc4fd4f1991d21c3a78bc8ed0c693c5647486269e2723b42c74f1191da156a787c8e90a993c363f689a90fe13c2e3e08f0990361faa783c5b70da53c161868eae9e073ae42b887b70ad13c065e58ebd17993bfe35786b10d661ad475a87a90f56242277ec17311e53bee41f88411d613be647c82b51b8a0af2732ca33146a3b662bd88f49da7163404688f69dab2acc75d8ab49dc72b445698edf820e23ca76dcac1126a2b0a76bcaed15de3b9609c88f29dd72b7c7618ae09de32a8454f8a77126229e277bcef7151a2a7277bcef71de23b8452f8eef14a23bac5208ee714623b9476b8edb1dbe3b8c76a8ed31b1e36344e04ed39da6273a76aced513b93b8e77189e69dbf3b7c4fa4edb9db6281276bced714293b967728a229de33b847778eed1dce3ba45398a7514c629745268a4f148a28f45158a1d1de23b7476c89fd13fe27e44f68e6513d53bc65068ef114113bde7708eef1dda2a245458a7714f23bd45378a5d149e28ec519892714693bd653c8a7714c224b45314ef39de627a475b89ea9de73b644f64ef18bd623c2770ca531d822952777ceed1dd628fa776ceed1dde3b8476e8ed9141e284450489fd13fe27e44f68e6313d53bbe7748a1e9ddb3b9c5164eeb9dd63ba47728a209dd73b9c5174ee9942e3afc50c4ee7944a3ae45134ee59dae3b845094ed79db63b5c5014edb9dbe3b6c4f94edf9dc63b7c4f24ee39dc63b946c68d8b137d3b9676989cc9dc73b544ed4ee19dae3b745004ed79db63b5c4f84edb9dbe3b6c4f14edf9dbe3b846c58d8913793b8676989ca9dbf3b544ec4edd9dae3b644f74ed79db63b5c4f04edb9db63b746c48d8713753b7676989c89db73b544eb4ed99dae277c76c8edb1b0a360c4db4edb9da6271276cced513a53b5e76b8ed91b0e36144dc4ed99da6271a76bc9d51dab23ac4e84ed391ce270a768c00912fa002a767c00912f6002a766c00912f2002a765c00912ee002a764c00912de002a763c00912a2002a762c0051232001a761c005122e001a760c005122a001a75fc0051226001a75ec0011222000a75dc001121e000a75cc001121a000a75bc0011216000a75ac8ed11d22412759c8eb11ce240a758c8e911da2402757c8e711d623fa756c8e300153aae46f800a9d5323640054ea79126002a752c89100153a8e447800a9d4322340054e9f9062002a74ec82f00153a6e39480069d331c9c0034e978e4a001a74ac723000d3a4e38280029d231c0c0014e8f8e02000a746c6fd00153a2e37d800a9d1318fc0034e878c7a001a742c63b000d3a0e30b80029d0318540014e7f8c26000a73ec597000d39ee2ca80069cf3164c0034e778ace001a73ac565000d39ce2b180069ce315840034e6f8abe001a736c535000539ae29980029cd314c40014e678a5e000a732c52d0005398e29580029cc3001c29480049cbf001c29380049cbb001c29280049cb7001c29180049cb3000c29080009caf000c28f80009cab000c28e80009ca7000c28d80009ca3000c28c80009c9f000c28b80009c9b002428a800a9c970024289800a9c930024288800a9c8f14340044e458a160022721c5090011390628280089c7f140c0044e3d89ce002271dc4e5001138e627180089c6f12240044e35890e0022719c485001138c624180089c5f0ebc0044e2d875a0022715c3ab001138a61d480089c4f0a140024e2585060012711c2810009388613f80049c3f09f40024e1d84f6001270dc2790009386613b80049c2f09240004e15848e0002709c2450001384612180009c1f08fc0044e0d847a0022705c23b0011382611c80089c0f04640024e05822e0012701c1150009380608980049bff04440024dfd821e00126fdc10d000937e608580049bef04240024df581ca00026f9c0e3000137c605080049bdf027c0024ded813a00126f5c09b000937a604c80049bcf025c0024de5812a00126f1c0930009378604880049bbf023c0024ddd80ee00026edc0750001376603980009baf01c40004dd580de00026e9c06d0001374603580009b9f01a40004dcd80ce00026e5c0630009372603080049b8f017c0024dc580ba00126e1c05b0009370602c80049b7f015c0024dbd80aa00126ddc053000936e602880049b6f00c40004db5805e00026d9c02d000136c601580009b5f00a40004dad804e00026d5c025000136a60028023000d369e0028021000d3696002801f000d368e002801d000d3686002801b000d367e0028019000d367600080170005366e00080150005366600080130005365e000801100053656000800f0005364e000800d0005) (ReplayFast.packedGroup 6 0x31a86dc8fb116a09741f44f699ed223f286cc8fb04b2108c1f650d78af215f447780cf123a032a86ac8fb04ba12e41f450d389b642d27cfc8f70b163e7a868c4790246112a867c5430ed14336322864b1d61432e11988f70df223c2779c22104213ca611082111deb06a40d38eae9dc3162c2fa4eef806e056a776c64d0c9e3ac277bc8fb077a11441f4507388fe41ca792ceb70a6d3c9e6fa8e171d5d3b5647b86310d621a9a771c7b70f663ac2775c349068a241a76dc7ef135a1faa863d0c71db63bac7718f31159e3b547938f251dee3bb47778ee1155e2ac477a8f2914c629845508a9f146628d405a85c111dd3ca651d8a4f1e52298c5508a450bbe23c2794ca5d1496296c5388a85151a2a62792cf2514d63ca47788a809e4f3ca47788f27150a2a6c77b8ab09db73b5c57c50c796162c248638edb15f5431e7988acb1e723d04774ced715ed3cc67988ee91dce2a6c8638f27150d3ba65568ee7151a2a5a773d0c715062a0477a90c99e46299a863cf231e4a29b2791cf23218e43247738ee9218a3bca864ce651471431e8558a48a18b23c450385591411430e5de8ec7177d43065fb8ec517f142fe602874d180d42f64788cbf105a330285dc8fb1a4a41446934ff39fe623ea78fcd711d9e35ca85ccd791da235ea793cf2514e23c9c8558eef14993c9679290b91cca3c7a85cd0ab149539965198a351cca020c47750b797d609d45f450b5838623da859cfb51d621cf43f550b181f606040bd50af91fa3f64856cfb5114542ae5218ed3148942a661b8c4b189a30f461f8c3112ca30a2853c8f302e637dc0bb4ff191f215244048ff0a14b3ad47608eb2a14709b414f824aa1431c343b8509f8d661ac47ba50999d7a0a4484c509d8f3e242284dc77d0f0e15548498eb50f2e2422849c79521254266129824aa12f21a44d58864a12b1a5c47a50938f363ad2848c59d0a7e14da847c7bd0ade15a2846c59b0b3a3ac2845c2f10f2623e2844c8f711e216042fb8e790d51421e47a88b30d25421647a8e871d0a1a4a840d0810d7e3f1a841c68f11e9420636086c51ee941fe17982eb1d6541f647b81c90386022475981d5039e241a83dc0891d653c161848f04a0f3072c47b5077895223f283ac8fd118e20d44514e1d866e387419e507384e61042838c12d08ae0572837c6051d6941ae47c82bd1df223ec1f883e91c4a41aa836c03f019141ae7008eb2a0d31b6436e88ef00860322833c5d911dd419608181c2a0c71cfc3a28eb0a0c323ec22983bf07d1417e21184251d65417605280a91d5d416e7a682b6a0b3084410d894f0da5415e25c83bd095d415643b887b11f6097415a505391f60eec431505188ca21e447c504f81de3f02826c8fb084a03bc1f6504b91f6109407783eea093047c7c8504784d6108c822c41b127210527fec2f91ff9410e40a881f121141063e585bd0fd53ed63e58fb4a07f1ccc758503d8f921ccc3f6503b8b421fda81cc735107e219281bc93702f13f5e4438fd6a06b20e441b8eb0a0672c9c59e50318c0e1824805502f90421fda816c5810d5140ae4c185fea0130ed48044fdb917a3f6a807c809201d40a64798fd112723e2a813cd391d9634ea808c809202140964a38210a04708bc7ea5021991a0d34647501f9a0a341c42888531d69407617c84a89da73b4c478501b98c231d280ccccb1d923332806cd5b2019400e80188f8a02f0f1c251501592d212aa809c6ad11ed40463968fcca01f16b439687ee9fdf3fbc6b2500d9fde358a805c8c111722422804c4b90959401e4798407080205e2802c26111f5400e3bb87730ed5400646086f511c93ffe2cd85689ffb12e42534ffb8b5a1fc27fcc32112ae0c8a7fbc8f308f23e2a7facd05084e341a7f9cd4f097e35427f8c8f90ed2268c3b34fef9abe3b346b04fed8e661f2438487069fd720242d088251fb93fa64048fcc9fcf23cc7e889391f153f9628088090e5a3f327ebc8770e5e3f5a7f1c74f0eae1e027f0c6890d0e3ac27efcf7711453f7639b87ee9fa71f1c7e94fdb918a24227ecc6850d063ac27e2cfc511dd3f5e41a886a9fab067c1074fd38f8a3ac27e8c17d11e53f3e47b86ad13361a927e6c5a11f9720843f74fc99cf23a2475a4fc78f1a1e3c4844fab9f5623e27e2c5d3131617427e1c8bb118624227e0c3ed12ae0fba7dfc10508e605fa7dec77f13461df27ddc8ef0dbe3ea27dcc41712ba10627dbc7c110361fd27dac7c91d613ece39788669f631cdc4334faf9d9a13a27d6c4a711f93eae395870b0ed13ea647788090b5a174a7d3c28f05123aba7d2ceb51eea1c543c24fa391f60fa41f88e0108463aca7d0c8f3020a11cc77e4f6385323d8a7cfc8f711961a8a7cecebb0cf6187c30c4f9b820a10427ccc8fd0cf63e5e45988a49f2b03bc7c74f939d76187c32286189f2308644a582129f073e0c37f4f8f86960d1c7594f8d8692132419d4f8b82ee23ca7c4c8b110fa23827c3ced1111623044724f8591fa22bc45c8f789f071afc7c0c6bd1ee93dfe37086e712113df63c089a10f093dee45988b506393de645488fc9eef20ec41e8eb09eeb1e443c58eb49ee71d1c443877c9ee312e42524f6f91f2151c3c8876c9edb0ed42574f6b8bae23ba7b4c4d109453d9e3eb87d91d693d962ed88ee9ec70a4c7574f6189a2134c3544f5f89aa)) (q (ReplayFast.packedGroup 6 0x2d145ad5213968e2d72863d0c7166948468638b329e472a4c79d4f319e623c8c5344f3194ca29fa7a5cd691e953cbe6b38f4a9e7335a46b64f419ace35b2907d20f16393ba69078b1aa18f483c8638b1e9e7b3cf4581520fa41e3ba47a08f391e5e3cc4566520f9e7a2c1a906cf3d16093d2e6b58f4a9fdf35747f74ff39a9a3fca905cd4b1fe5447e6a4911ea413351c88f50279a46409a903cd21204d431668f90c4a40b34748624f1b9a363c6a85ecd191e353b7665e8edc9e3b32ec78e50199972406485e8cc4a033406466852039922480663d91ff98ce47f662b91fb9882440e61590b7a17e305a796cbe71e593cd65f28f349e6f2f8c79b50c197be3cfa85fcf43217e43045ee90b717d943068608bfaa17f42fc6044f01975a3c027a4cbab1e913d1e5d48f46a1872e947a24f43a3f23d0c8618ba322062eca861d0c3178147e65c691f796f247d65b191f3969a47c659d91ef964a3cae5888f339dae2bf279dcaa521553b5e85d8ed71e763ccc5628aa31e553b5e76b8af0a1772a4478fca6514f53c864fc8f20a17327dc7904f4b9e9642e478f8d76a17342e46bf4f4b9e9642ec78f8d74a17742e46be5027a04e34dc85d8d2ca04f409c6a050c5a18a34d485d8d2aa18b409c69f4f1b9e3634cc85d8d289e37409c69e4edd9dba42f46644edda032335278ecf1d217a331a78ed01919a5399673290bd1985399680c8cce9e5b3cb473290b717e939968608c029e5b42fc6084f359e6a3cb485b8bf29e5b43046004f35a17e303a79bcf371e6a42dc5f84f35a1822ffa79bd0bf18193cfe79f8f37216e2fba79bd0c117f93cfe85f8c0a9e033c0479f910317753cfe8618bc89e933d2479f910317713cfe8618bc69e8f3d1c79f9103176d3cfe8618bc49e8b3d1479f910317693cfe8618bc29e7b3cf479f8f2f15923cda79eced715e942ae8558f3d1e6a3cb456350ab9dae2bca790cf212156399478e8edd1e36431284ec82d11e1424e70988fb1d76384470b83e90822188476f8618a1371abc35986b50d62426c38b8eb50aaa1e04849909c9f0723e447780430192031c159892320fd424686690631d62155c8484ec79d8e1b547c14f5d91fa133c7ae51ed9d7604cc07f80e6a3d73af439e871d0e0d47a643b8fb2a3cf23ec45a825d07e143e626790f8a1473af485151e59d760ee407680e6a11f3ae48474ffd91fa0be425c8ffd129612b28f1cffd11f9478675b9090a3bf3ae40458078a09f23ec212904ea3bb3af412983b70495476e75c807f05f601e28eccebb026204040734ed19da223927f6cebd1fd9475e75c8ffea3ab231c46588cd1f3623da800ced12001474e14a829b1e15474619e895d067d473e6f08def067547363f6898f0fe9472e10889410429472647a8699130e1a5a710c8fb1c4238941f651c79d86109407d818101de046a8e2c8fd095625b425351c391fa12b44a584a69f833f0447d51c19d82028a8dfc4ab11f946f625188fca37712b447e51b98d5623da8dbc6a711ed46d634a88f4a3671a4c47a51b18d3223d28d7c6a911ed46b635288f6a3573af438351a99d9e141a8d3c0cb11dd46962e988eea347175447751a19d8216627c3c81f1f0d3c5e76f8f16a33f3af41254f139da63c4a8cecec91065466e3b888f8a3331dbc47c519787d223ea8cacebb01cd464e76483b0a3233b0c320518f9d7201e28c6c0c511dd462e06788eea313031c4775187819223ba8c2c0cd11dd460e15a88f8a3033adc019517f82f223ca8bec2b311f145ee7628286a2f30fc447d517787ce23ea8bac3ed11f545ce1f588faa2e30fbc47d4ecb9d96122a8b7c17511e545b675f8064a2d73aec30c5169838e23da8b3c1c511ed45967638240a2c7072447b5161857a23e28afc2bb11f1457615b88f8a2b71da447c51599d9e23828abc76d11f1455645488fca2a73b444725151914623f28a7c69111e9453645588fca297229c47e5149914a23f28a3c4a511f945162fd88f0a2873ae42b451418bfe23c289fc5f511e143262fe88f09dcf17e44784e7f9da2143a742c8fb01e23a1473f8f149e5f3cbc7738aa915563bc44788a8d152629f4864913d94c216ec5314ee7951a3b9a89dc8f50af222cc3128690a273200c2d68f0ca26f0a7c1528eaea26b136c0829072a26723bc36c85791ed544c6479813301fe3bf2897c7eb134a1fc2896c8f301f206047e8512b85ea3e3c193512990421cb43c2512787823aba892ced109ee143a7dfcdcb1b7e3efa891cdc91d65448643489a710c543168628a0a9dcf3b9c54b4ff39fe6355288fcff31aa539967328a36a15742ac523511d90fe21a288dc86310ce40d43ae8536a2331dac47c511791ea1acc34a5115910221ac7528782a22711ec2368906a22330f41708c3ea21f2dd435b8b76a21b23d435886230d31442e64687db191d442640e88f0a20f23e415a8e21056d44167628eb2a2072ec48658baea2032e0c5c28b7516ee2da44a68b60a1ff30f43c98c3ea1fb1a8c47b50fb857223e287cc273083543de0828418a1eb23e415e891d057143ce12e831ca1e323dc26d8089216943be47b81c9216a10646f1905ea1db156447850eb877223ea874cf8f21cf0bd41bd8324a1cb23d447e88a70d3a1a52850cf7521423ad2871c17b11e5438608088f2a1bf22c44578908a1bb15cc2b688ef06fe) (ReplayFast.packedGroup 6 0x3bf2744d14f1d1246d29cfc26f233d4e76409839311f14e6e01d9180a5d723d447b908525d54e6682f8fb8a62f021c98b53978d6e42aa9cac4b1095d4e4e2aa88f09c0b104420c826b1c0a3aca9c8c8f711924b52993d32723354e3e26884aea71b11344835315845e4c529c5c32d065641129c4cff51a1d4e1e14b829126794e16179917ca70733e4685538196420654591537f81f610947dc537da606131c20e537b82d64b1a9bcc45f26e54dde98184bb1f5d4dd647a86b30aee42aa9b9c4bd23514dc67c98eb0a6df31b49b6cc81192d42ae47a91b3132246d2816c8f71eea427c8164ef18b0a43f2798cf311de242aa9b5c08124e94da685c80451e414d9e60e8c30a6cb2c843338b229b83047c9ad51cfa34e46248e78dc11d654d8e8d38dc123114d86040834b1ff14d7e590818916454d766468355191d4d6e7599275007a4b1a9acd30322f14d5e26f84d122954d5620a895b08314d4e6748cf8a6a33d04797534f89ba133c8a5534d96962d4a9a5d0cd26554d0e41f9342a69303647595347808a4b1a743d1af1d0e43f2768c8891da14d1643b88649fe709c42084e859d0a3c5c7f9862aa6871c2c8d55341890223ca99fc2a3053a3aba99ec19b033a3aba99dc781133e1e0a99cc5550f014cde110811f04254cd667a8ff5246a33f46879304a6672f648028bdaa66332cc1cb8cb4a6071084981532f910e041424084111c263abc6db8db31df94cb6112821f120d4cae30d916aa653232c2c58f9f1d0e46ba98dc6af26353a367469094a64f26048cc52d591ee1ac496a5325810615e48c4532395422a7c06b80dd1d654c861389044a63f08d423e8e7ea63b1c543ea531b8d6a242298ccc8519354c5e03d918ea62b04dc1075313809e4a32988cf751d6a1c543c3530f90e221d4484530da19a2192985cced19fa343a984c721110e1e1a983cd2f090234c2982d23b240a3fbc9048f41201a3cba981c41f120d4c063598eb4a3431acc8d052ff846a241a97ec2a3053a3bd297dd119133a455a97cc57122854bde35991aea5eb107c2378418a5e71acc2c191aea5e315b48a152ef841e24fc10a52ed8a7a3c92975c6b1237139d68ad8e7523354ba62a2860520cd4b9e22990d0a5cb161c8a152e388d2112a970c21f045a3e4296fc7a10f3a2422958cf7d25614a9e95388f6a5bb46f426a88f6a5b7029c0558eaea5b31b5c95d86d2a5af133c26e9150a5ab18c48dc52cf907e3bec7768f249d3f3a7c9678908a5a7067c95152d19da644fa967cea31d4a219a966c881259721bc43552c991de00f406e9186a52b12e494a52c782ba24cc0b152c584b60d1c19252c3a20e49d40ae525f9eea1aec92f52c181c2037c48352bf8a823c9295ec1291d5d4aee32386431d614ae62a18f24a56f0ee41db8eaea56b210c1e888fca56704048ca52b1820a136c89a87850f0209d42408410a55f45744aa915ea55b3ad47ba87170f0d4aae36b92a98c921b4a850d0a111f14a9e2c086b32027404c4c991aea54b49a425c914aa54702b493552a189aa13848a8529f831606447c751ed833647b294ec49125294a6e76c88eea53323ec12e919722f23804874529791ee458c4949078a06f23cc81b8f8aa52b49a48a45127877e449a949d27d24ea02047fc52919da6161c19d528f84a2467a946c037015604848c0528b84e2467a804d00911f94a260778160a50f1b4c0cf86f311ed4a1647e84d5237a4a0e0d281a31d5d4a0647c803b24e549fe12a919ea4fb06040c28f8ea4f703fc8ca5279879e0f34757527782b224f40ad527583020614759527391f209742319182a4e3192443b9096a4df0f1425c84aea4db49a447d8f5506f643ca935c22f0442047c10d5269897e23ea933c041030a057a932c5af2285498e15382a91d5d498633788f4a4bf3f1c35c8f74a4bb1d2c3f5525b8726202c47c5259a042326a7c4c421098e106a767c8071d9e1b9c7c4525791de462c4929186a4ab23bc06b92538102469a78dcd091e3549466738cfaa49f339c67b4e6599b632dc732524d9926328a925cc69190549266348c7ca48f310c62c5245a17e30b2921cc191859430660c8c32a187430c860524196f62e3a76bcb7b172947c68f78b64a3f32d3c5b24f43969e2daa795cf2b16793cee79d8b189e7f2bfc58c4f459e762c4a8fecaff1625480e9009203194948068ff9201192947fe8fd91ff18fd47ee8fd91fd18d547ee88191fb18b5440e85b9103188942de85f90b7185d42fe85f8f451e7e3d0c5f050bfa17e306a7a2d1f71e8a47e45d351f7a3ea47dc5c851f5a3e647d45be51f3a3de47cc5b351efa3de47c45a851ef9e5647bc59f4f2b9e663cac5944f339e763ccc58a4f3b9e763b5c580523f9d72029403f819d00f1429617987990f460bac8524fff8f8e15b475c867d0b0e3ffa91ec8dd11ad3fce46e86389e3f23742c850bb91ba1572791c8db0c513cc67988f22a1573cc454990ab21762a9a79dcf311e763c7c54a5027a04e3fca903d2071fe5482e813920aa477481c90552399a06345291bcd031a2548d66808d12a4673384679523199c233c2917ccaf1db948b66458c9ea457322464f522998c231da913cc6318e9489661c8c4ea44730ec62752219876314290fcf2d18493c065cd8f00a43b2e74780521b96e62e1a90ccb71170d485e5b98b88a42b))) (q (q (ReplayFast.packedGroup 6 0x10ca794ddd91de379c0408037286a37bc6ee8ff8a16342c44794ddd9c2a377475754f38ffe23e2a78c18502c953be3fa898d0fd553b677d8749235553ae2088e1f083153a63df87c31d61539e3e1858922855396182825105124e7aa71c13f1b260a6401c94d0a9c300e48c154df8b6e535a9c6c44f271944065c2910116be2da2a6ec2f909aa415aa6dc2171256083aa6cc19f03424542a6bc7c1103a44baa6ac26d05ee49faa69c8ef0dca5332a07c7b5281d5346757905d2301533e29f8f24a99b23bc40485492345532e3da88030fd9532692d880928ad419647b84db20c93f7e3378fdea98f2dd4a1b8b76a98b08840ae5493a9261faaa61c8f921f6254c8ae505b91f2114482d4dc59b8a37248c650f3a4b6202440190f311f153060cb8199120d52fe1c68906a97b22cca5054bba4b61fc2a5cd44d19d952de84e8340a96b254c19054b388e61042a58c473083152be2df85bd1d6152b612d94a4a56704cc95954aba4b61ffc19054a9919622b2a53c33d12b20ceaa52c325124a0c7aa51c25b1d655286a50825d11f552861c88324a93f1bcc87e529b81064a6aa4ec681119222b282dc8f9051a416aa4dc10108215266459914ea92f23e447d825d20d55256785881b29271d0c85954918b5a20243f6548f91de00fc1c89184a8e70e44a39548d90ee21b2a45cdc31b7245faa44d25b0ffe0c72a43d0cb237138267048eea9f7723bc2a48fba9fdb1c4c7f65485a902057aa41c0ef084a0fcaa40c0f111f551fe6148c47189243fc60a9242a8fb16c497253ffa7fe068447b547b919245426f3d1891bce461a971c44d25c53d7e47e819f1ebd51e617a80ad07424f42837c60320dd51de7bd947584ba23eaa39c8f904ba11448c14dfd82b637f40ae547191e23b9c4c490c8a8df20243f7546d91f2095c8b0546b81ee4652a34c2f704e24a3aa33ce271d6551963a09452a8c7022c8ed53f799ea48d491d8fef19fa343c9029209201a4fdaa30c12b02b53f7e47e88c91fbd517e1bf8391072e1fd439688f8a8bb2a34798545b8b66191ca2cc5572571515e47c917d12c6457aa2ac31b12ce0c72a29c8210b6e1faa732c8f301f606048bf522f9d863ad299ac25f11f15006802940123553cf67908b0f11e62bec9af8f3d162e2caa983d30726694c169839304a40f4c1c9035331a66248ba9b4d3692662399278dd3071e3542f698390bca0334cc480c520d9e424832861d333218542fe790933327f642fc6194f37a6663cda79ad3331e69487e999921e9dd33c8477454519e423cf279dd3fb1e423cea907cf21241d47ee9fd93331e4247ec63e50b79e424ccc9fd90b6a48b4fec7909333248947c679093fb23e147ce79093fb23e547fe9fd93331e4247fa881d3fb1e424ccc8818c589e8b4fec7908f44a3ef3c849fd91f6a3eb4fec79091f5171d3cae79093fb1e553cce79093fb1e653cc679093fb1e6147be79093fb23de2daa90ad2112429484e9089212a4774c1c91d5027a60e409a905d3072415431698390c4a40b4c1c9025233a6d248ca918d36924613c769988f1c9dbb4cc46588edca89f4da466e544da6d2337aa25c81122b151262d285a91df5511e0819194a88b16c43e587eaa8873abc7828271066d510609881351d5d50fe0829162a87b085c4978218a87704f409f8eaea87344045a48b52a86f1b1c3618eb4a86b461448d91a6a8671eec3de8eb0a8630bd47c78ff8a85f30f48528c3ea85b23e416f803f22bd50ae14882971d5d50a647e868111964542a13c68111ed50961bf8ff8a8470cb419790b4a8432a843058a9ea83f3194810936ea83b23dc26d810522cd506e09b9419845e085aa0bd3fb1e422c3c795541585b60b7448354138e86504640d87f6a81f1ffc3f6540d8aa214ec792540b91e608bca04c10521c5501e337867711ee06841178218a80b3fbc904900d27ed46b68d6899721f93bc6379867f1de1500e7768862a8031cac3988eb0a7ff19c447a530d90ee4c329fec6b30b0246da85cc3a105ea0cda863c5bb0b42495a908cf212422431c9af8b0ca18f3ba4863536999ae4ad466c4f2191f62b040788ac2a60f4c1c47953fba7f63c849b488ef0a9642e29fdc8f92172011c7905331996a32cc99893f9a73a23ba9fbcd6f1e954fd62d885852285391e20884151c8e4c0a9f9c8fd119220d47bc53f1825a4fbe238844aa7db23bc0548221006e46229f5c12b27854fa6025803523014f9e47e84cf20114f96240847310cd4f8e1c58395120d4f8609b813910c94a260c09288a7bf496c1bf91cca7bb4d849628eb2a7b73b4c2c5833aa7b3232441a88aca7af427440e8340a7ab1204239886aa7a7208447853d186fe0dd29e7c0af015a1fb29e6c27307420d029e5c8f1279316c42da8eb0a78f3ac481a86331f254bce97988f6a78b23f43e093bca78700dc8c053c1a4b60dfc3f953bfa28a39c489f53bd91fa232c8a553bb919613741a052e991de18142a292e9277326148d152f791ee160497b53b78c0e182448452e9a5d223ba76cced90af23fe29dac035009246029d9c47308954ec60b8816f0831475e2c291d6a75f23bc37285491f893b464628ed0a75b23e443c9118a757414447d53a991e604143c2878721da120477e53a78dc61ba47e353a584aa4e7a9d1d1191d2e456a9d0c8f3009e23cc23f8105026a) (ReplayFast.packedGroup 6 0x58a62d088090fed4196832819b11ed589e47d8eaf01da5882b12c4db2c47022419d522fa45e3acab10c8fb256e417c7e05437a536450c33e88f4ac3f587ca1b86b1252d587e75a94370d664a5ab0ec2f72c37098c8cf5619a4b61d047e6839111dd585e41a9615910e21aab09c4510895584619e833b213a09d43c3560fa1da013c9e98780ac1b08bc107536b864a0c8412b936aac1712cc25b95ba9bf709cc87c8dfb0821582625b91a8a83713f4a0d560791de00f492b54a98f8252a2b02cdd31bb242d2b01c105083958062ab872d10425692affd0ed1df957f61a08de5066d57ee26784dd22a94c161bd82f506e94c2e7da8ebb29a94e4e7be93932559489e60e8c372152488462f922718e248ac6429531193648d4aa8930b260957e617a82fd1e193e5e47e87b51f2d57de47e87c122a157d62cf86d90da54d365c19101221e4d32af9c8f5213e4722a43c213204a521a850c8f91eea42842a392faabe350dc47a541ba83624ac98a55ef987a1e8c61f55ed97022d248fc55eb8ffe1cb43fa55e9a902465aaf3c8f50ae219f48a74e019c0245e2af2d581229d52ce08294b2abbb1d2caee55e38e6e1ffc8e655e18cf619f475854bf873252faaecd5d922d5503e39b940eaa574144231952b10c9577e33793d89f6f1d047db55dd8b6a5652aedd341085a21a2aeccedf0c6623cc23f8410abaf20d44314f098e823c22aeac2fd22a1574e93484b922a95746479822f026e3e82ae7cba12b022e7a907d20f161e2c5aae6cc5505fa314aae5c5a9257d572647a8677116615e4a4086d9229d3c0e2d38f02ab8f18343078eb4ab8b49a424691549ea323bc75792db1ea1570e132919eab8313447cd55bf91e6048c77e55bd8b5e16cc75855bb830e060c48355b990d6265443155b791ea22cc33790aaab6b41cc23f827312e2104aad9c8f906f6097477c55b19b76371c8b755af9dea54d48ca55ad95f63cfc5958b2d26be2c348fe55ab815a0884812d025042556a64689152ab4f3a2475a4fdf9d7a395c77a933d11fa3f7c47b55a5ab063ed43f555a38de6167c8a255a1a19608bc8d752a98de6167c954559f9dda1bccacec59f0da5566e94d8f64ab273c9495f9592a3c3394c8f055998702241aacbc18d03263e3aacac7c1103a1faa8f0d0cd23c1564e02388f8a42f427440e8f8f23a1486e90d921716ea2ddc5b68b61129a2d7aac8c2fd05ea44baac7c7ff0f6a1fdaac6c74b10c9562e47e914913364532ac4c5af0b663bea919c8f1151a44f47984f379cee39cc864544d91f645d40b0815b1b86417a998d33128993b7676e944ca4633b749184f479e8e3cda774cee9165d483e9078b30a89b51349194f2da89a33ba901d019192632a29b4d36926664fec79092029e6b3cd49998f2d184d561e79a8c22a89f3cd46105019a032513a78eccad1e3955160589544ab0b168c47855838b7623c2ac0c8f50dd608ac477557f8b7223c2943c6790c921b5c94353359cb220fc8319401266a46aaa6ad1371d5e449ca6a557d8cee192436b8f06a4db22cc93653a5853a0bfc9d2554ba4b6552aa9ec7af2a79528693494a0a97b49a4a5e53fda7fa23da994d32911ed55ee1db93a4aaf31b64375812b04254d0e39a9342aaef167c37786071dcd4b4e27f92d2a5bb19dc47e86790cd24b72932c6750ae24992abac67711e955ce1db827124fd43de26890f6a78f39649e354e5879a5392ab8c293079251a2a3ec7c328f955be3cc907f0f4648baab6c3bf05ee095485152b387964aca9f5c0a927d555ae0ce80b1061a477a778cef111ed4bee97d88f8a6f30e3c9bc5569876e0c2413890989c37386c7128412aacf19d42bf856b24c94abe95788f89e33401478c4f3fa41a3cfaab2d0cb0de63e42ab1c8030b421fc2929d25311dd4f3617a93ccaa9323ec8289548a35b46b447b55618e961d24758555f918e4532aaec8772745556e459914aaab3232c8a54e339c66241aaabc3c907963abaaaac6772291554e30f914ea71b4e349ac554b8ffe200caa588f8aaa332ac78e4f9991fa21047cc554f826a55360279180aa9723bc01c9184aa93107c8bc53bd91fa1ebc459866f277954fe3d7953eaa8f4adc9d28eaeaa8b02cc7575543815a034283cc8f7045e03fc83c5159916e45629acc8fb23524d62aa0c8fb26f2241c981845922f154fe77d953ca71f067c9c7553d916619bca54553b89fe53baa9cd3c71d6154de8c2892b231954d61e183c51d5d53fe47a94ff229d54ce058918ea78f3954728866b278d54c69989230aa5f0e24483552d982a3072a95c73711f1422ea8c908b120d54a67998f2b20664d7c5865527992e5496a278ca72031548e37986d2aa43496c40188090636097447c551f9b4e369499188ef284223c2a8ec74110421faaa8dc74129dd422e61e908b187d546661f8c3d05de545e87f88f8aa2b30f44b28c3ea49b49349b455138e923bb281fc739207d544647e914712d646faa87c8f1104244faa86c64d1072218aa85c8212a13200c3fb55078e5e4eac4354f738e423dcaa82c163123e0582a81d4e91d621d243f554e78b4e15b433694e6aa03049c0958eaea86b50d447754ff932e420aa7ed30301aa036c82f54fb9c463acaa7cc8f716be443ca7bcb6916fd53d6239841712ba52c2985d44d261553ce6df90289bbb496c4778de71bba)) (q (ReplayFast.packedGroup 6 0x105423996b6ac6323dc37993f3208e1374afd934f25ee4bac42096311f695a1e47e84b92a21484e26b9046ad7f06144795291a522450ab18ceb525db154497656018e6e1924b54887711ee23cc9f284db020a502cb018efd1b7a417ab56c8fb2d5a081405488fb014a4adc07691d911e55ab612a905cad6b02b447d96b5014a02a495b96ad11e2081410681ef2afe095412e895720ba23e4a888ebb0e6e2084a3290112c024104b1887c9231a3bb40228f24ad6b5ad482e82711d7a02b410280a9041a029447d92b71eba5afcb569233151a23c40fd81ef041255fc909882128ca1d043f782fd0f6a1f2c8cf831d1dda23d49348347097a0d1433b968727b21bcc47b88f3265e0414a1190b5263e3b4c94f9029281643b423793e5219241f49d58fe30b8e37146dc917ca7b30814054820d014a23ec95b96b51eba02b4478820903de07ecb5696bf20ba519447a86771d7a1f2c77687412bea463401e8f8f209a414422993d910cd5a1e3a088f11042136cafd88f71df61bcc2ab96872d623c92909d13d2d1a5a5cae682711d7a23ec95b8f5d1fea339454f920d241e2d0c9098ca125ba0bf43da87cb0f824d849cf90a3063a31947768c7911ea2d243a68fa71a2e49a425c90210cee2d5c6098d4324365adc67a96bd15f656b4b5788fb07b60f84a2656af96825abc5a984db220223dc5af94f9243a1bcc8878b99243e57d47a48a79289e54a4b609226ad5f411447952dd84e223ec95b8f5d25ba23ec95b8f5d281e23e47d396aea5bb51541a48967097a0d141a588f524d255cc96e934f0e9a3e9cb4a87ed11f220248c6803d1f1e417c6fb9355083637e48b29112ad8347e476bced71e8d5ade41a9597109a218ab57d40f2d5e5adab5acebb014a02a447d92b72d5a23c40568205041a07bcabf96b5104251943a087ef208258c43e48eed0aae3c9402285cf23195ad647e84b92a215afe47d88f1015a5afcabf80ad2d6a23c2b5fcff905fa5192b5ed6a92d7723dc89a88f2ad73010c70356b791f2010c8c156b590421d0476d56b38e82514ab58c04523195abe231940f11f15ab6b56957f015a23c417e951cad374eac43256ad815a5ab447e88f12afe5a6c3da951cad375a6c05c80b51ff223eab56d69b017202d405680a9014a0814106957f11e25ab4b5782fd2a395abe47896af0f6a5472b57cff911f55ab693c84cf237a0bf4a8e55d7a13a207419c4e0781da5aae231815aa84f0bf43da8322ad4709c419d569b81520294b4d92b711f55a6eb4d86492d46509c6f788f1040a07ec10682092afe23d4b5488f72d560cc419481b5237a23cc6dd8e07082a10749a084730e82575ab55c8f7216a04144794e079c4e381c75956a98de619a49554dbb9b76371c814557d9bde3724a7d56a3ad3623c405480a5040a07ec106957f11e65a8437996a324f223f4abe88f4ad475a8437996a311e95a9e1d38e7ead475a8c95556a58b0a59eab51c66925ba0ca47ac56a191ee041494b5427ad3623c4abf84db284e23dc37992ab11e95a6e05b81ef04125a6c47d53d9a68242c26fbce031bee4a5c20a868127b15a7e07b80e923295a6e6f783472d355a7647c846322f95a6e963927511e5556e47e87b52ab5509e26784db284e23f2b4cd51518515a5e6ab84dd1ab1484eb468b43242544065b79100ab2f23f441a9154a53f4a7cacb8eeaad2b12e447e9269252a26d48a556939ed625fc7b256918d6e076c47b568f824a23ca7e4d14f1f9246d293dc0ed24f55a3659b93ff167150e647b8b6116da50e2b45c8fd09720c048a3568991fa0c2c26a9652ad0f3b9c2e28f24aca723f4b2991bcad0b371c759568380820b7ca61568184ba54d46d69182acff13fc8a6567da97233f2b3dc73d0e863ac2b3cc8fd077a59de47e84d523c553861c894e0aceb00e482a566b872259aa77bc8fb04ba3bda95ec12f2579490692090c2a0b723e4759803f20b559c647d825d2ce148fe04582fb247d59ce1119378ace312e48bc566f808e4692b36c25d22c159ae01f82beacd30cfc4948340accf09748bb566596ea075c5bb5663815a047c1109406acc303bc0af565f9d6253a48d5533ba0c64ceab2ed13d11e22a34a108f32a8bb517489ed13d11e157b65aa8b692bd9407626a901cacb71ffc77191ccacb3513c61a56578e6a1cec75856559d5e022c19b565392e641dab28c58b0fa93f86aa283a126093f667ec8fe12c1a23daa4dd27904e6526ab27d27923b15936326916aab330de4acc5461806e5182b25c8b30cde4d3a917c3530fba48bab24c4db269e3f6447b5199808a010c8cc564791f63acc12d8fa2ac8b3724b0354a3a9463e3c759905f22f5590e84e8780ac8330f483f8c3eac7f3d1c5bf8b92aadf30f4ab78c3eac7b0bdc757563b9c063acab1cc0ed285558d63ab9634ac6f4f24a8e563591de23e41c8804304ba37f47c15201866e259c19c562fac5e4542a92d41f2a49435647d83b521a9569e47d80ef084a45da88bd1172b4d4fee0769196a6670c746f583249e43040c8f25019ab9e4064790933327f648046544f47ab9e3d1a9b4d5cf26d1430eae790c29e93573c7a4521dab9e4872780d5cf1e0142deae790b6a48b573c9225103ab9e440ab19c8cb0cde4542b18c0ad2b4958be4cc914caa171684a85562da7fe3bd47cb88f4ac573acc7c782570645) (q (ReplayFast.packedGroup 6 0x47c963816b2dbe3e42b91caa1153e5c8c99156d591de5b54478511fa04e42f47f7911f1e7240347a5577f87f2100447d84b92ef55df61cd8906aef723ec8bc893322e55de63fc88150fe95306a608eb2aeef118425a8385045246a293dc11d24f54e9e81a9120a10323d484093a723695dd695392d51d695dce27f9149116623f2bb8c9891da95b1647e88b32d894dee08f81df26f55dbe98091b8aedb4edcb49576ba21e2d82bb4cec52b8d5d9ea6d8f9101523bd2bb2c08b28555d8e020969caec32dd45bb96cf83ae5b3ab75c11d2dd55d7e47e819f09fe594abaecdd123115d6e47c88ef00861d04b47971704423bb46fe871d1f0637dab78c1832de15d667968cfcaeaf011c8d24f11a1da3c42baad31b1032426aba9c0ad00864cdc0b594c4ad1754d4b455719823e010c110971929b55d468ba897322ed4266a9a9098adab200cb6a574f91e62c3c9af91f2ae3f2bec4798b0f26be5c7aba6c2212d5551fe82e8ef2aa2b489ca8a947eae9702b47795749806e23baba3cc312e51503ea57940eae8b56ec963536f988e3c74913936eae8720849e4958eae830bd477591d0ad57010cb55573f85ea3bac1a0573d81b253f2b9dcc9b2a625544a5c9696ae730fdc1fa84252e095cde1da88faae6b2e5c7a4573391f2010cb6e54fb9b9653eab98cb2b28995c86b909182ae5f118c47d572da8564a2ab95c1271e4159567829654ae2f15c4b8b5729988e489ab93c04329895c96ac1940eae473b0cae35721858245f2b8fd1fd20655c766f18df1294d5c6e022804322b55c660b5815cae2f19b49fa571585b245eab89d03316a947e681991f8ae230bd4b87cf8f20f548be6468c8f26ba48ba9a8d3512e1b42f4b85d11f201948be3ef922eae1347e49205707988e489c6364e319c6238d40b056d58b425b5283dc341067a099c83d4f4797263d1ab82c3412bfa519ab81ca7711de23c4546942123e15c0647e95e11f2d457e8af88f8adff09b48cf56fd810e0cfab7dc3632305457e8b0891f22bd47de8fb90c2adf311cc47956f7a95e3c22b7acc6f1902408464b56f38b6e2084b7256f1844e0572b77d5bd1d62155c79256ed906a5bb2b61d1b523665604b6156ed8c925232b26c61d0c5e5932b75c1a324f542ee85d854eabbf22ccaef56e9a95e1fb2b73d3ff255623d2b72c7ff0e6e1fdab71c58724c95b869219246adbf02b4ac1951d11e15b7647c83832305555647e88b32aa94e7e831939eadb72dd4b488b76adb31d04436548d8e5e5232954c68125515b5e75b9090a52345e48ba926925215b563a088210fe55b4e4798439086a10b421d843d27655b4601d939b02da057aa02d0c528095b3eb488eb29c67409c88f8e32ad9b4d7475996cb991a0d4c64751539052454a909c7ad24255b26ab0881d0fed5b1e2ab87809ed71d04a855423ad26508c7b556c58cde23248a550858c6642148468eb120de155ca3856bdad7a3ad29cac4c5272949169229246ad8752040b051138b5615048d253939eea4e4a6fbc78313061e1a95fc557257d42fe33691d69c5308741168212ab3323e4acc890722c238a41ba51bb91fa12c426091baa7ef1acc358931b0f2e3ad2719cfef201a4d42904d209201938ae8c190fb1c5638ca80cc8030f5a5a3289ec4b1096a241ab46c5a1103a1fcaab1c7ad103a558aae6d5cd2d1a44f480c5369ab9a44f4b469368ad2f5a5c9fb5417ad1a44f4a0b5307ad2e4c1a923d5cd248d573eb46913d2b9e42fa914d5cd2451406eae6901a9e7744f479d51fbab9a44f4b4695cf23f5491689e968d248947c689e968d23e147ce89e968d23e547feae6968d227a573c8ff4f45a27a3d128fbd13d2d1a47da8fad13d2d1a47d2795d13d2d1a3caa799d13d1e653cc689e8f30a0675a3481951efad1a44f48f75215ad1a4852908d68d24222d145ae4fefad2e3fba806d6972019489eae68c5caa535a345a1544dad1a2d02b37d5cd18bd5abeb5788f92cde4582b57c80f0a964692909c74124255af638b92ad13061e0a851d06f205740ac8a2539f904e4b762ab877cad6312e41808f81a2f20fd48dd5081a1023e047e34fe391fa46ec4a49146acdf4e74b3753018d624c02a11d39d23054f660769194abd346d48e492692bd14a46a40914eac9303d48ca5213900616b4a0851038b5a1b4a85bd68d2b9a44f485b92472d32440aa02d69724165012b5bd33d25455afe17c95d4a967136ca595601a68211cc431568791e202b4abf968724b64cbe41087410fdd58c6b46913d1e8a4d7c81956b59be2575ab56c4d72b755a1e05280a911f64adc102820d2d0e23ecb5680a501524adc10288f301da4762b56d6ad015a5ad405d80a5015223ec47881fb041a07bc104957f20ba58c4997905d04e202ec05280a9256e23c40fd81ef041255fc040946911ea0abc15596011bfa528cb5f92c6a65f4a6c47d92b711e609c475e88fb104251943a0904105fa1ed4776919f11ea3d8c9bc8677265e3d8c47d8eed0e8223d433b93612d3a49d493e936b05d252f425c84bb2b765adc909532fa0524b1c87696a90dae23dc26d932f10ce218c44b92cf0cb6453ab18c271253623ec95b88f9281e020447a9601258e23cc47a867705ee09c475e927524fa4b1493484b92c62193c3268eed1f6a5924948563188463b1447a86770e6e58c426d81052c06) (ReplayFast.packedGroup 6 0x3c72797c2292c113a7674e913e9e873d0cbb54f419e823cbab52c8f12d4a543abd0d4f91e8d5e7e20484012379451e4ba9146af3b3cc48fe579b986a3d9e6259528a61323c447b858b11a61c849848ed50faa3cdc7b35419823e5062bccc04307064622bcbcaa125822a7abcac6692be957beb9492272bde490ca639240ae1323d45a4910f2e1141a621c9068af2733ac67c8d11240a409c7f78f4b2e1642f46858d0d1fea338c927522998265e22af5c81b2bd54d0e38d93429e6b321c64d549b84ea4112bc4d0c121fe5ca29a4d34929f9447e685911eaf1b16f4bc6506989fe41a4a3288f0a0d3403427f881b0e823c2483487f52b0623bc3ff822111f2010c479811f1f2205acbc4536b87224daa6cccd991b2a526aad7cd9d1b3256bab27c1a71b32593a954c6df255153b67298e5729d9593641c86732c994afe398859d257d538e6cb8d9529c5487690e8f349e033c0479a521fa43a487a79ccf01243d3fbe7f78f389e833fbc7a0566facde48a2bc8d66f18e554a6b378c709dd33ba4a94520fa41e54a27a4cb991e915136596944ca10b42144785635a0a258d2b40d68111f15d0e39697429fc30a2c7f0568bad1623f2b61d0ab2d853f669ff8fd89fbf394c7ef4f6b8f6a3daab76c8872dd9444e88988eead075a0c47c54e1a9c223e280ed01d11f9568ead188f0a3c3393c8f053359cae4cd2a00ce571cb25002bc7c3b30246114c9d9529da56a4a72b8bc7b72e2d5bae1e296eaaeef13b4bbb50bf8ada42fab49d69311dd5876126961cabb74eacaed53a5876e4e92861d0ed21963b9aa2dc73128b54d0e3dd9342aaef55dc478557385ee55ca78ad4811e295e1ebc390c2aea35d4447d578d8ffe5042bc5ceed2cae219aa4fc633293d5e2696388faaed32a8454f97692645527e47b858b293d420eb4e88f905d6118c6f38f8324ea03bc0ac52f98b124be29c2c041270938ae090811d1d5d47d68fa90c2ad5f5abc4774ead8e82218a872c6690da557b685a8de322c55abeb5790fa9daf2dfc76b576baed657b2721c81d0fe148f647b86330cd646daaf4c81b26114e7e390939eadf70dccb7d56119cd63ac2badc4b92a21546e40d951aae432074b725033a0663d0a834c81b0e8254eabc3cb4923e940ee39b881d207538ce90290bd1c655b2640185a12d915b463978eed2dde1d749f2500da01a5b44b7988f0a6db4db478e544982c2246c0af4f3d9e7a513297dc04525f556b6ad6944ca44f312491356d191f25b4480688f5289223e4b68900d11ea4d0447d96d508c65e1cb99874d20d223e447d84632da25e1cb9988f5201a5b54ab4830b11e623c4b9096eb25b650ac04581a500fe463ab90d00d11ea23e447d84632f0e010cb6883832e4223dcb99975b0e9a542c478575badaa4134267934111e623e4231973300860e0c1b9975b0442379c8238dc0a0d3218c47a906911ee4b4c479544991fa55544598677269e512447c88fb08c623bc1c180432e424ad4826934111f2118c4779733052e1d341c1804322fa02b411097391f0646248c3942b1e0a55f46e69610a89323f447a9555256a23ec231904d0cee22cc8a58835107e4d3c7cc85790db25124ae495e9229e3a2486c8f151d5218ac91e8e430da6439475688d49c875a3c77688f324ce4be47598ed30d3e5a4447b822f283941a647c88fb08c65ccc14b874d0706010cb90904d268202b4478866911f255a418584cf0de657d447990690da613fc77a95892ca541a647c846322fa56048348de71f0637246fb8eb31096411abc3c8ef1ed623c2b1cd63924cd38e647e8efb2aa95e16a5c9306adab4ad41da9554ada34034a3288f0ae73088409396b8a01b4034b9c88ef2da25b54ad5811f11e55b56b9c88ef2da202b4110900d09b65b5447e88f511f623cc08f822f280e50f4bb9819d03364ad441a90472f0a38e499e94431e0a5e1a71cc11f11de02b41108037258e05b493a93eb06ba379abb5d76b16fd5b46b6895e311e138fe71f8e39120d5b46b9c88ef0442403447a96d511fa22cc47c804311e6047cb6880ad070656ac9928e4311f55b4608f88ef044223f47cc96df280e3e5c41f963711e15e164798089035e49d48e392c7205236e4759578784e20d948cf4e43925e23e4ab48463023e390c9c381e7267a00ecbc3939a9c8708bc08f8939125e13cc72188f92ad2118c26d8f210432560410e9785216a5a84045942b1d5e00ecb688e2b2902420abc3c16d02b9420e0ee9082af0b23f447a866f22961a848da578391e62c3c9af90b6ae733dac478500d91ea5b5447b900d11fa19bc39b8f971f3220fcba188f0a89721cc374944aaeff088408f9781a08e4d6ab25ceaf2d8b50ac9cd500da01a23d447b96d52d8a23f4b2588f92f025dfc47780ad04420e0c02191871bce23ec231969d209a3724759904711e5391e47c846304425cccb5c942aaeff3dac478578191ee23f43378f971f3220fcbc0573ba4563214b9d5781ac6e23c2806d6d511fa23dc47a88b30cde4ad48a453519fde4d42b6ad6d509fe403447780ad044223cc08f91cb266e5e041388f29006e4dec47d5781adaa13fc80688ef015a23cc99b822123960c2c08f97811c5224e4bbf84cf208a23ec9bd9777007a391c1cd9738af030ed447d500d9ed623c2b6ad6d52bc623c2b6ac8f92daa088402188fb11e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5fee83196eeaff30e84bb5c2732bf9382e8768e0aa58723bc47c80431bce4b0a8f7d45d241a2c5cb988b5523de5dac47a57f784e20f24a5957f587220deca8d88eea65323dc3799328afe723c49db95a2afe31d748d151f596c247d2be0cc132f814fe61c393f8adcb23f47da9148a7032c8459188f327025b92a3dc8fd0d0251eabf7cf4d29855fb617e82f523995a169638dfd2d0941d647e87c120e940ee40487c120755fae47e88c72bed5fa617e834729495f9e7c794a4a4c34ffcb06926111ed51cea3988f8afcb06140269036acc33e3c93e9660afb7118cbed88f8afc74adc82257e188c24dcabefc4f309f2241abeec3012ba95f6e397905108a6585a9f8c45327e1456e329865122b55f6698d87a71dfd5f5e2db90e49f5b13447d657d5a0be09a420d50d391ee04148694e019c02465abe9c83d22d544961d284cd2249382e7058efc9e23432c78850e58de64392b54c5b72d515f4637986812b394b4696891daaf870c24be157cf81165be2be6d01b2455454e4679152af9703e47595307ab76438a97fc22d25fd38562c588f6af934cb410d4e0b9c1645fab8cc8fd0cee3e5ab53c4d92d4d491e47e8677116641a2acec6df2b39556647e86812ab152c608294b0ad633adc77d533b826e140422556e5831e3aca841d3e91d65433e47c8739219d56be07580f32b5d4be67fa8d0aadf73acc7a696f7809a0b5a7c0c81d0b6e44ba9c1ccf51fea4e0aaa9c6732aa53d2e09d8f4aa64f4c9c47c4f119dbe3bf285dd35f2e6137ee2678dfa9e1f03eca58540da81a3ac273ad7352f353a3e2658906af1b132cb5357bba1da44fab7cc8f709a2041485a543f91ee1344a1f50d188ae4342770c6f31dc136662678d989d2703ec2129354a65718bc9954f4b82663abaaf5c3a106e93d0e5a48b531e8623d2b84c5b7265d41a68a589b522913c265bf8f48a6131d04984572dae5a3aba984c8fb26123c2483493412e1210e4af58f4b040e133c8f14f09a0d21ed447e5069a61223dc83488f4a6134c247848e92a93f23dc469949e9e1323ec2318f089d2723cc23f8e930f5a5be2b79c83f10825e2abcdd44f2f355be69a097092df24c249d58e9311f6118c47c886b2426206cb7987ff2f7623bcbc6864f1dda1c6c7478fab1f7a39d4b8d8f0f21763c42749c74126123a4c47c846311f53a4e98493412e125be480693ab10d63a4c3db8eed2f7557ae3d987b71dda414a984c8fb26120ed49a097092df257ac3a08f4b0f7212e47c051bb80860e0c8c35013a02623da7a5c7bd0f763bb4bb355ebadf240349a097092426206c3a088ef2bd623e40218f4b268223dc479970926125be4806847f08fa57ac8dd921311de23e402188f50cd223ec45994a9107e2104b7b94af07065bec97c953f0442420cb72933aa377484c47d88f111de23e40218741076a40bca32811f0442496cbbb96fb06da05748c3917d23765ac27a5d7332306496c3fa56b19c5e56eab72c55711e157ae47b96f9261223d49a09709201a1d0440d95eb2dca5e342df953f2d615eb639688f70cd25eb2784c72f11f14c2647b88f5261211cc47955e5a4ea5b0aacbc8fd0d022324acb5709ae1257943dc87b527ce23eaaf2c8f711e611cc47a93092bca403447d8f0911f21ffc7a592470e82218c41f88412e8623c27a5cfb71e955d4e110974b015a4ffca434f0991ee23cc23988f526123c2492388f308e64034ba988f308e623ec231900d1a2e5c649ff97c8aea723bcab188f09e1323dc479847311f6118c8068f092ea623bc7b588f0a61323f49de87b520195d9e44f8862a21736846cf8da326b542a6625966eae075c0ca9ed241221e23d28f8c8f523e254f2af2d5e52e1323dc47a90690f6a23f447d84cf076a3ff2a7cd0ff182941a621c9069277a4032a9ed10f24815796af287b50f724f9c47d50198eca21aaaf2d5e5201a23dc47a901911f21d0440d87ff2a7a53e492393bcaf8f02b499b553daa7a5f1c3fb54f9abca403447b88f511f63c247a5501991e623dc47a95e511f640349de881b0e82118c80c975311de53e4923501991f6118caf2900d11e61d0468b97c927fe5c64477901911e153e6a7388032a7e39b43fb5753823e5d4abe4d45d0e825c7cbe48b8b11e64d7c57d945d1e7e5cc447b8b5f28a2483c5ac8b6d269a5cd447a8b4916a653e47a395872422486c90e847f185230d49109709183e42a4b378f091a8a328447d8463277a0ed440d8741221611f408f82212e4e010c0c1816b0fea5d9c10987ff24b6560c60a91832612385498391bb1f0212d484557c991de40644784f09aa7a3c24be3c83f10824f2aaf2c47311e5521696394852bc95f1627e87b511f9399e733915aaf870a74b7f57c1985243fcb7053f78f2a4fda748ce910ef95efe7a397bd96a653e2923c8fb076a0c0425c900907ea5deab58c8fb076a5ac27a5c8fd076a3d2a983cce511f6307461897292f2248b4a9893072972554464d8c8718de491cb8492429e97133c7fe570996be5c2447b4fef9fde3d2abddc73710cd440e36c9102ae4316dcb9057b98af223babdbd3ff0cee46f2ac2d5852b025a4abdad28926b55ece2c2913eaf6300dca6257af9e924872bd6c8210de64a9cbd5502f8b6e40babd5cf75255a15547be57a9992e3c72b7ad6f51e395e9e09695aaaf4b561c61a57a39932) (ReplayFast.packedGroup 6 0x3c84757882128c636da709c37311e63d7c1b8960d0e9a384c3ff87b5205d384e1b988f31ebe0dc4b06973721da36cc709874d06da0d7c1b38fd92d8e3ed44108db711e60dc47af92a2b10f5a2447d4db7ac5223bab63c8f3020a21043269601045e23ecb6390e2b1074c847574e13820a136c3a68e511c9e394cae588ef11f656d4790882128c63abc95b8e130822393cc41573786e23d7c47983732c1a0db41b3973706be36dc2db8821302a621c33b88f4ae6f136c47e9737237936de479822f20513d7e889836706be0dc41b683730e9a3d7c75b8db71b5e0a8c6d9829711f223c471a93ff11e63844443950d2b1e067c13a88fd1bee3ed4b0b8757205d563e443950d27fe20840cf88fd20ea3ed441a984b2cd258a4a83927d298a23ba708d025204608bc83a8e290446136c0829029263e3bf40c3840b2e7d38d671a8e1111e623c471a958f27fe067cc4388fc9c2307dc8144f5f86e20db499e8e171ebe444c99e8e131c2e0a4447c8e1106ce0d7c1b8836d06e61d34725933d052223e488988f31c26385c14e8f9b11f638446ce8ebd06ce0dc41b9874d10c6219c41a8841275661f482684db020a4c8420892f508fa23c4117944308fa0d7c1b883730e9a5b440f4874d104240bcb148ddd11de61949b99348a8874cdc08f88ef204a38a481d82232e7d621e47d96c789b606140c0927d28625b1c93a987d258a09acb3487c125395b1e9b08deb207623baac7c8f10b6e2084ac7819f11f938d6479810509b64094811822f11fa40a477e8e35263e052c0a196c707fe0fdc7e0578591f63394bc24e4b91e65a3c26d81051c96136c6ce8ebd1b364ffcc43864d0c9e3bb494d94af1f6a450c769944328fa23c2725d025045e4c7c11188f12d8e392c726846f11e604e4add90e2ad8f5f1c714822311de40ecb9f56d18f961f947da88f12da25b1a7cdd341110e136c7cd58879d7a4ffc479988711ea23ccc4288f3045e080c6dd58859d7a366c9ff88f10b6e2084c0a8323063a3dec7c78493310a20d4bfe88fb12521094bf1588791e216dc410981506460c741a5834724d2124cc4396290f963bb495f82031df662144318eb326820614a05588783d2469ac42d1490f963bb443188fb2682221c9bf57fd906a23ec26d97fd2fc637bc82f58838aae5b449585881a4ea5122889c8f306e20dcc15382a930fe0aa4153837106da444c47e83c7250961fe99e9314a227444c15482a7267961f626d9046a22723cc88988fb078249ea889c29511f20db41b9874d24c6022c8c788f32536444c478587b89b21324add511381163ae441094632aea23bc47a88092c521b643e4822f22263ac4c3d86f321a561ee47a864d2be961e67c79668b0ef437c8a550439f8e410c7be50af91fa23248575229a45223e29dfd3bf1d6958ee8718dbd2c7541a683488fcaa8f3bec75b954711f550166858d4328095e9e28097a6b0eb53f4c3252e7877a4b9ab08d12725cd3a0e7419610b0e70df41bb95bab0e337a46ef9166b0df37c46f29166b0db0df41bb9302b0d7096cbbd515d808e4572c34c8fb25360204c33d05f25215cf60268f8aa8cf0f8c07783e1294a4ccca3354fda9fa5cf4069905eb0cb581c929905eb0c705140a19188a7e30ecc28082a127e161861bf807f06394d2e316934aab971cec77695cab0bf45549349646a11323c441390cb045e42247438fa4a73f221c9cf585d91e604dc23c822f2f955c863d69720af9740dc871804d2f95616e13a8412b09720d4c254dbda1c636f477e58598b6e208476d5857a0be411277fceff10cd3c467889855927a45bac29c34b064142ce02188f8a3bb09c48ee54fba66653ec192583f8b3e60fc29f90b2b07f60fcb3d87c92ddd61467579441009e05fab36c8f908a259b2bafc8fd06165d7ac27c8f7263619a480953458c924d12c26c7c32a35612e44387412b715d8e47c82df2ec5612626e88cb23794fd634293f4b08f23bc40492e89ef34ffc0cf8f78b08b23f433788c91ef1610e1c784bd04ba0c92be9c6432fa542f67d090e31b7a3812bead7d51d653c6e47d8eb304b23e8a927d24f1e3547be8f78f46a5f35c2c92892f921793c3e759905f1e1d610694d939711e960feb3d9452b07b03e48718e03252d60ee7f69300b0734a6c18e5499a93223d2c1bd3631f1d60d640b8908afd31ed412d97e8ad5f43d4b57546d91f20b6441087ef24b651b2c19c34704ce4f5ac18d27521c560bea32864d0c9e3ed2c16cf771d623ed48f5582b8f6a44e2c14c38b2605609e93e936aafff048cbff5825830203e4871582391f6114c9fdd3fb11f5608603f9434aeaf23e418e918325365d5ac0fd33320d560768bf8edf206e606e47b86f32359606680888f0b02f23cc09184792fc96056396958e9f5b3eb447e52c1a58251c2bf0c3952fc13bfe4d98864a14323e439690a0a8e701142a19472afb35f643d28efea31b23bc040838b01aa4632c09c8ef0722379a6f5cdeb1bbe0cf2824c221209160467578fa7301f5104aa6580d8e6e51bc3f788ef010252aa983c8f3023e4c1aa5ad4b5063d42ee90688f3161e2c5c85d580b96a650e45b7934ca8df1cdca3758099bbe379418f580790361d04390877cb00b37c46f4831e9c87168472158039d624f2495c580191de4cb492b57ff88a64a22bfec4db06854146828887702c1)) (q (ReplayFast.packedGroup 6 0x5aba7cdc8f304e23e6a80bc4cf202d62f604590d2b17704047dc58b9a21e531c47b8ebf2cca3aca892c23108ea4492c59c73731655af695392d5205a5af2c5bc8f72f5a1bcc96a58b5815200e4c074fd191e6438c4908fd0b167192477f58b1906e1d2443558af91e2162c40e86f30b6e45128b3cde11bda459ac56c8f308fa0414ad855238d02548ac55cef5095d56363e487cb1f6a4334ac6578d89ea5e32c54c7c12abd5c063a4874b2e01629e43294451df5448e6f39123255d62960cf97bd91ea2d24bde51a9844a46a2c51ceb10e36597a7b4d3ff0cee3da28bac8fb01da0ee48ba4e41823e5c9a71dc8f5116615e48da4e0d9c1a38ec7208906b14309ac1a3833a9e2758ec07d8eb2a8e351c4789589f90421cb4b14589d86fe50c2b60c8f716be443cb60589b85f24522c4cc8ef04420dfc01e8f50b12f413cc3558959102222498d5893a54a09ac9dd5891852a4ceac47d5bb02c13e9647e8ef5228d5d4e2db88f09cfb1e447be5089b06e0c827cac18101de0592830c8fb05ee09548308f952949418647d825520c1497e3aa8786a8c7518c75753398f224ce28aed68f26825f929ccc3b327313eb647e84b9076a3eb273dd441204562362a98f24a9770deca5d4e6d8f82206c3a18e6d311a1fdaa4ad285285d385647890cb045e385489f588d906a39b4c4688f90e86525493091d324b61c8440d888710da4eac73d915ca4c320d47b9c88710c552567288e6d1c9e5254c4688f90e42206c7358f7311f639ac92d88f90e86498442d877d0f120b84b365261a4b623e4b0b888727561df43c482e104ba45827b9c28b1ee5457647c877d0f123c94170915cb0ff394c7279403906a221ca014e7b8aae23c2c44c4071df939b6c4687430b5639a47369888aabf231caaf899922a157beb9495ef0f3230f2c44c8ef11f21c8440d8835110e601c431886d0f120a3417093ab21ea097447d588ba8c65352c46d88d2bba23c2c46c7c1103662343a18e531ca21fdc9e488f0b11b1d0c390881b311a2024477988b31121d0c75b8e7b05420a9c479987f0aae23c2c3fc80911de02b4280987f11ee04dc9308791100e1c8440d88c70f821df4445925f0b0642243ea94db1cfa3bd48db884922a1497e47b878b0f22231c75a925f0c625d4a73dc8f30f226224280880911de02b43f1925b0e861c8440d88c70f8204dc93088f10aae20d48a897dd20460dd447b88f50b1651c41d087d51daa39ec7d2588b90361c84c4585010e8651e44438786b11b585c41a88870eae218c7358788b1171d0c15087850aae23c2c44c7430b7e1f04a09864f0e42206c7298e4f1ca223c4b7785570eb2221c3c452b98c8e4ae2820cf770e824102bfed5830d9e08628a3c8fd228e41dac42c8fb076a61ae47d8eb320be61aa726c4b911f543f676f810521f94d2677d9344a6e720fc77d85572b9540064459000b0cb2084c0a4ddda1da3992b68c8fb08a6413aa21c56d2d25413647c82952b6540064159000a81323cc23994089b3b3d94b498e4b808e23e2ac7c8f905324a0273fc3a31cfd38d671a93ff11ea19a433b967911ed38d671a82f505f223f4c1788f09c6b1924479968f08a636bc71a88610c9e193470893dd24b60dfcb8488f09d1f130c7474e11a4d212e4b72507b89aa41ea71ac6492d1e23cc110910a9b5f03bc0c09448ad8f4ed47574fd991fa50ccaaa4db7a1961bcc8718dbd21e23812951c56b0afe450ac43c123276557966d28d9f05fa3e3ca5351bd8a921b7c2ee51ef908e21147de534ba13a0b447de505789fa415a774cee91642483ca288afb128a2c8abe5d7cb11e5600e81f9802ae5b3c14b9656c98f5a5b22a11d42311dd567e340959eaff73bb4bfd4e559caa4d2ac07cd97301d3cae79591eea73f393c9cf55cb9c9e572abe9c6872fa55f96bf288f2b04b609447951bba37623baad7cd952b5d3b8677088f0a1a30a348684f2f872a3cbabccd79911dd5e563799794a02b23f480a91bc9c3b23f48aa89b12291599e18881a9014a4c5abf0c2292fc14fd63e593f4a6270a8c989544b9162512ab71c7b12dc5593e6ca964ea9db1f24a76573f91f20dec940577daefa5cfaaafd55f11f9444e6d18d9f27014a166d48da527014e5e94d88b30cde4e5ab44c8f3023e502a7afd0cb0de642d2709ce1306e20db47af88fd09aa41dc934968911f20a5c148928511e60dcc47a92790116463ca31929b11de444c36c96670cd208bc8695113823e5832709c4db1c2623eab33c8f5020a599a709c37306e223cc7af8e13222620fc478968911f23d7c479837106e6387475c808b1dda23d411790d30de65e5493588eea22723cc1179112accf08bc8da90d30d6e073270ec29728564adc93d5113ad1223e44798f5f052e444c045942b256e49ea889d68911f20dcc1b6837111e63d7c7098463020a0d9c86981cd0d02444c8c78e1d0d02463c94d88f50d6e436ca4094632cce46c270ed29b1bd223d4a5486b7023e3874af25113852e50ac95b927aaccf1b6447750dba4d2436c4b896669c27047cb06568991e23d7c1b896891ebe23cc1b883731c261d348899887106a3d7c47983711042221c431950d0c9e3ed4b1492a311dd384e08f960cad135a2447d57379046221480052cb90fe4b2ac43c8f3023e3d7c1b898872e6e36cc7af83730e9a384c75e87c911f6) (q (ReplayFast.packedGroup 6 0x62965c598a51e8d54263d69508b22f2c5cb9854f791ee2d840d694f6af6723c4ade97b31d6164560df81af16c253de5ba94f6ad8323d45a48f43033e5b02c89ceeb2949467e149919ea8d70ee4a35566d9d6a3dd43d1966ca31f01fc8c74e059b7a381487159118f720c2c8e658ef9b52368cc7751239b4e36a46d188fb09726212883d187220e448aa0cc19f2831643e1da938eadb3221cb6c590d8e5a40bab42d1871bce5a12c85c4b911fa23d433788351b59557647c85492ab9366623f8d98b21323f426783b51ff9641eadd817eb20b2db45c14fa591fa0c0425c93a51f49640e7b887f10f865582b41c74d2d055d1e61490ff2e8d4f9e47e82f927cd64061cf83452cd163fe37686d2afa34aecbe8503d8722496c47c87f1207a1f2c81f58fda4d2439ac3cc2f530f141c60c2804120e14de67769378b1f715e42ee56239f1e588cb1558f99b6a23ea6d8d5571b623e82c7bc6d92b3e63d62b693f4b1131004c4458f381125792b9ed29f2e79568e76980892b4623dac78c08924e963be7c782572e2963b63da98eca19323c477390c91da63d7ac76c8030fe1405e80b88fcb18f1b54c6358eb89ba3b7c0e08ef0a51f09b49474f6989ba13548aa58c981f206047e84f139d8a36a46d188ef05ea0dec12b962b21d223d494d92690db23a248a7906f2902367493b4de38e5e5eaab52c8f10de65a92b7cc39b232539f62aa8e7ca87f23dc0828dbd287e5be46f18f12b1cb01040c2815c9bff37fc7018160ab2736d447d555faabe23f2b77d6ef11e562be478858b0de662ba7cece730f0d4efe36c959e9cf3539c7769102b15f62bc40e8e79277d60fe47b86f30b163a1a6dbc8f302025bbe23f8efca02b23f42689014a7b323d433b9094ad374ad4218969aa3071b24890501d9dda4072a63cedf1fa141de87693411df93dc63f789af0fd9376e40e98cb2a055416add9504ad0323e412e89732d02376c6e7831c9b6b36d47b883b511fa19dc47a5379a0c6498280ec8871d5936d67b88db5016602c495b571187425c42ae2c4dd2b894a5eb1d92969b6b36d4478557f8e8249826dacf71041a082410281ef1b6a23f41e18973078a4174477957f11f2630c80e82f904ba4de447b90770de6130c26598e111ea1b6447998e7296a0c9494d939d07123f14add8047258d6386324959caaff3dc46da88fd07860f1482e88ef2afe20249974db5ad0e23bc80881fb04123dc4b4388ef1b6a0ee4abf81ef11f263843a68e172996531cc7388f2b1c307bc1048f7103f65a1c4778db511f2630cb0c928111e6639ca6392b69b6b4ad4954864911ee23cc26d81052c0a4adc6d887412c023bf270bce171b6a3abac73c46331cd63a63a098e8a98f376c6e796191ff14416b329105298d3dc64788f7131c223e48c18db50e9a07ecabf837310425114c2c94530fde0bf43e4925b27b25bbcc7482931ec636dc82e8dcf257623bc879983f2fa223cc47a8e51107a1a1c47b95d31f3a1374b024db7b1c223e4231825d230608240f78f631b9e0c8cc7388f2addf638447c918306e61d347b8985904ba2084abf87ef24b6514c3e482fd288a0834104820503f607bcb4388ef2dde514c3e4957f1042511495d86df2a4660fc47b868709b61b4c47981051b6e2104b0056ef88c660bcb7788f30d0e118c94488412c02564c0c298e4ab2709747c788f5064a1b6487292692bf66312b77cfb52dde155cac985cd0b9263249638dfd22fa548ca4094fb11ee23d49348f68b1d360bc93058e7a51249f4c728f8e9ed33da48a758e580824b1a9ecc209040a4f627b8c20d040a3dc447e58e1a3060dccc7058e390761c74a0058e1b1c22024b4388eeb1c355fc7e588f0b1bf0be4bc9575baeb623f2c59c877316563767da94909ba723cc0c292c71b7240a27b8c2f91ee15aeebca96bab1a712e47b6546b81d651aa8c1d18311e1544622893b2a7b34f6408088f2a3070834102918311fa12e4a885183ad0e23bc8c19011040a634cab99544b1a7634c47952bf8c9e4afa972d0df1c393f4e4208efb1fa64b926d6d269097238728c1c8f303f60814b43918311f2097405880b331a65cb28c1d4650f921f2c17e88f92c3260bc12e88ef08c6460c6d680472ff63aec8ee8eaf1ba623d4bca90d311e5636e47c8391008649cac6cd29f2f95635e25c82f931ad548694d9520b1af135425754239b3a508a7fdc67728de20242f48ffb2be9635647981852e79634e07691d8b1a3097487357c384aa5f0ac67c2f525893fee327864d1f6a3fec8e685e525e2544ac66cf4d2cd93dde7bb955eb19715b4a3e4fcb8e5a3f2ab69c4512da6112aaa9d55311e9586e127961aa9e30104a7858c98a7e011c0ad58c78dde3c1ac62c8f7020a43bac61c74130b159260759648b1831d2c792579389724f72c29c08130a553167599275007a5312a4dc7851efa526abe7d7cf11ed5d8e47c825d2ec5609ec13815ca47348e4bc950bd844a086aa3ad26928ea51527cecedf01fe3abc75c92bb1d623ddc7ce58b986c2496c8e655ef98625ca4af78c3eadb75b6cc5c4f4b8e9a0a54a2955bfab7e06f4b874ea38efa3a8c3c257f791e6041423997f701123d2c85e503fa79240fc3f758bf91e2209c770519ba332466c9d59276ad5f54d47578f5b2dff094cb7f4f6d899e3db2bdcd4810c3e5aaa87ad0f52f72) (ReplayFast.packedGroup 6 0x65ec60a9345281e0a5499d540f91e60414239940f295e08bc09b83911f4236f4876913529664e6413a93610f061d6cafc5345ae3e2104c59886110be20fccbd8c152ba24d1495c90ed1e865b04c01571fae3e60d43248b8b161e3ba4a2e90bb32e22d6478097351692602ac1ad83517162c3c774996b1e022d24b9a8b573016517485d4f43af4e62cac1ad45d21762c3c7748b5932e260d4b8f8f432d5223c27a1d97b182a62ccb8f945d21763d0c43b873710da4d04cb98b0f1dd265c4cbe97af11e223cc11788770e6e21b49a08ecf026e42ec36b867729be16dc78382210dde1bd4c7c9915040e10fc440903929660414878826b252d64565b088f3045e4d0410d8b4916a62da4c8a94f716fe36f45ba96652ec23e3c0d8826b2bae3a42c1ad9052f7a5eba81cc5b70cee3e1481c9737306940e64848fdd8ff63f72748d591067565ce4798137161e3ba485d8b5932e265cc117819f11e25aa4b768e90b2e76414bde97ae9e8762cccbd8c152e3e21dc7a1829511e64d0447d845107664cea7a1c73710d95c7e5878ee91e7a65c4cbb97af28ba5c7c7a159779e7a2c3c774997728ba5c7a8decfb5313d62ce5878ee928ba42eccb898b3161e3ba4a2e90bb32e246f4cb9997b182a21dc32490390dae19dcace8a79161e23cc4788a8d2c622a8454f951f0086088408f860f01ba4414a9195892b7a3954bb4996f11f544165878ee928ba42eccb888f716c265f4882921d1e922dfc5b48b4916a546f6cbb921d1e863d22c59d71f32ee48747a18f48a4675624a915973961e3ba4a2e90bb16b265c45c58f012e6a2d24c05559d961e3ba4ace866f0cee65cc5c58f012e6a65f485d8a8d1e61637639b98dcab3b56745878ee91e7a65c45468f312e3e65dc90e8f431e914d165878ee91e7a2d64cb88b8b1e025cd45a4980aab3b65ec60a959d0c924ae432586451f6a627a95ccb8b161e3ba4547996b1e623c0485d973516b22d24c05559d961e3ba4ace8b8b257265ec60a8737268a65ec60a88772b3a2194b6b8b8b161e3ba485f99731e025cd4919997ca5732a3c79890bb32e22d6478097351692602a919d23321754d16cbd8c1510ee21943e596d6ab3b65ec60a88f12b3a167c39b934510824ae4479959d10ee432cc598737237a23ec9a292b527ca4aa447b81050b3e0e0c97882fd2d763ae4847936109b655a4a208e04ad774dcc9a252f191e6567439b91bd268a167c9789372a57351bca488fb50be64ae28dec5f10bc617bc43b8eff255223dc2cf8549268a4b3c95a856d237a1d6cb5d92b0a6af49a49ab50d9a1b249d289cd21b2271660eb9a8f00a27344e4780598190ee65fe39b8864b2fb2d64a1c597bb2f62c3c774597ba4222d245ab921b243e65ecc0551e18e8a4782cbdd45d217565e6798920cb2ef2d645aa9100a3c3155c8f05975820a56d2c82c8f716be443cc825973a422486c5a48b56b2e348445ac921ab2df118c7ca596d906a51ea9a6cb5916da4d32947c2f7251d65ae908921b16922d5acb4cb5f11ee484490c921b221e2d2c5ab5967a74a4b6acb2c28b054262cc47c5963aac221b2cacc29732b165860b38fb8b2bf059c963595daee25af28f2c10123c9656e1109798aa7b074ca7e9164a3e747cca9e57c1af8223e2cacc37f0522655e0218f50b2ab20242d68f70b15b53f447988f7046e0414c56916720bd469e4778397234d47d683f969c9e2323cc8658edf1e214af622992bd089554f6a9e91f4b2a70e4418e825d11f54476438911cb2a316dc47852f991f633946749389240a409c97c8feeb29f0d1ca56519ba64e466aa44c8f922ae44648029488ae1741fc8be524fa49e5c2aa99c07d010a0c0c0ce9532b29b217cb80594b900e1fbac98c8f3045e067c09b9930b29316dcc3257e785f25f9a7b6c30b1ed9608647792db304163fe33486d531fd3e767ce877cb28f23f477d8f96b28b23dc33486f3254d490e9af88f2aa2b5454b9454dd89fa5372913d729244e5a6492158119d5e00ecc08565191a65942ca1c84d109e1e1aca0c087067564fe1ac83572b7564f614a84fb089564ee3a8875b0f0157aec7c95eab11b14e4c46593991fa5c644da955ab26f0a9cab9593581fa109420a5933a67a3c867908eaea0cf1404a3c53b9a772419ac98c8f311ee11cca1f592f90fe21bc43656e9908220fc42f96e89c7f36946cf837b28614e5e0459397039938b618e83231c5a38faaf8cf8f1d6609ac1a04e619cc257c2c96c8fb08c609749fd837b2e7e3d54c0f592ba73a0dec9975855b0aa3bf28a9c88b0dea454ab0ac7412c2964a66f88de90645649e82e980f9d5e44dc01b980eadaf20fc77d88412dad649617e83472cd1648e17e834b067d44e6c059734af8b1404be29138b19323cc08f98c8ae931b64ba4592189ba12548a857b3a8825832748c8f7078e50fa80ece531c9e40727ded0ed05aa3ef2b60c821288942b6464866f106a4f1c85652a38f964a8ab5ac8f701125ad48b4583d91e660f447b5223a5364fd2b2fc71f2cbd50fe47990f72b82387ca1f5609844613bc2339608a44348849119699186956b65468f312b5a5c7cb6056a591e216dc41096a528a63a44bd9591f84b623ea6d4c24d1b5147f6a2e91fcb23b162c4138600addf0414b7753118e5e4c42c8dc3dd07c65122c8cd49f29d136a66d48da32fcd)))) (q (q (ReplayFast.packedGroup 6 0x23f410398f932fa20d48f6997d287613f4c0888f9128665b447e883504ba1144146820703fa13c427b88f50cee5a54950917911e604048b190e32bda383c71e8e372a5e41aa8f6d4d501160becaba91df2d2a41d4950807d294e0c4c83558119b2a46fca1d84fd11fa081c0fe894309e213dcc7c981123da3e34a48927b11e55246c4588ef0e6e52427c6d4df256a449c04582fb2aea4a84c6c94a6a3db0bf48f691271f1a477a8f6c2fd23da53548ef8f8d80fa23cc93a97caa3db49ec479581191e646fcc0891bf31f250ec27b84f11286081c27e88fd1b2a23d413394df03e20bf4c8091ed0782449cc45808b23be23bc7c6929b0db23eec7d48e4b2e8947b68df8267287613f447e9925213a63e41038d950e6e3d74477988b01da47b2c08c5b7104244bac11ceaf224e608a95cc8f908a24ae26cad43b1b2a364cab698f9302236546c998f9301e23cac08c8ef11e660447f288f8a87763e4a1d8947033a066ccbe91bf11ea4ffc0cf993929aa23c489b98592ada23f410188f308f2013caa68835214e3bf4ba490751f1e06f40dd94a705fa41a4b4a88b12a4238d4a718f0711f21bbc81c55218b6e23bca908ffb2ebd54864778e4b1b3a54849dc543ba87616dc478543b91e250ec91f88ef2cf23ae4c7c82fb23be4a6c03e8f1b11f2114447a86d9051a0974a1186030c0a46fccbe88f308f204dc117964d24ea5f2ab26cec528da3ad4b2695609e3723d447786d9237e3fecb49543baada63e4a1d8f1b226e3abc4798479045e013caa696a704355d7ec7c88f9302223ca81cd7370e6e64bc81c4f1b878249ec47951bf91ea46fc83388ef05423c6c28082f52bd65d7c99d94dd32fa20d409694cd08a61b64c54961106ee0df49fc88ef05ea0e84045956b2a663bcc1898e4b2cd20cf46fe815d04ce1324a605611ac22537415083a12ebe3c6cc7c82f532fa140499d8835315246fcc2c812d11e611e4117804f2ffe56fc10d5611ac2223ca8dfc2a11e36140417a95eb07425d7ca6e997d106a23d4c5491bf2ad654cc189966904ce23cc93a985ca37f0a8478d850103c604b48df954f1b5605247fb554fb1f2553c47951bfac2223ca78dc5011e3646fc98a88f2a82b23e4a0a90faa37f140415080b3016258444794f1b8336067478d80b329a93c6e0ce819b0a0204b4150902529aa23cc23c804f2a9a5a9e0a49036a99b140426c823108ea39fa95cc8f905b2096487d533b91ea419c47782f52ada5d7c28083a105421b9499d83c12a8a3f841ba88f927f20df42a48ef3224e50ecc2c88f10b424ae4a66929b0c1623cc23c822f009e5a9c81d8f1b1dfa429cc6c970f1d6624a40db91c0a677114c99d88f29de755ac94d8fc511e14cee150847926755d7e47e84d52ebd616609f93e89ebb168440487eead1b2024b46597d89b665d447954dd833e537280bc4fd077a112ab16d3ff033e3e5c47a597390ae4d0414c82930882112444388f332e6221c42b88f308820a4c14c8445268258b480b997d099e3d7422282930892215cc2c82992c5a405c7798f6b11e13bce47796df1de53d767ae91bf02024acc7dc83e111f565ce47b810509b653accb9597d90ae23f4ac588b311e9616614a885930b223c280bc7b505fa405acb9c8f311ee0414b16822f21e24a5acb5c8050706473277bd48111f612e477b4f1b84ce0b5c71196689c97152c725544d9dca45faa2ed45d289a2c3c8fe504ba0963c6ac2ad85511e53c065a488f52c7e3d1c8878b6123f152162319484b2e300fc95758d9b1b223cac1ac8f1151a50847a24f43a6be5cc2c6cc34b068e636295cc37f25715db6bb688eea5734fe49d754af902e1fec3fb540fa1be402c8aa5345a6be47e2cbdc18503025c42b8fc2f527b95ebe93a834f06a256eabddc257327e45ea96ece4f2cf64b72884d1092f753a6e74c8e9b22ad5ef6c109438a69b47f48fc53f7a7ee4c0285dc81b0f861f5288cc8f90a92202488c5171a2e225548b9575d820a3ee26eccdd92eb93cc6798944d161e5e72921d2432e2544e690a9138b3073cfcc10921b320a660a79bcf3f3042486ca1c99829e27369c7894f3bb2f23ceaa94cc4d2a515e466269790acdf3134b37522198965e42ac3d587244151c6ac38c36a89f513c9104e77a89e30da7a4cb811e913d1e5c08f469dd33ba45ab4e5b9dd22d62908cee92421483e9078b56b043483c5ac4f3fa41e4842a0bd41716a95176a2e8f3ea41b51749064f319e623cfaa1fd43f11ed40f61bf903c9cf319a473c54c5823e5312bfbc08b2fed366e6cd9820b25b64b447c5933aa0264ca7bbcf7711f954461d995109ce739cc72d8e7728e23cdac51d67b31455abe7d396aea1b7436c47d552b88a654aac98d93111ed648e3e09922a0cf0a848334e618f6a577ac92c7c132494a8e2d892a2b1e71f04c795475916651d2b7fc2892dfd634e17c98d2affb4ffcbfe58b5851e62d2c54d8a911f9395672c8e54abcb1f04af2596db2da23f28f2c11d23c954dea9b88eea05740ac478562fac5e23f27ded3411f794ee69dc88eeac130e3cb0458ef84ce63ba9cfce51273d572e72995caa6974d049a555af826256ba72ece5d1cc165a640e94e90fed50463969410b1672c3c77498b332d22d7c47b945d21764d34bde97aeb16762cc479971f106a11cc47d84511082215c42f883f256a) (ReplayFast.packedGroup 6 0xbe447b8fad11f560e63b1837b04ba60e48d2575f9c4e5dea7d7c1d91f5d4e9e44393a6a71f0c0425c938e9ff716b47c650398c9221dc4334e2190121cdccb457b98e6e65527b2d333312d39c66f78ff8b23f111c7d0561f9d265f52879c147028240a2c33c8fb1df2619aacdd59b21e53d265b08b692b463d226efc25d09724cca8dac39100fe5d22a4acc1529294d9660e987aa92b5254af7936523f1525660a88f9186257bcb94949523f138f6b898e3c9f933b1488b519588c607c4105974d1b3a056acbac4db32e9438695b8eaf21c203b48ca5819820a11fcc2a57c387865f0a8c0c12502464982aefc7b52bbd61eea389528a48f23f4a199246ab472d248fc536b96922d4a737d05f2715398e440887110cd3c0e91f9810a26753a4b245553a4d2554ac7dc8872a19538ea7185ad100623c42f386f30be617bcc7d913311ee3c0c73199470e82200c2d692d30fdd538e3a094e305fa0bd4a7785f311e1608e47d88f904ba563cc1154e3a9c639bc1bd88f90e6e538c737837b11f20d849b595a30b5a3e32ad1d3e711f54daea718e6f06fe4e741bd88f906fa0d8c1bb835f06b64dac93e8183030e568c478927d127a06040c285ad0db243b42f386f30be658a4a2191a311ee1f247318e4b30f261ec7589181067a3aec044808b303249d2ad1c8fd1d1e0cf41a0826b11e249d42f395a2b033098c7574e6f8e82538c9ce85ad0fde17cc4785693878a4fea9b5d0ed2196047c81454e391f643b4a7188f926d65a4c737927d1ff2606437988f0b03312ec25e88fd0b5a432c87688f709b623dc0c18187020a6154c38847d24ea09ac7c6977d303139be08f90cb20515a4ea7188f90b5a1b64b498e6f24ea4b1447d4e6f823e432c8769028a6d71b642d694e311f24dac0c08e6f11f55a4647b80892d22459c8e0536b823e432c8769028aa435bc41148eeaad270d2c190929b30a65a4c2f388f09cdf49f40c28ed92f265a4c2f388f0a9c7538c737952126d605a436c927d1f9249a449e8e4b219623ec2318ff91db2453c8da94810cba056c6ef92751d8a07a4b0f4ddfa196377c37988f09bbf37a46ef941c9f930c9412e88faa6d7432c8769855020a23dc37988f09e0f097425c8324aa43432c876811f205140663a99018a9c71b64a7188f92a423c1c93e8ff911f53c1e08f90cb21da40a2a71c6d929c64a6c783936b24d2453ca408317023e54847e488fd0b5a23ec231991f24ea3b147388f65008608848be97b911e2388494e85571f693c1e08f90cb21da40a2c8fd29b26c23d942f388f0a9c7538c93e8ff911f5538e86590ed023e40a27e4c5ad0db23f2447c952129c649f4c8f8322a9c743b4865811f20513f267e4936b097223ea7e4d0cb21da047c81455a38be6568a9b5d27d0b5a1b64190936b25363d942f388f09ce339c47e45521901216b494d85dd0bce23c2c8fc8f91012647c47d92931db24692ba4c25d09720c729ecd1b127b24a6ca3b50a78816103cc2a585991e6047c93e90289f531d3444388629f774d04adc900ca923496c1bf87f4b21b20247da990c9f1b1f04b24506ba56a5a3c2218862aa5f4ad421893ab212d3ece23193ab1f6623e271bc7b5115938f65b48f009c1f097415f4f9d8e3a3e72c66c4531b5d37e62399398b00f221cc0357eb904223c2be5c3b5208d50562db837f24b64cba87dc64d10c9510e36c9442a2db0614026916ca57338ac4795575b20a2d2cc0558fb8db263ea898c4b91fc5415e17c9056a8db4a6c2e591a6a17b13bc85e546ba8d6411c75958e388a636bcbc94f6d89723af447984fd1eda5e3c1548ef4ada7498cbc753b3826e4eca72bc8fb077a395c47984fd1d7a5b4c47c830109721f24c718453310e5dec15483fd2a2d5b4e72b88f311f613f414a83bd026e5b4ab24c8092821622e60f90c0a24f01fc931525fa1961bcc1074e579ca6395c72c982d0e7a3ed438e925f11e63af427e813711f6544414c8ef531a5497e47c88f11042221c92f91cca0f30a6409d9510b00b3d8ca8852399e5a33f491c54b5872251d2a8bc4b9315558f617d963ca36f496c1bd87f2ab532214ad4595bb2b623bab01c4732c05570e7578f552b853c468d78f11236d64f622b993caed7133cbb55641ac82545ac79d0a92d3259bacb8c38332e146fe12e829729c154a67b395292d335a6461851ed9b8636e48b74d958b6e5652c08d8b51d5d50ee478943b08f223caa1dd43b09fa23f4c08867711e96046a1d84fd11fa65f4c0888f9040e36548f687b505fa1f2441a825d2ada46fc04498f306965714a5a94a511ea601403e88ef1d5e63dc83c88f2a37f604447c943b128646fcc7c84f709e207f410384fd11fa36548f687b505fa1f043e5912708a20a342db988b287613f447e997d302223e44a198f909ee13c40fe82071b2a47b43da82fd0f82449c41a8451051a5714a4b981111f246fcb0c588bb1163aecb2495611e9a51b4a618eb31b7244c2c45d4d501166364a53512791f20974228828d256a0f04893988b011655d48ef88ef11ea4a6c03e86d911e66364a5384c92b8a0c9492d8fc51c964ae487d94152f96062c7a651edb02223e41468d95287613f447e820703fa63e4cbe91ed256a449ca3d808b05f655d48ef97eb254201f485a9169294e37e418998cca3db604447c825d08a20a346ca943b09fa)) (q (ReplayFast.packedGroup 6 0x4b1a8c1c8f121da19dc8c186d70c92592c87696112306192447d88ef0dae23c4ab485573112041426d822f1c1207b40f49077205247a479092b51df648cc8238eb921e25a847018eb31b9665c414b90e09c13460c32488f1311208bc08290ed2c22155c47d956911de19dc36b80ad1c122104ac48efb0da63ae42f794411dfa40a423e8eef05ea59d4279929f284a3ed4a1b5675845e0e0c10d8741270e4cf4b3a93e4ac9723e443b872f10ca4f9495a958924661b4c47b90cb020a136c77e8ff32882080cc5e4f218c923ab2777d43324c9382647d956911de382491f94409c131924117810520ee3ab2c44c8f123065aa447b518391f6584447788f10cee460c17a98890aae382447898890aae136c47791832c220dfc17a936121da049477792b51df661f475c927520520884885935b258e417c8e38037264206ac7904eef824a62248c1961111de088426d88ef06fe0bd49b090ed221638c482f807f1dde23bc1bf82f526c257acb254eef91f21cbca898ddd26b609acc3e97e307ae0f4c7774e0984423824090811d32ae23e43979919256a3bec75c8e2b04aa384c9455919820a6462704c37f05ea4d8470492b530fa3ecc9ad595791de0dfcab49956b11323bcb08918311e219dc47b86f3311223c447b88ef2c22460c1bf82f521da19dc32681250c9e5e7c3978f9d1d2e3bec718929b27e95e7e9068afb28ba6084c828f3f24362c3c8fe935f16be5c4c5b49503243a049447791832c220dfc17a9361204231947fa8d1718f223e460a941108c65e7ca278c1d26ca30a48fa901b1862321461f922b2e524964a0f8f1d1dba58e425c8d432d2e3394a5c5889815a047c477822106fe0bd49b090ed2216382495a988911f21cbcb4d935b27ba6274bbf8ec524d24a6c26e92eb25ee155475a4e4d91de55a40218f531c55622647780432d723d4cc444e0986fe0bd49b0910b20be425c9d58daf26b64f74c4e826b2b8a01fcbf19045006e0f5c93b4e31a2160dfc17a94311ff206040778daf1cca471c8148e3108c211f47044e979c22544a7cec22111dd544e8859361329e4f7493a80ef2a263992af5c4631b5e4d6cb5583d7208d592e47784631b5e0974ab4837f05ea5154ca793dd30c263fc93380bd01da592ab1cc8f908c636bc12e98db06fe0bd49ee98612c71597e1358423082537766ee818101de544e82893d4a30719dc47888ef2c22088445987b5269e5b5482385b7023e63fcc3288f8b1ff55a4899c8ef0706010c23196b925b65a12b08d61111e216dc33b92ab21965aa447b864911de23ec08294650f9644cc91f90772882635e1db8f9aac235844c6b957eb18f19dcc634fdd902e3f72c6bd82f11e1584647896110f921f2c77698d711f623c4b0887cb31fe155c77d58ff91de19dc47896110f921f2c77682210b6e047c88597d70db65a1cc7f87b505fa54ac6d7946711f2460ccbf8ea11fb5635e47b822f020a635c899c5571df63ab27edc7b505fa5c24a0a87fb27ba3f6cae9546791de442c6d78f8f00860e44b5594bd2d0a4f74a3395fb04d60f5c8225611a8ca23c2c26cf1b1f6952de9a09506adcf13fcc04569b9b5e4eacb4d93e526fd39765bb8e5d16e940266cf8da12c81624e17a83473126633a7d9cdaf26fe4d047d958df876a37ecc6f4e0ba6c24e62803cf6729f24d92bcfcb5f16d223dc8878ed7169247e28a3c07f284d5e061d993612f015ede0dc81bb30a9440e17c83910086118c783910b2cc147d60218daf04ba47d2c44c8ef32b24a34a348eae9cd35394c0858b7961e5e72a31d2db28c5504647c804307220974c6d895f2d39646611798d710c562a6c548b68a2a7454c2db88f732321bcc2c588d3282262dc40387fb1106613a735ce6b1cd21b4ac9ec1233279635e876934130a96026c0498d72bbe622447d58d791ee067cc6b88fab113133c1da8ffcb1af0ed4c6b5809b012622417c84cf22064ffc33486772f6e451cbcf88f7096e12cc202840721da047cc2a90071c1608dc0c3977ca2076224b3c90ed0b5a3c6c8818e6b20125b9c47d500991f2202439b88fb05f2133c80498d31f6a07dc3fb9859214e52dac6ecfb50fd96026c0493ff31a623eac04d80911f259e478d91031cd663749f388fab01323ecb73d6790b5a622417c84cf21da0ed425c98d304ba5b9c10181f703d2118cc2c90a71ba6625cc04833ab113622447b984d2c2223e433496792265584647b86692cf2234c97996110cd23c6c88194e71cf239aca8988370e3e597caf5888710363e743c38e971d696226c268301311219dc9ff979f020a43b41179854b1130c040cf822f09a259e487691030272622472684aea71f0ed49c7585d91fa20d4c7d987f1fb156fe0e89164a98323dc46496bc9de723f43048607281d54ce8768edf22fd55ae8198f00a34b3ae47578d93267e4c4caa688ef0ada392c40491a4a7f34a6cbb65227a44e31b27a1cb171e85584647b88d325a960e63b29838a26716b478d91031cd644ca71ecb611c7962a69af9712a99b23e414582df32e15936cbc97bd26be5932ad1d5a3248157ae27f837b06020a2caf5533b904223c2b53c8fd0cee41d2a81d64d221e3c22bb1c8f91e0e5d8c7c7584d8b5a59e478d881b309a540c2ab88f0ac9b5c4c7a44f1b8ce6193488152e7854213ec9735679a9c619dc47e93ff0cd2) (q (ReplayFast.packedGroup 6 0x345c63c88f128422c3c79e9821320a61346a19467044207c453b8b4923fa2d4c81991f91e123b5c90e95872f4a401c80d8c852456326c54691f72dde507c78e8edd2f09519e33b979911ee23c437995f52d0e167cc95982f11f657ae17a8677023e118c7899361304e5714af5584daf3223c4b4388f70de619dcafa982f09fe193c2cf992b023e460c3a08821309a3b9c3fb85c711f6634c0f48f12ae77561cbd2900720365ceab43d7991ed623c2bccc8f711e25aa4bcc88f711e21bcc47791830cee5a1c08f822128ce4ad4420883f2b1223ec885981311f21cbcbfd82f506fe4d849759589107e1bcc7768585104244fa975d69b1b8262749ee977f1d8a4a6c93484dd25d64d3c97b8eb525da3ed2bfdc8ef023e08848859687305e5194b608821282a5a6c17e97fb26c24f74bbf8045097612f426b9187258e061c960546791f65e648108c7911ee23c4a3388f921fe31946148c13241a2beca2e9821320a443c5af935f161e47f4b898b691e1259647b38c8519363cfc90c921f244a406c91588ef0442047c68b8ff522163aaca5b8d4319ca48c4b4b94b91e3a507cb948c31183a3b5c5a491f8b02723bc08f822111f6442c1c880433026118ccb792c72d0a591cbbf826b097612f426b94a305d256ea755c72f259a19dcc1794652e12631c84b969b1d563f6aa33c8ef0442047cb4388fb2d5719dc23196ab28ce0bf4a3254b7a2160dfc17a9793076a36bca5b937ead5723bc021956908c60bd493b80ed25b63934a33579991e223dcb549798a3770cd4209579991ee23c4c619183329223ec4778221023e5a1c379867711f20e0c0219799237665bcc7f96b908c65aac99291071d8a0964a15948122fa0c346e690872932388c35886cb23a2571c84e8ee6addf307c61895149f930884021996ea48b53e492251838cee43b4478918329c657d409c8fc92dde23dc9b992472c215bbe11796eeac2323c48c186d90cee538c73595f511f2167c7e498f92c2204e487688fb274a3b448d28efa9da323dc33b918329c623c44c18ed12c221b64afa82f528963f2423f87790742167c09c90ed259a607426e95fb115e5db43468ddd235d6076139847f07424f34900927d1da6607445e97f2a34b46948f281f71b6d37768dc8ed32a6649f48e8524791ee4dcc8c188f11f921de49238ddca6e7460c478867729c643b4afa86d902723f2423f8e6531f209ccb0883a11cd60a2c16b8f4d05ea4c14afe984d31ee20fcc904fc991e2460cb08867729c657d42cf813921da15547e488352002221c9b98fc9106a23c48c196110cee538cafa86d90c9a39ac87698e1045e429cc7e86772bea1b642cf8139045e40a40c2912d09b60e0c9698fd905ea6164b1194bd2c4a0cec94d8eb31da63a2485158e1910e20d44c196110cee538cafa813931c243b447b99452722577cb738de32b2e0dec47d926904ba58e48738f1303c661629b9c8f928961cbc96694c1045e136c8969029214e061417a98592c4a0cec7598ed322463bcc81550a39d8a428a7e4c8f1230619dca7195f50db219347358fc9321a23e27e4cfc911e2460c9b986d90cee538cc7c95f5027239ac876939b1d0a63f495a8efb28d23bc2742c8f1230623dc742883f31ed3a16478918326e63dacb08837b05ea1b6433b94e32bea04e4c70864d1cd643b447d825d1e263a140f1926930b20c92c7ed18311e219dca7198e121da3dac36c822f30b25844afa81390c9a39ac47d825d31fa3a161bd86771e2607c40f498d32dc93f2647891830cee538cafa86d90c9a39ac7e4990d11f13f268c188f11f92384cb084ef191f63ae4c994fc991e2460c33b94e331c257d432686d91cd623dc7e48efb0ada42fc44d88971de24bac742914e9f9319dc8c190ed11e2538cc7095f5027258442aa93731ed623dc47d896105ea1b6433b825d1e26078c0f4902930b247940c281811db23fe4873942b24d201f47e48eb29e27097423182f50b3e1b6433b8f1331ce63949448ed930863fe48738eb324d212ecae2914f1bd652041d1839b2a094dce47891832c2243b49239373251a62249b988f123065844923867729c6638411095f5027243b471888fab11323e43978ddd247e23ecab999329c63010cb5c95731c6201fca68537391e2460cb08924706fe0bd433b94e331c20884afa813921da1d349b988f123065844923867729c6638411095f5027243b4c4488faa6e73774117923f205223ec949987d329e4adc1eb83d328c1377647c961106fe0bd433b94e331c208842aa95f50db204e487688f711f638c46ee929b01864dcc8eb964b112e3d5a6eec37f05ea15548768e3126c23774a89929b26b649a47abcec5222d6226b5c8e3100fe50aa923d1831ed623c2b08c67729c660bcafa5183a306612c4779611248e0dfc17a9183106a622447c88f10aae221ca83872f2a1a23ec9b08fa98e5e46046d788350cee3844ca794c4a48f460caef88f7311223e4b0888ef0e5e4b4cc2e588991de08848c1957f21da58440929889248e23eac13c043304d491e17a88ef00860e0c703910b32de5aacb25995927ba4a341eb961d1ea16226b08918311e2622447796110c9a193c8c192d3248d622647b88c90de623bc33b85552eea3b14110888711de010c41a98890242049408e8fa9015a4484b978f56b11363fc47d564ba526) (ReplayFast.packedGroup 6 0x51aac50d42b29c15ae632488fb04ba48fcab49441072208bc08296b92756438c3a093e4ad73192447d993b2ad25104117810521c640a49a091e92ad2510426d87412dba45f4adc9387285636fc95a946ab27755a4a2084db007200fc95b972d267a51aa726c13528823fce95b8ff29ea723c477384db020a19dc7a98e4d31f264ea726ce4d06965ae436c9795045e61c4b488e3b1c7e23ea726cee71c9a23ec6da98a09c9b3b9c726822f023e23eca05972f08de11f481486d906f60bd433b825d1c1a59a410e82231dd6616ab5cc37b11de010c11080ad1bcd393647782211c9a24f447d95692d724b6cc504e4d91de08840218e4d015659a408e995711f53936477804311f6393496358a1a4ea24f426d81053142597ab34d72f02b964eec9d846311f564ee8c18ee711e23d4c326864f024a64ecb34834b05ea589413a808923a24274ad388fb020a19dc36c822f1b4a0bd41a5808923a24274b12827506f6097476c90a504ba0bd41a5808923a20e6c1d1822f06f6136c082960b1bd207340f4819f1fb257aa852d0e326820ffc1fb934b0efa1dfc8f3874d1d1242948b055a790aa21743be5669acd2118c47d566991f619dcc9d8ee70db208bc092864f1ea6136c0829569306262848148e0d02be59a407680ef256a3becc3e8eb91d6601247574e0d88de11f412e837b05ea36e401d905f1c1a3b64bf183ff25215f8e26d833b01165f8a706c25d068a639c7c791c71c1a569ab34cee7020a136c0928677327608bcc18825d1ea60dec17a91832cd24274cbb912930b565de9a082bf22fa1d343c0875f27a959a6c9d8ee71ea6041426d81250cee08bcc18837b05ea59a412e837b2cc249f48148dbf1c260afab34ced92cd209ac1ff83f724ea479ca42585b9db2616ac50c2f509b649d40b6987d31420ee404596c5256d616e0af94852b9249a41925129acc249f4a79560b864e0c8cb058fd8b063597cc18593b91f6460c77388f11ea6193432788ef0e82136c08285b71042384c7da98db0fee64ec3ad91292682616c9584f5391f623c477391831ea62beca288f3f1dce23c4c61982f2c32519417e8a8d1e62608490d846304ba3194410874126be40848c18c79201e5e5460a8b0f32ee4dac5b0979d243e2da47a498f12682414c3be97670f0261f474a8d432db66132c78c11f045e136c082965f21c663c46ff4f53b1f2118c12e88210e825864b8498c311de010c11092771ea603bc7c192b1256a0edc95c96aa9f071d6c7c14dff8cee57d4bca811f1ebe50740f48dff3252374c759555591de23ec33b955511de630cab486491b6a5b54c3e86d7116619dc919996d1da6022c93294411df63adc99e90e0aaab49c4c618383045e5b5426d81052aaa118cbb9830b033e643c790934108320f7c7098ef92d5243bacb6c383045e434ca0e81e9267a080c9c38039276a4c94b6790aaaf331d04bbc4fafa682597a89ed275030656ec981913d1f5d616e4b8985a9dcf3b9c47b96a911e162ee1dc98ba9dcf3b9cbcc88f7230665b485c883f31ee23c285cc6770b5a09cc47886f331ee1f2496b90b91da6543acb6cee711ee19dc47886f3305e57d2773c8fb11ee3b9caef88ef32da0dfcbcc93130cee20d446496bf2306574ca089361329e4a4c08f82210e6e370447892cb01de1bcc8288eff21f621ac32786d1110a3ed4c7c867711ee2324b5f947b293a5f0cad788b11dea3abcc278ed3231d613ec278e9d228165b647d97991dce20d447b88ef28221cdc96588f12e6e16dc7ee996d2f3223bc773883531f219dc47b88c92d7e504439b88f10b6e3f74b9b86f32596047c110910b2ede16dc7ee973711ee1bcc39b8677106a2324aef96bf2ba6653c08f8221221619343278fb531ba4f7c403964b27ba613c01b95af1da616147768ebd1fbe476c757576f9dfe54ac4398daf309e3e3c76984cf294d65b6cb695970f961f2486f8eed318d63ae9bf8221023e442c47b86f320be5dfc7dc84dd31d65dbc9768eb0aa8f5dfc26e976eb10b574c110811f221662146e095d5329d40761da90f89dcf23ec77388ef06fe0bd44788221023e5e64139847f11ee460c33b910b203a23bcbcc9411329223c280ed36120be407495a937f08363ee4c4e94a331d6040403f82c32a8d4076110811f2216504439782f511e21bcc13988210b6e44fc76985852172407477687c925ad5dbe9bf8221023e442c47b905f1b823ee47628edf2edd3b9e47b88f10de623bc110811f2f3263e48c1982f2e1251943a088210b6e496c17e950f1dce4b24769925511f64076139969b1f1e528c16291d0b1370bf4c4d5799af3220d4443901d0e8256e280ed79911ee4074b43996ca03b23ecbcc8741203a19dc93086cd2722221cbd688f0a03b23dcbcc95df106a407427f867711f20be446495d3023e0dec12e832531ce07a4c6951158e2e445280ec8f72f3220d444391832afe407432686cd2d495a1e41a957f203a19347da579991ee5e64b4392a911e1606e4208efb20c6533ab43d7990db223dc33b9687108220fc47886f32b3e15b485f8585112e226cc0d8e871e2e18dc7918f1529fd6136650973b1dae2d248fc573b91f63fd46728c291a2e5ceab43c8f72f32460c33b968711f2572c47886f32bea1934c865687ad0e408463288f7221e2d7c57d94511e7e48649af97991852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8476d52fb9f1e4274c06588187b20f54c40522f87420a2c9825259a4b25a64642579198f240849155699a4425a64bc856cdaa0e36bab03cdbb2c0d5b2e5b08c2918f238f48fc8c1d2bde30c4bc88c8524b14d7688588f926ba5b2cb66922f24ea36bc3c892c727564beab6ec2912db9518e08f822122053b9e773990911f545968b28eeaa50730a4bd29006ad0702241a594a6a24352d4c4d55afb16a0e4417c96af2b5e5e4aaedd7e52682576c43191212d055f0e98997c32dd64a0ca31593b9e9a45b475956dd8086118c12996dc9dcf3b9c26d993b11e263a47a9811f1dce08bccbd81051fa164ee7a98ee732ea23ea7a9cf533096047c47d87413275508e3018575284564eec9d91810db23d4c4438835230619dcb0b950d2b9223c4800859f24c24b344398ef328864de438e87830eae5fc2930cf5324c223c4c1782f52302167c8008f692fb664ec36c8835230623e412e992b2b6661fc93488b1115e3dec87390e9253659847618d9d276e4454837587f9ea620d4ae4987f110e543433b96e4ab6723e412e97db110e56cc933938505220a5c07687831d5e1c7475c9402a70b4e1447c55c99ea64984478982f1dce4e3e27f938e9ed31d047a988350cee22cc71b88b91182626c7738f6923025724c1585792bbe5f6cc9d86d9110e585ca86987f30ba50ccca884b9045e23c4bb688f906f609749338fbb304a44acba89197011237a424f9168aedb4b34439976caea35bac47c92672ea249d4759815f2d8603e489698251b565b3c8b1900d04a64a0aba8c8f904b25d447138e251c3e43d4bb2833ab2771d0447d8f5330fe221ca8691811dce460cc9d90390cee20d444391f5321a23c2c9dcee723023d4cc2e92d33055460647d88ef1ea659548c08f530cee460c7738835110e23bcc9d903923ea0bd4c3f950d06fe4d84bed8fa8acab1d3439798daa3eb5f6c6d782f506fe4d8447c963931b647d4ae28291052e3df43c1909d04ea61e4b2a80ed24cd40e6abf982f11e147d647c839123e964ee7a9993b024a55fac9dc8ef32763d4cbed90391b4e48cc3a6872f2e6623e41298221226548ce7738f5311de64ec969985ca0733d4cbed88ef1b5e64ec81c874d0e5e5ccc47c825904424d6a81ccf531dce4b4cc2e593bb18623c27a9cee70cee041426d88f11ea623e4397993b0dae192443b92712072516c91988fb045e36d49f292b52b123becc6b841926fe4aacb608f5f1b7a3bf470298c51f1e0224c38916703d2081c99e941d2d2239fc6d581d1231661b471d9430b27723ec7a988f90e5e23c4c9d8fe905ea3b9c11786770db2047ca258105230660c47608089069658948e88275213a0e8c9a595770efa3a8c3c290e311121e347ba8fc721be3b34c398e88b0633b9cc9d88f1045e047c8c18f5311f2572c26d810530624d04a9088f13276460c7a988f92b961934c865521a2422104c865873b0e63b62c9dcf5311f223c4477993b05ea0dfc47d952132924d82a90cf5311f21cbc477952111f6088477395a7023e5a6aad3c4db020a597cc3e9341256a4482a90c8ef32760bd47a988f91dce460c326864f024a5484044834b2c4a474413a909d07460e6c9a595a711f602041a58da71b4a367c1bf82f509b6041433b936128663f6494a96d52eee43dc89592f5227a646aa90c8fb1dce041426d8f5311f20494c9d872f11e2460ca90822f1dcd5486c1893412a42541c95a9643024a23e408284db30624d0439795212a0e4ad4c3e927520521184237847d11de0dfc17a8dd30092089c77596f92fc609d441095a6ac87417c20a82751042569aa90c10509b660c4237847d268223bc6d795211b4609acb2194a2aa4323bc6d7837f24ea3acc9ad9029289200f46dd80490452089ca9080ed1b365be49548eaeac8761e43c99642a5534adc99056f9a0be53f49818dbf2df164ee4778f5311f21cbc4788ee7318660bca32941504420bf447d93613276136c082965f30fa4ad4b00593b823e5a6eb4d935a9ea723c477384db020a460c33b8f530dae192447d822f32764aa4afa97092ad23d7c8dd834b30e25a4471d8e3ea37723c48c18ee71ea664ec08284db0c925c2495488fb23763ab49d5874127c93ab63248ee711f64aa48c1810509b65c248dd934123d2167cc95825d0dae19dc7568f21256a5b5c75c856d30ce4a443a6905f1b8651aa756cee7020a1924117859f325623ec12e86d70cee438c814934123d23ab495a96d70ada4a446dc905e9d5b19247564f5f840651040458f5ea37736d411784db020a597c94b8dbd2c764e1c103905f283a46ec9824db99b7236fc8be57098cee1924afa86f50dde167cc9591e10dae5c24a32874110421ff417e87cb1f6a398cc53930f21be606c30f8f792192170c3484f798cee3de475493d8b27723ec477839132760bd4b5c955526c164ee324923f072223ec12e822f09b60414c6194650b6e208417e87cb26c264ec3a088fb0c924d04b0091e90efa414c3c08463259e09d402299352e1564ee7268efd1c0a4ad4a9792b724e236cca7055558f6a5552b5cc649247e23ecab49441045e136c08296b9275654bc702874127c95ae6b5c864911f6097491f993b2ad251041c8822f09b604143a0972f04ba4ad487592b724e26282b97ce0528d755a4a20825d09b64d049f291e920aa45f49c3942b1b96) (ReplayFast.packedGroup 6 0x1554302991c9cd7069c8f255cb8db2572cb3c8e6aa87711fc08f97e4aea74f9c47d513191fa0c048984ee79dce5d4c1d988fa9b3b01fc0685811a51e6042968ceb70aae4b4475756618de65af2ba9d7532cc223ec7738d9d287608bc09b88f1104241c4ca687412dda52cc7d082750efa49acc0a88f907225444cb9936105fa3d2a935d6ed1dce11cc6ce810509b608bc09b8e04b02b2084c0a987f2b224d82b76c8fb1b3a41c4ca696ed1b6a3b9c935819d24d6066c8c156edacc25bb4838966111f63b9c6ce88f110426054c3f959126c25374ca68741200219dc6da8137319a114ca6292c509765a543e587c9329649ac2299737026e43a470983a30736586cadd97b12679652eca59938b29b41c47738d9d11e208bc27e81f1040e653426d9719329a23ec77384731b3a041426d850120e223c44109661045e04dcc0a912f1f960bf492d93611c095c6647c83912e325fdcb5490d2ae3323e447d8ee708e64dfc6ce84db026e5c64bc0973905f6460aca6d0711b3a3b9cb3084fd247e23c447d90010a02081c410994d0e5a44bcca596c10f9264e633b99391c6a20d4c638f7aa0e323c44779071326e367447d8ee7287623c447797ff0e8257e4a6788211efa598480086d90cee5374c8688f904ba221c3be871d28a623ec7738d9d287623c441088ef2ffe1d04b308f7d2bf2533ca6e990d11f21144443877d0e2e097433b99390db2384c826837b253220d4a1186491c224cacb3654539f9a514cb6090410ffa2034b3d92d925763e1430f86ef12124b7c7538ea52992392c332593791f63b9c6ce874109b608bcbc78e13326e5fdc7f4906521a623e40ce8f62aa171ed4a85590da00223bc33b8ecf29a61e343c7990d0c0e20f4a0755f99dce23ec83887411b3a50ec478882111de5ffc7be96610db219dc6da84532bf23b9c47d8d9d20e223bc4788821201e384cbc755f9910e23e4afc877d04ba467c47d88f92ce6097477384532cc219dc6ce94dd327223bc6da81371c2664b4c48837b106a12ec23584771e260874acc519f84ea3f348cf925b2b1e4e1499e927b1d5e477c94d807d20be4a42bffc22f1dce04dc7d0507191de3b9c6ce88f1045e14040f882071fca23e48388ee711f63674a1d88ef11e2598411797ff0e825f12838c4db20e25fdcb5490d2a0e3367477384db11f611cc4789661045e41c4c62982f2f295f16773850120025f147f288f904ba081c27e88210cee04dc7e694532d82496c40687c92cf64b64be8861f107a5f4caa986ef29c63e1476f834706963df494b92df086e457abffc8f11dce23ec6ce88ef1fca23e4b30820703e204dcbff98e720e249ec3a088ef1fca23e4be2867711f657e412e850108a61b647e6925b2b1e3b647fc8325252249a41f08e89232a41bc7628eb300fa3abc138919eae6f113c25e83952351653693d9183a30623e2b3dc7cb2cf665326cecd9d11ee5aa4478555385fa1b5c76c95530649476e47d8e0127b965362d686770f961f247da92d929c6533e32394ce9b3b367447d8ee7026e6534c66822122163e3c8ed978f2e6e3b9cca688fb1b3a04dc7b48e3508e64afc3a0822122166334b3097530cee23c4c3f882128a656443e493612f024f74c7584dd1082574ab9bc8f92e725cda7b4cee7026e23ecca698cd1b3a08848858f8f2cc223dc4648f692cc223dc95f8ee70e8223ec09b994d0442442cc6697531b3a23c47a9959705f261fcbc94f6991f2636c7b49739072209748a38f62a3b73b9c09b88fb329a63346ce822122163e3c10391e523b623ecb748ee708e659841038137329a63346ce8221221623dcba986771b6a1cdc47886f3301e2084c3f959126c25e049ee954709ba574c42b9338a3b723e4c6d973787220a647b1963d2e6d603e8f284732ada603c17d91db262e3b4cbea939909ba43f2b74cee7026e23ecca698cd1b3a08848858f8f2cc223dc46496e91dce598447b92bf11e213f447d994d2ea6367439b8f532b2d5ba647c8f6931b65ce41c882fd1ec65cde03f8ff8ab2f19dc71a88352b2e5cdcc63992f1162503aca6d2bf11ee23bc4789937acc260bcbca52bf9dce23ec2298d9d026e140417a92bf319a0dfc11093612216627403f9937329a5e3a95fcee711f623dcb3088ef08e6652447c88f12f2a4afc326990cb29b0aa4b1351159dea634a6ced6611dce1ed46ce9115329a514c47857199dce23ecb3097190cee64e4aad84dd222a5ba482387b51b6a04dc11084532ea660ac786925b0ffe42ccb4256e98f6a23bc40196e8a22b23ec77384732cc21ed43a0994911f21ffc81788f0b2931144c484d9dacc21ed477388f11b3a3d2cca488f89b3b3b9c27e978f11f5428647c887721415f2697f97c8acc3642447d50e985ea384c9e85797a64610acbcb50e7a2ce494ab01c3b309b609ac21196029ef719dc39b8eed1fba64bca07587fa4b60dfc7e555b3a96a562abcdcc1311f230a487f979a9ed30e44021867711f60974952927328aa0a4c03f9822afe34a949ef93dca6f357bca9250a191f21ffc850544394f23d12ba3cc1d2e8d466e3c8919a9f4343b47d052618246442cc714f2f88aa3cbaae4c7931bed460e7b198daa73b29e48f855f985fa0bec17b95f92d2a4e74c1155a3ab465f028c0c22105f212e4ca78dc09ea7205c3fd87eea4b331e492c58e9a13a)) (q (ReplayFast.packedGroup 6 0x3b9c47894350f8223eca328e6d1ff64ca447c98db2dba0a5c1b896b69cdb46ac47d8e6d1b3e36846d190e49cdb3b9c47885b7286a1f047369429020a51943a0881d28be19dc47d8db5023e0884117927b2ab2417c9888dad09b61064822934104ea1df472890ed1fa63bec814929b21ba618c0a68fc0a62323ecc4b8463262223e2aacc0811ce24fb47aa53119dce4c4408288fb30d6417c8e390b103661062988d341262150a633b88f711961bcc2c594292ab246bc41f88410d1a1a2cade864f1fa539b68d592ab286a23c477387c128ca559c4788ee70f8251949c788faa55723ec110811f2215559e18088fb097250d433b8ee711e223dc46586f30b1646bcab386b7238e61aaa1ad90911f539c60408e712869474ec9f94aca35723ec8d591d325560eccc2552aba3a623c42db91ab1dce1f0447d92ab026e39b423c9017255639b447891ab026e3b9c8e988fb32ca231c2db86770dae192441a90752d5236d427f97dd250e23dc9e8905925c64e54892839d2659405e7c0959511f21d3422890172d4d39b677391ab23a6231c478881d0b6e19dc3e088fb28be1c84736995122a653747bb8587217656447fc52aba356612c8e9d1ab0cee3b9c3e088fb23a64aac95a83b3076a0edc94e99732bee23dc26e8649045e0414cc093a1267a23e495b90b50722097403f8dd706394aae8e9847f1dce23c440e91ab0b6e19dc3e088fb2d5236d495588f7219604149d0975d097a36b495284db108247549aa98ad207a09bc1f0933d21de47648f68dbd1d5e07b46ce575d91e25aa447b8105235619dc2db92ab219623ec6da91d308fe3b9c40e87c12eba46ac33b88f12d5223dc47d85b72556432c8e993a1274a4cf423f81051dce1f0440e8db52b62136c877575dabba3e04aca87f111f21d3492d825d285a5d7482f8081063637946f88def30de3d6426e81e929b251b47e955b1a99a47b46de95b10e6e58a488d51d391e246ac33b8ee70f8223ec8e983b32a5e51928e9d1d3020a46ac11788f11dce1f0447d8e63026e11cc6de8e0b2d65398e8e98105235619dc36b822f1dce23c440e87c128be16dc47d86492d5251946da87412556631c9c78e630fee1bd4c3b88f91c0212f425d92a509b622ec9ab88fb020a4bd447c825d29c200fc77c917d06e20d9c9c3829105da372498f97c928824cb403f9542a9c323ec08292f511f209743a0986929c24d0423e93e510ea4c3c74f8ec90ffa37dc996827521ce615aa70c8f904ba3ee4877905f270e066cc3794e11eaa0c8a700c8fb1dce46ac33b88f10b6e1d0432498c723a61f04a32938f1cc64aac37a987711f2097423188f123563b9c3e09465045e2074a2f8e0111e23b9c8d587c111f651949c78db5020a08bc938945a9c03380401f8ef922fa0db41488dbf1b966184a2090289c033804b8f88fab0ef1f0476794af1f8661da8e9c8f12d5223daca8c7c111f619dcb4a88f904ba0e44c2583b308a265448e99497010251527dfcfbf11f14d5e9d583e507b64f949ab5973a56a0ed4a14526b88a2479a7d1d2351f454b7691d92dca37f46fc7f74fa1ae6a5e6aa2bd35f322d3efe01f8fbf28ad5bb61c89748b29b00fc16f917ca0e34d7c79d51abb21223ea7fcd437069a3fe274cd67d246d4d2698c9348a37f409ca47cff5297156266749376a9f330a491294f9289d4d2691a95511f4748eccadd67d25bb3fbc91bcd0f246d5b1691a967d2476343c7a09237a40a4822ae6d1ff19325732901cc9724053cb679692369f173cb467f54b9a97248da9bbd4b919fd48666438c9c9e7f3cfc90c5211a422486290ad2152431486e79f921aa477350c91d520b9a86482a904cd432411450e94d9142b0233e9cc084e499c924ddaaedd8172bb550eea1d88f29c4316847105037a06e3e2a6c9cd932d896566cac88eea15b42b447e57f792525fda7e4c11f1f916066c0c88f29ca3394496e573789e25cda797c4eb1e5d45c68b888faa54719f4951528f85124a3ac5acd933169505ea2e94169c170dfc17a8e0aafcb4c4c01e97e506fe04741108f50a3130dfc873986b06324622a2dc8fb04ba118c1bf810511fa19dc77386d70c9202b4117945b30d2656cbca91e11ffe3bec7d1545b876654ba938c6490e5e47a4938945b26924d04ac48fff0b0e1f1ca1b95b1291d54be32492b52a5e49c447c825d237e5cc27d1c8fb04ba23f433b8dad1f463a6423184dd20be61a4c37831a9d3323f433b8e1d08c6479a7d1d5d51f4543961108dc0ae634ad495b8dad06066182b79d42b2b854d5e47d841926ae45c27d1c8fb04ba36b423193331f45446e0f69256b2930ecc2399948ae77350cb9d97a116922d4aadfc0d32b7d4e9e3978827110e1c849d385b30aae446c3c453519a1e4814674902727064d42b0fc47f2c3d621e2299263310d620612d9880aebf5d7ca565661904e39f447b866911a65982ab3c37f26c14c46413872f267261acc4b8ec32756541c98895672de53cee79d97309c1f118c70755bdab7a4392ba3c8f918265d1ac8ecf7d20ee1e1abcbd79708524c8a7c5d17f1f163b7c86591acab3f1fec9934ee191e216dc7705329904e167c7ff86770db223dc99488cb0b161bccacf92f3323a1f1441f871b0e7e3ad43ea8e99235549ee0cd83b924f54b9639792cd25c95a4eb4988fa9e375b8c78d96c8b23b) (ReplayFast.packedGroup 6 0xbe4736894b27fe133c47887412c024dfcca988f910ee65fcb5493e12e6e485480294a52fce0d141a48221271a3ed430f916b1dbe36f497a92fea71b1d0447d84b9076a4e32767c3dd2fcd4e369ef96df25c23e4411a938ca42b23ec1da914332a623e4587948d111222043a08e6d10ee4f848108c651716067c5a48f1b241e6414b9a88f7221e2d7c90a921d29f2406cbcd922d21fe23c4b548ecf1826133cbe5960126fe4c8c61484b905f23fd4672894b27fe33d47f88f6f14f252a4ca988f910ee3fc447d8e6d076a450ccbf97370e824f8447896a92c024dfc17c819f11ee4ffc267889511325fc49ef96df04423e449b1823525364fd4abe973710421d041da8ebd29da3db477a82750fd600d48639044aafb3ac430f916b1dbe3ee4a45957ca95352a463c9319246248d49fb90ab253642545468f431e8a4d14c5292412e8e5b84636924b24925ea4901967d19d2343c9c190c5204e3d04927924d194202b41bf9088a12b4ffc855929b09720be4ac0892b03be425430f8fb527be5e4c18e8dbb04aa461401a8ef4a7ef23e49fb959f263555f6a7e9186b2a723ec1da91430e8258049bf84b905f2067c47b81a9034e252c9ff88f132a60e4484b825d1e0e4a6cbc98877275655241a2834927ea00fc8d4917d25fe53ecabe8dbf22de40a476f813503ca07fca208f93230e3af484850978e82425c9f098049e372a34cbc583792964f9c47d514392964f9c47d53c18b0a4f0485f9143306e0c8a99fd33f28f15ade68b92049ee71d047b9540da78e5584866940ca35b23dcac193c92aca18cc8d6510789fe5d2aca6d94d11f151be2d0946e9c73123cca952d38de21bdc484525d8b6a4972b71c7c105fa3eb283bcebb020241dcc01512f8c8a4f24897593fb27e4b1ac5bcb5f316e47e2b54c5b528b15b7686685573005431ea7e90c6ae430fec6de547da1ba51f270ac8270b6a155c70a55ddabba3beab4cc3b511f550369e4940cac2711cc7b19612aa5b04c40d394daa2b320043739158a4434884a969698b18742a4c79952da1fe54b29a4d531269139b673688f1318639b477388f12e4223e447d96dd0086118cb5483832dc61eb4056822125a63f247cc8e392d923adc88383712d6d5aa67368ee711e25c8447c8383103a16dc3d688fb11ee19a4b5486f30b16047c78d822108c6010c70380ad25865a1489f837106da50ac762825921da15546ec93092daa4c04c248f10a09723ec231904aa1e723ec23190f321b240a2736ce6d1dce41d447d83b51cda46ac47d8ee7273e504447885b72f86048c39b907525ce0be4c1f8f711b3e496cc71583faf8646ac091939f11f66334c1f84b905f25d7cc0b8eb2af873b9c478881d0b6e23ec9cf94111cda41d425c82f92f863e047738e6d20ea4b4cc1f4f8186966032be1d1ab11f63b9c7369075097223c49cf94110e6e0be4baf97c31f021f0c3df8eed1dfe4eac8d788f11dce23ec9cf94112f8639b47c087c30f7e3bb409093a6a35f36bca6257c391f63b9c7369075273e5f0cc1f507591fa19dc83a583fa35623ec9cf94111cda3b9c47b866911a623c42db881d0de6162cc1f91af2212527c09198cd08f21cdc81b8185228a3b84c578ec51d66020406b85b7044219a473688fb1dce41d497398091b69527e47b88f10de63b9c2db939f0b16442473688d30cd246bcc1f949f103a23eca088737321641d411082f92ebe572c8a298af2556020406b98f91ce2469c1bf8f70a55739b477387192356088408f92ab0e6e162c40e88d311f649d47599037258e03bc9a08043008a4144c588e9b2f161f0cb284db59ee236d48d355cb9dce572c7104e6588fe3992bafc8fb04b65d7a9cfce6d1dce1d0447d88f1273e19dc6ca9075271e59829cfce6d1dce23c49cf8741300e43b444388fb11fa12e4b30946511fa23ec47896612dd6134425c8e6d1dce601c8769131238a0dc40d2928d2ae63abaa32d46505f253a47f1950d045e647ab30ce6d1dce1d0444391ab11f65984110811f220623e2c04ce6d11f63b9cc0497b9088a636a736d1ab11f63b9c47885b71cda4ad41d983b512e20ee41db88fd0f8219dc8a4962f285222c426e8105282a11fca0884130e6e537c81d94af04d24f7c98999672fca3acc93a973101de0f54a24812520d6631c750997ea82b3b9c47885b711f639b41da88fd07661f04a1492b52c5e19dc1db83b9103a46aca0a87411e1640bc96d8fa520764b94c63811f044208bcaac864d0c9e3b1c9a093d52a0e58d43b08daf298a4ea4c51825b0fa250dc9f697309d8f23ec4788e6d076650541db83b9076a23f43a085b71dce3c2c96d86771f4a40ec95a92e52ab21f04a14822f0dde088408f81052c5e13744b8881d08265a2477e8275031249d49d48ec704b61844b988dab24ad3a867508fc29f4b23e4c6d825d052e5cc2972c74111fa1f04b1788c3295e4b92736ce6d226a3e92cb3d9671eaa39c27d2c8f1235623ec73694110e6e3b9c7d287c127be11fc2db94292556637a7d2ce6d1f4a44d447b4fa5a35623f489188fb097239b4a0887371dce23c42db86690de6162c110811f1b6a3e9417c8f712386496c7b086b7238e6554738935a9f4b23f498984ff1f4939b68d592ab1dce39b423988f1286a1f0447d94652ace0414705556791e250d477387c10b6e5194ab394289cdb))) (q (q (ReplayFast.packedGroup 6 0x5ac29f0d3e111f54b4641093c925a23ac29f0c3b511f639b49f0819f28361354a22984b1ff94f8647d944527c220d417c84b9329e3bdcb7693e11dee23c4a2288f7106a4f1c43b87372926221ca22549390da21ac32590670e6e3ed48e688f70cde232441a88212d8258dca49982d0e3a3fb43aa87890aaa17b4bba56ed91f25bb48da95af07220974b7f80811b426534a168f072882416c22c845f0e9a0d141a495b925fe4d04bc6973c9def23dc9f0866f288a20d49e382f911e2221c77b9445110e23dc9f0866f119220d4478984b1042395ca4690cd0b0a4a8c76a8de29def23e4b76929b309620843a093f51dee395c75893c9219a5034728855710da1c5cc6093010cbe46c29f0d90911f556a637b88232b515116a2293e10f6a450c73696df2d3208bcbe790f7079a1264bd950f7a28651149f08e6d0f6a5b7c11797cf11e223ec87b883f10825d0cb1b88f909fe55a473d50f78e8239b4a2293e10f6a5b7c47d9143045e5f3c082941b1166133c47895b926823e6c87b8e4d2f660864a1f90bd09fe13d4c5c95810cde53f471b86a12b6d5a66b4c944511e223dcb8b93e10cde1ed43a088211166133c47d939709fa13fc27a84ef091e62e4bcc91cd24ba200477d8e372b72231445e9341110262547bf917129fa56da8b8c7b52bc623e43a091cd116641148b8841904ea520476f869b1f261f3ca769636a72f51149f08e6d0f6a5b7c8a1822123955f3e08284cf2f9e0c449cb91deab6f4f8447894450f6a578c47c8741239a19bcb6f8f6b2b6e472494d94810c3e552ca9b964f2c6e00fc75e905f2cce3aba9f0d90911f55cf617c94a52e7a5f9aa22d445076a23ea8c9c2e723255116267914311f6634c27f91e311e220843a0944527c2227cc2053e1899e450c47d90570e82478cadc934127c219bc47b822f306e50fa9f0c8fb2286634c26790570e8256e49a0937f09de13d425c82f927c223ec8a198d3099e415c3a095b926824dfc44488811cda13fc47891e31042511427784f509720be444a88af11325fc49ef96df2a763afc8f392e1266a107c9818eeb32263b2478383211efe23e494d887732fe4c34a0082752b82104476f910ca66b450c47d98d3099e415c8f188990e8223c4adc934109fe12e4822841904ea3b7c7c99637266a5dea9f0d3e12ea6107c94f88fb26fe39b48a198d309fe23c4267874123c62084a2284ef09ea12e417c864b0c8a43347da95a527be4b84bc98eeb32263afc1909335253609d438990ab2b824c0447b529fb302219447c93ab07220974783979332264a7c01f822d29e645f2ba9d3e1228623ecc6984cf20ae1d04adc93411cda13bc27a84ff23c623c482290f708325d4c13a88f71dbe4b847c9945510ee4eacb3888f8a8ab1d04adc888911022084a2288fb09720be4432958d219a4f7c45691cd266a22f4a2a917922e6644c94d84592902453c71c88f8b083497477d4e398ff63dfa9f0d14311f6634c26790570e8256e427784f50972478c17c8139128207ac9f0983733024eac47b88f9072238e412e8f072ce26104aa4929f29fa45928f3c13903d64f84cc093ab11f2479c01f94fd24ad5d4e990841902024172c1bd23f1f365102b58c5573181450e8a188f12d6223e4c1b9753107e2104ba1575392965d4ac1bd6b111f221dc3a0914311f60ed4736819f11ee4ffc478983705f212e444f883f113a2104b1b96df27924f041108f91292243342c293f521ba50dcad08045213e5222a48c83f10824f24c4f88210e82524443b96a927ca3bec9bf8585286e42229e0c8f1228623ec1da9837107e21049e4889f2dbe0be4b5888f910ee20843a0819f11ee06a49ff813903ca5104b5493e504aa3bec9bf93c0ad63450c47d83b5033e23dc4a584cf11e25ac4b8b99530f6a1284249883f10823becb1b8eb72ad262aaca9c8fb12964f9ab58d14311f60ed40cf88f70352069c478983705f2097444f883f10825bb4b1b929b2e5a4fd4b585143833e23dc47891432e2e654c3229561219a26549ff915b033e23dc47891432e2e654c8668ebd1dea069c82e86452ac2192c77189951dca133c47d97cb076a06a44a593ff2c2600e49ba8f6b116622b4cb593d522b256e4462937f110208846f393251d6656dc9da931b28565de28adc8f90ffe1c2c8ad8fab264e195caf9537591f6252c9f35953a28623ec0cf88f727fe23c4ca987b511664dd485099531cda067c47b93ff228622cc3da96df0e82580424984a111e25c5c47d83b50352069c4a584cf32d6425c9d588752352435c47d81a927fe133c09a94411d7a09c484c91dd212658da86bd61325c2218c1108f91046a435c9909045083245e477a82751dbe3adc99a9370a14323e4850887732fe6194af18e551eda4f22ca9c8fb12964f9a86bd30329fa3b2486b98952155450e47d83b52286654c322864b1f6a265477284b905f239b44a588f10e825b7c9ea93df25c24dfcbc982211f2208d46e388f904ba3c1c1a283492a81371e772819f11ee559475f86450c963ed417c93ff313e422494d93f5219a3af47f68ef5260200d402490ab230e22546e391b91dbe5132886c8f727ea44348668fed1d6a445c44a93fcb2a723ec1da84b90352069c4a5995308fe37ec3a08e69203a23e443b997f27c244dcab694d527de41749da8eceb2a723ec1da91430972) (ReplayFast.packedGroup 6 0x13fc99c88f1206a23e43ff91e32b064cba8f1d33911e2518c27f903511f21ffc8e687b51296478c73690352092518c47c8ffd0986137447884ff09fa08bc47b95a921964ce43ff91cd0f6e1ecc27784f52926088408f8821265e40fc8d6866b107218cc2ef92d5205a585496591b910e64c6c764919d2b761f348cc92c6a06b40d47369493023e08847fe946309de13d499c97391f92118cb9398b52d5e3d6c052966720923704bd7822f04ce0964b8a88f732c2398426791c2a06b3ff4736946309fe13f499c88f1110e208476d85b10b6a560c81a90492c2a3dcc865822f11ee3984ad4965b1cda524ca3184ff267223c44108edb2b06412411784f5023e088427784fd1ffa16c42da90352c2a4eac47b8e6121964b842d0894b2e4e061cc5c91e30086130c74794bf230e5a1471795e2acb723e496587ff2cb621ccbaa99110cd618cc740901323724a9c2f584dd117e4e4c8f79043238646449348e8cabc70964b4e58b991ee56a44108edb0b6216d481a9615110e4b2cb2d88730ebe5d543358f7d0bd6404a7fed49328c613fc99c8ffd0f6a23c4c5c95e311f2473440188fb0086133c110811f2f96118cb6f96849ffb642447d54638e824ce4736949328c623e4110941911ee3ff473084cf11e21ed4cb580431ed65b7c6f388fb2acb3f24bbf4ffd91f6133c7fe546391f64ce4a318e6d29260884a0c88f711e2047c3da95e3015a5594337830b1cc2441c24b910b310e56d41d0961f1dbe3e7cbb558879cda524c08f88f12672518c3da95e3220e069c110941911ee39840d498871a2e3fd424b97cb2eee33d45c58f1b15f62a347989821320a5cd4cc195ad2b0e5c5cbe382351692443c5af935f185243fc4108f6b30ca5e9453c98ff0b6a42a4609974726ba54fc60e922124b248b463c8b0f2f3a47e492096e118de3204bd48edd246a3394b3e8d0f1c664e0c674920323f62a84b9197970bc21e2ca4d5463b21223eab57d7392d5d65861f0974ca6f7010c110811f2e9a4b1c9bd83e132c14ce63a09493267223e4a3188faa6734ce41da88faa98f3b049fe9275298d4ce6a49933908fe09cc8e588fb099e088408f910b097239acbc9905d04aa5f9a8e5c8fb1cda472c27f9049045e088408f9909280e60428e5ce6d209208bc99c822123964ffc0d381a9267e23ecc08c8f7267209cc23f84cf30220be4a498221023e23c488584b932122324bc991811f1e5fc49ed87c9235a4f5cc06579381f6109420e5339b0220be4a498221023e23c499c958330fe23ec88599092fb636bcbc95339b02223c47369049219608bc47b888710424ce447d99090cde5302c08c74130220ed447d5811b02213fc26782f9023e23c4bd58d9908fe09cc6fd90f932ba123c83981f9014a560c82e8e692b2a36a497d88f8a0e76044cae848f2f5611fc87c8dfb099e41cc736894b2926088408f821902ce23ec885991b2fcd6576c8488faaf57524cbd588f928c623eabd5c8f130220be4a4997ab091e6574ac1987f30a651fc47d595d91f639b408f92e111e2604427f882128de13bc27a822132ba60a4c3a595da92639b408f8221302213f427a84ff2f56123c970894b043233947358ff5185265746098b8b1e362bec5468f31304208bcc8297352cb23194bcd90ff3306489480d90cb11e25b046508d17099e33d417c902126be4c8482293b12ef609d480294ed161e4b44bce88412e26544cbd0925b2e8e30747db8c6d24b231e4a96547f899e088408f910b1cd6417c990905caa5b3204a9657abb21223eac08d493302239b408f97ab28fe4f842678f291cda524c08f97ab28fe4f8411082f911e23cbcac1987f24c223ea797d7ab0926524c736811f28fe4f8479782f904424b84824823511f6442c930906107164454981803732be53d2794d05711f5604647c946311f551fe24f83cf079a51fa9f0ce6d27c23664c0888f91e5239b4a4993e11b32604460997ab08fe43e46fd84cf20e609cc5c58f1b15f62a34798982104425064c82973505f2319408f88f1035256b4249933f183a4d94a2281f32b064174a6b8da925f551166328e6d17163c6ca498afb151a3cc4110941933066084c8297351826513c80d902119422d2476f8d1711ee19bc8878b5f19ea047c9af88f12aca3e7c5878c792f3a4c648fc9551248248a46368c8111f633947fa911e9e53634c47d52fbb1aa5c1497d8eb2b023047cc08928f316a029479453e1a9264f84a2297ab2836133c63294930442047c47881a72b5a124c5a4974718da23ec6729123221662dc82e95832642605482f58b79fea40847368b8b1e36524c57d8a8d1e6260841109419320a5cd4632941b2f363cd4cc194f92036345c47b910f19ea4d7cc5b811f0442442c26782f906fe5c7cb258425006e4c8479458b79942554488f924b316e5f02a22d8d311f54f8647c946311f562dec5b9240a837524ca3188faaf57642447d595d85f2088408f9609304e0ac422e99129cfb39f4cae97aaa9271d047369493033e506c9f0944511e2536c27f8ef6aa5b5ea488fd67d1a1e481491695272a6233a47968cf9223d3bde44388212b723b6c41c8ef6a9b739b4a49819f283608bca2294db026a23ecc2584d5033e08bca968f5b2ca5524e9f0944511ee23ec7309908addb2c3c7a1595db2ba23da77bc83727915ac69e395392792)) (q (ReplayFast.packedGroup 6 0x30a47368b8b151a65e4a3188f711e23cc447e874d2d8257745a4920f320a5cd4b2c8cf51fea31e48108c65316653e480d922b19423394a9892352fc2118cb0c8221023e4cdc71482351e86546484584bb26b13d0e7b393192aa259f4687920b1fde4824862938319d2549c6408c6d2e5230c460e97a116a62c3c7a156ed98ca408463c99792dda5ceaaeec8fd2bba5aba798d46311fa23dc3378f311ea24ad47cb4f51a8c623dc79888fd11663d44478874d0cde088408f8f970f6a542c41f884111f64d3cba1904731fe23e2798cf311ea2088408f843b11f6442cc668e0b313a04048934f319a2e23dc73697c72b4231e48108b8b151a65e47a88afb1e626084c82973518ca5d2cbcd9319330653e480d922b28c6339491896c52f523204636974727165e82ba5c8f71cda5f1cad088f110420d9c1b6837f023e5d2ca3188fd0cde088402182971bfa4ad46fa8f2732b237446ea85a124da550c8e895fb0c1649f490090c308060ffc8bf4dfd9cda5f1c7a8811f2e9637f49bd88fa9ea323c4a3188fd11ee19bc7a888f92da25c5cca385b530c95b467a888f91cda2a34cbc874d28c623dc9af8b8b18ca4084b6884411ffa31e45a497beada323ec47b8e6d2f8e568463c88f1015a2084810837f18ca3d4447c8235023e38a4ba58a8d32f21d34110935f28c623f45c592d52fc233945a497bf055210cc15396d128b220fc420886127965aa477d8fb51d72161485f943726c6589aa2cccf51fea408447b910f16be2a34cbc8f3f1cda2e2c6098f39185223e487f922518ca406c63c922b11e22d2490799052e6a5e6c98c9231246a0d9c3a6946311fa19bc9af8b0f322e2d4cbd0974718da3204bd4967d1a1e482c7f79209218a4e0c674920324925f0492091f92c521f2c3e487e9219a51647da8ebb1f26498c76f8dd529ea107cba0562986fe2a3447898932c524c8ca2157bf91ee443c5af8f3f18263ce461488f921fe489480d922b19ca483cc8297352f364c649188d172d8a2c3cbd499172f7e3202ad0c8f128c623f433788cb0b165abc9e28e152b4220fc420868d27963f4a7a8c3831cda010cbe390cb015a23c4a3188fd11ee19bc1108f5111664c948558f972ab62084b8b883f10823bec34f93cb0aae44fa7a8c8fb06ce39b45c58a8d32f22d2490799052e6a0e0c17a946311fa41248ed98b329f2319480d90212f8e08d408f974b015a23c461488f704424d7c7e484632fc259047a887c90f961f0463c922b26de5b5cc3a4f5188c60bd41c18291052e010ca3188fd0cde088408f9893252605946f9942b1ea23ae4b6b95b2b0eb6564c3a9174a6df483cc829735052a345c3a6930d161e339460a99172cb22d4c7b397a1263230749188c3126de5b129c5ca8d15f63cc45a48b52ad8b33d4b62530387360bd4bf0942526064e2a9bdd37b2c7137f617a8383052e010c110811f055e0ab4c728dfd24ee476cb1594c51be601fcb7956c591f633947fa96c4a3b702041a583229c6f22cc33788c91c6d48de76e97c1246a492491d92031fde5d6491b58c3af4a630ab35cb49241d3ff647e92b5119623ecb1783b30f8e1f14986528fa19a5232c5ad46311fa1f2c3e490cd05fa62d4947839120923ff423c828d08a259ac8ed88f7045e23c491f8f0301fe4c2ca3995ff0b6a6302b35c2df2cd5476e47e88350cde2324ae991daa3d71d048e68821110e52343aa91eaa35b3d8c22291aca3d747ac89755d9a19a23e443b874128c623f489a88f70cde11fc1398f89261a5234ab697370ef61dd488c88f130063aec30f8f9320ba576476f84d71f724e64a7e841f291660041cf83450716464a958c8210aae4ac2b10ceb320be588499080eb1d5d3efe117946311fa23e41c890491f7e0224040912126c13efe08284db30fa40b4adc8fbf1e1d448689093ff0cde434a702c7412d5223c2b00d8692c5541dea3188fd0f921f2c8668741261a5234ab8907728c623f43a087c90f964c3427b9737219a58041c8866f1c0a07844788fe92d523ed47c98edf1f724e64a7e906ca0ef07e482e907711e13816a3188fd0e821f243e5930d219a58049bf866f1c0a114447e866f09ba57ecc2f972124d563166748d0f2706482c86292091fdd3816a3188fd0f921f2c86687412c0223c470296a91dbe3e4c7da5433907e2104b1b57738a025dcca1988649f37140408284db045e1cbc43b91e927ca3e6c8168efd1b7a631499e987122ce079c6d59542a867192c3229432af7f5efc63655c3b176096c03f95c2b2c723dc8878b5f18262d4cbd08c1d26ca48b48fc9241245231b479a95511dba48d491d8fef241248146878ce52cf95efebdf9746a963136c98194b09c9f42b49e388871c9e192ccb156af91fa232ca4957278c8a56328ced46311fa5d0c47858ef84d6528ab7dc27308fe4dfcb7d842331dd46fe6748f8b2712481490491bea05b4d0470252d585ea4d8274cd7a1246a4a0c74c5493a92623f2b1dc877020a08bca3188fd2c5e4f5426e88cb1b7a106482f822121cd53ae83195b9268253acb1d56578f8e1f14b2b930ca35b066cb0654938f8258ba7fed463309623f2ad9c8fd247e01fcad988f6a093097447d555f91fa1f0441a955ea3c74f24aca5349a4564d2281ad7a924625b1274cd23b26323fbcaa88e98a67348247f7546391f60ed43a088fb28c6) (q (ReplayFast.packedGroup 6 0x5d3412e83911f92442c17a971f313a592cc2183d7097601fcc3482e930265f7c97f95792e595ab665096ad05fa58f475b93d311e253bcb6098131df60ecc74c56ad8442047c02192c731ce5d341c88fc92216592c9ee936130860ba41eb84bb2d5a5592ac6d46311fa23dc337958d229250cc478514991f64d7c9069149161e645a8a4ccf51fea452463c8c652092636c87f8c2911ee443c5af94632b1a483479f8e6d171638b46098f39244a406c810922b19423394a98923530426414b9a979b26325544b3e8d0f24163fbc90490c5270633a4a938c8118da5d1cbd08b4916a5452682498db11ee518c47e958d2d5e46744784e2da092636ca3188fd2b1a38b48ce88f09c5b23dc824958d28c639b4c6d8ff518ca23f467a866f26be2e2c716978f076641dcb6f957304ba0e442318fc9023e518c47e914925ae4a54ad99475208e4fec04096c6a33b1d04b6096dca0ef0e4408f82fd20ed5b1eb638eb2a0ef4d8483b558dab1a518c47b88fb11fa412433798db1f2e20fc420919cab1b23ec6328cf5209230a447b910f16be4d7ca318e6d1716636c7fa90ff30c2345c587958d2422304c79c922520363ff463c9021245633945a48ee9320a5cd4bcd9319246248d491d8fef24124814687967d2f52320463697472f422d4c90699169ffb319482498db21fe30a447b910f16be518c47e8e6d30c22c3c9088b8b2b1a304c79c92252036345c43b96551fea02b467a866f04424d7c4658ffd19ca595c41f920d322e6084c8297352f364084916881b0f8256845a4836916a65e84ba38c6d1e6a48c491a923b1fde48249028d0f2cfa5ea492597c1248247e4b1491c726fe413c35b93e502ae196432a90cd21ba46c2ad0ce6d2b425f1ab2bc87711fa2194b1786452cad563682498db28c623f4c30837f015a23dc337822100863f2470792d52b1a210471483692d623ed43258e049c534ad4c6d8e6d015a047ca3188fd2f8e38a498288f1046a4c0c91196dcab1b4124c6d957305ea518c47e84631f9221dcb2a837f015a23dc337811f10ca192c322958d2dca3844ad990db27ba03b4b6356b1b1263accb22989f11e16186280978ea093518c47e88f70cde088408f874d209220d446488871c6e4554b1795d511f649a4bed97e930c2518c47e8835119258bc3e487cb1c9e433433196b111e16186c138daf298a23e476088f1104239f2824d46311ee412447e866f30c20dc47985861a86623c2824c8fb20924ad46328f31088a345c67a8c2928c623dc8878b5f26be39b45c58ff530c223e460990ff1f420dc47984fa199424834b578f3f1e722c3c91299172036608467299051f424d22c30cff520924ad46328f31088a33d4a318e6d0442047c9af8b8b1f9238b412e846307720daca15807f30c262741eb94f09c5b23f4c598b4911ee5abc5878ee9320a5cd4a7c901b1942345c672934925065e845a9920d322d412647d904911f243fc6098ff518ca3cc42228d1719ea30a4a3188fd11ee443c5af8e6d26be2e2c58792111e72489480d8e2d06e23cc2716cca119ca4834c8b9821320a5cd4bcd93492d5e1f0441f88412c6e23c29a4cc7920424d22824cff518ca3cc42228d1719ea1d34a3188fd1cda088408f8b8b008662cc231825d209209742318fc90722010c7fa8f31088a33d43a6946311fa23dc33782211c5a0dc47984e2d994238b441f88412bba31e4cbc93c92d8258dc75896dd2dae433417e88970aae45f479286610cba58048a7929b1b8938b6a3188fd11ee3cc42228b4919ca3284c598c651a2e33d4736935f17165abc63c8b0f20423ba4c82973529f2406c9159531246a48ec7f79209240a343cb3e955126324a0cbd08b53241a645a824cafb2e724b1cb7894511692061c90799052e6a53e480d9049072213e41b5942b00fe38b4aa150499942339474c883f1082577463c9021245654c491a923b1fde48249028d0f2cfa554498c92832f423cf45a94e9995f6514490799052e6a319468b88f72d5e31e479e902124562d4ca988e98b2f340845a48ce528c623f4c598c651a2e4d7c7368b8b151e65e490799052e6a53e480d922b2a6248d491d8fef24124814687967d2aa24c6494197a116a62c3cc8b55dda3c623c2b00c39123b65802798c74d28c623f447b866f1cda4d7c5c588f1151a65e47988ca12d825774a19904908822c3cc8b982133066414b9a96eca86723f47cb87b52865412647d8cf51fea518c47b8e6d11e23cc447e874d2d82577463c902118ca443c5af8a8d32f23cfc5c5904918263ce461488f921fe489480d922b19423394a98923526be2c3cc8b9821320a5cd4bcd93192aa259f4687920b1fde4824862938319d2549c6408c6d2e8e5e845a48b52adbb20fc42096dd1df5412647d946311fa412473688f11e6262cc47b874d2d8257746508a8d32f22e2c5a4920f320a5cd467297e119ea3fd4a3188f71cda23c479888fd0e9a5b04aee8c7920423194c598b8b151a65e45a4920f320a5cd4a7c901b24563284a9892351f922084614910f16be4d7c155946f14f247945508a9f2a3e4c8c06e98eea3cb41c45a997a125064c64aa8967d1a1e482c7f79209218a4e0c6749527190231b4b77924123f22c3c7a257e1982a5bb423188f11e625864110811f08760a4cbf096df20ba0bf48f281011be64d84a789398afc3) (ReplayFast.packedGroup 6 0x3ec95a88f104e64114a3188fd02023c14afe97052efe5b74a6651cd90423b6aaadd46311ee4c4c47e866f09ba556a9efcd9f1b4a0204c4e93df239a4d844048e649ceb39d49a45881b1025cc2989c8fb2b1a11fca3188fd11ee19bc7368221023e5044139931324a64ad441f884126fe3e24b0f8221023e518c47e910b233a23c2b0fcf8f2c3e518c47e88f127926052b0fd05f1d66587cc3594a331760b8c17284dd24d212f416182c5058e4bfc95293c52ae64fac17e905d1d5e375419f5253a6265634139941111ee518c47e96af24a655cc96b82fd0f961f246d0834b26c223c492d8821207e3aecb35804f05a65bf4757566b98ca23dc8878b5f28c623f4ac694112626483479f8e6d17164b5c17e8da126c20e446098f3924a655cc478987f2b061d043e587c9072a0e2c410925b207e59ac75d958d04e611fca3188fd11ee19bc9868f932f1e0ecc27b99271dbe3e2498b81f5260d59ae57d966b320a5cd4a27901b28ba3aec8088a790696547cb578ca1204209cc7fa847f19ea19bc110811f26be4fac75780873282474426384d72b8a0b145a495bb294a2a34963900532363cccb8d99632756345c7658ff69bab375410c4ff7a5fe3fda6d0d46311fa4b5c3e487cb1b42494c989958d28221d0447b866f0442047c9dd910b261a5e3c1d990772bb14eee17e82731f1e528c75982c52fd24eecae952d79b42494cab9946311ee5abc989958d04e650443a088fd0cde047cb6f929525ae56d408093c30442047c6d1803d009a4fa447894d12c7a40448e753c39f1e4f0c04088f1202247349ef8e6529554f0e13994a31d660b1cca793c32c7939969f6963ca39f4f7c03f91ce9b43518c47b958d28221d0423f88fd0cde088408f8da11b4a3f240c080ef01f610949bf8e6520a256d46fc98bb009e21ac96b95c5256e58f43ba87cb0f9201fc98693472911494ea3188f72d5e4c4cac6827328221d0423f88fd0cde088408f82cb059e0b0c73292532b1a0b2ca31827328221d0408f88fd1da61f2c3e490cd261a110414682a52bb2648c47880872d524c2a769d58d2822518c47e811f11ee5abc1678e6505860b2c98982730e8211fc33782212dbe4b5c90095b51da63b7c7c98de129463afcc6a88f1219658dcc1d8fcea4a7442c7c794a311e26054ac1925305fa648c9dd834126c23b4c26384d7072a0e2cadd9036a4a74b5c9008de191e2378480893df24a54c4eac6941108fe518c47e88f70cde088408f80ad06fe4c4c9f883a125aa5f1ca3c92b5107e21049bf96fb31261f2c3f087e91f6a570c43b90cd0a8663048018fb0ab87442c6e0905f2b8650c2c49c3a104e611fcc4996b12dee3acaa3cd58d2f8e51e41bf92d505ea4e94989847f0442047ca12946311ee56349f888fd2f8e51e49d2931306fe504433799810c9619147088fb5324223c4ada989f020203ecc4c971ea84b442c82f98bb1d5e01fcc4e94251b5e42c41a4834508b608b4bef57c786fe4b54ac68273282211fc47b8e6d0442047ca3188fd059e0b0c14583712f8e23c4865944d256a20fc420937f2796528c885803d22da037481596dca89b4fc49d2931304e650443a0847f0442047c73294a32216061443b95b9330251343ba810122326262815c58520555636a3188fd11ee563473088f720925634a5088f90e5e43fc609946311fa232441a8c290cde443c5af8e6d0442047c9af8b8b18ca4554b1795d524d223ec67297db2abe5fa463c90211c9e2bec8858daf28a23acc9ee8f8f1e7e3b0492d837f294a3ce4650945d244a608480d990524565cd4a98979b26325544a0294632b1a412447b94a111f2393c57d8b0f23f95016b8997a12e8e31b4640952719d23e2c9c49405200a23e4682901f07c6466aa02d40524a24934ad19248a80b52e4a024e4f91fa20d443b8e4ea943518c47e8e610086518c47e88c9106a19bc1c891552baa49a4a50947711f60c54bed8fc91c1e53ec72090551c9d5636a3188fd11ee19bcac6973911f23e5c41f88412e8623c2b9cc8fb28c623dcac688fd209219bcb9c946311ee563447e866f1f2e20fc420974311e15ce6b9c846304ba5ccab9cd43311e15636ac688faa73b2d7c47b88f1151a40449ce558da8c6319447b910f16be563457d94511e7e33d48248c291cda2e2c7fa98db21fe4084b9c8c131e72489480d96ad1942339486296ad0e82518c47e88f72d5e3c2c41f88412795431663c922b2a6248d4a2e9821320a5cd4bcd93192aa259f4687920b1fde4824862938319d2549c6408c6d2e8e5e845a48b52acd751445a4920ead5b5ce48248ff528c6563467a88f730c2345c67296ad256a5abc63c966aad5b56348248ce530c2345cb9c8ff519ea5ab447b958d28c623f43a0904931b6047c110910b06fe4b5482f82f52e7219bc46587c1278a4a9445788b1319e5c7cc4b977b2c963b0c9d59005008a5c6c8ab87fb0f1e3dd497992d311e15ab663c966ba0423194c6d90ff185223dc8878b5f15f6514479f8e6d1716304c79c9225203648aca318f3d2cd66414b9a979b263248c491a923b1fde48249028d0f2cfa5ea46408c6d2e8e5e845a48b52ae734124ab998db21fe3fd43a0946311fa3194ac68cf5185223dc3378e6d1716010cc5983911c1e5ce49128ce51692417480d96ad0442047c02192c7030e118cb7898e72e72))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc9ea8dbd2cbe58ea6fccafb221651746fc98211a2e2c3c8fe97131692339488091392ad65cd491292829bcf0d2c110901127be379c8c6925705fa0e546f691d11c9239149f156a39d5e58f4b514ff39fe63aba7dbc8fd1f6e1f04a8d96af24b65b7c87351e3a8c623f4420883f31021d048f188f0a5074a0c80d9348ac7742c475952958f261e1a785d8811cda088408f9313045e518c47e87411e165ff43e096df204a6484a8d81051f6e496cb5790e7252a21dcb1d93d512e2502c209927502a2051c70c9176aef762047368221023e4c4c117946311fa1d0478597fd0f825b7c81299212a3604147db925b2d5e439c94a8219033a4cf495b82552ef658ec885905eb1036204b3197a706fe4b52b31d46311fa598cc4088351f2e56aabd3d46311fa598c41a8f96ab57518c47e98812fb6221c41a8e6d262608bc110811f287a0674ad584f909e65e9cb31837f2caa585cadc910b1b5e5314c4e971f04b64a6c93484bb1b5a574c72392cd10e6518499e82632c3a61e41eb839b311d5876131961d06ca61e2a30c221023e518c47e803728c24b1ca4095bb229e46cc7648e8b20155726135884f2b92528ac40d31332ea4c4c736822f0442047ca1e988111f24e1cc6d55bf830656fac40d8812626136c0828e6d045e088408f943d033a56ac27c84f305ea0dfcb66808901020d2c19d833d04ea09c484e839b06ca64cc94680371f7a550c9838ded01a63922b66d31309b60414736822f0442047ca1e97a728c623f4b6688b3205a5b34a3188fd2cc63e5a816d2b5107e61f481692752526579c8f45293a2164a4c96356cd86fe0bd4c40931309b639b41178221023e50f40ce97a72b565b3495a987d2c964c4c736811f2b565e9c1178221287a0674c4096cd256a61f493a810509b640b4a3188fd107e0dfc05691e91fce196432a90cd30d64a6c2b690dd2c0e4fb40ab9620b0d74c4cc3e927505ea39b41178221023e50f40ce95ab09f213cca3188fd2cc6453c8d8926930d6136c08292f504aa4c84a9e9912b0d764cc024986b2d9e471ab25d10b2c964a4e82f803726424cf2b66c37f05ea136c08284f909e608bc110811f2d9a0dfc17a872f09b6041408f887727aa502cb2f9292ad9b5b3495b80372c964b1c135994f0306061c25d977cad9b40b4b66977eb10339b4989822f0442047ca1e988126260414a3188fd2cc6047c056822f0442625c47888270e5e136c47e82f506fe4d8445993bd0f5e452c87388bb0fa6230ca25857921024ea2c4bc72f28c623f4b31931309b60414736822f0442047ca1e819d2b5613e4279989706fe1cbca3188fd2cc64c4c736811f2b5621dc8e988b3277a4d0cbb995e7256a3e6a8e9ce6d2626047cad5887706fe0bd439784f909e6518c47e966323a64ad441f987d25265a22c4bd10b20be625c45993bd0f5e38748a592b511761f4c461902d264246249925897823e0884885905f06fe0bd426d9897256a61f499091892c95625e17a9896b10323e49c398daa31300dcc995325a8c623f4459837f0e5e047c110910b26260414b3180ad045e4b1c99281812312512c8408df711e1625e6d6811f0442442c8e993ab1b5e625c9ad9881295a00dcc9f55e78cb21954af390ccad13206c9898e6d023e56ac1b7837110ee1cbc1178221287a0674a3188fd2cc602b4b44902927ca3ef4866827524fe64cc01b947d11e1474e08f93d51b5a502c8e99274a62723ec47b946311fa4c4c46488352b1a19bc1108e3722aa58bcaea926928221f2439b98b51b8202041a59361295652948028255219e419c05f905d1d7603b485792772756399ca955067a8c623dc989958d11fa20d471b941120ce62d46e080810cde2324aea915524d20d2ca5594a5200a433c12a9361072a0e2c73688f12c5e1f243e5955f1162047c23f827328a20ecc6d28183030e4df499b84f72b76131cb8e8e489b4b369447b5451ab1a3fd4c5a8c131cda2e2c47b910f16be518c98988fd106a38dca0890671b82020433788c92baa4554934834b2956529480290cf15f6514479f8f392a3e557c63c8ca120423394632935f1a2e2c3c79e9821320a5cd4a27901b245654c4546979d2e265e8460e936526325544a5c923b1fde48249028d0f26ee33a4a938c8118da4e74914537d846a4bfc0b3937c9b4b09ccad4834b1b4a367ca08873704424b1c01b91992e365f6482880ed1d5e021c98b9941242e103481f8fd10c6607d4a4350cf90ee433c8564dc1a8c623f4989883511ee38dc33788c92baa4554934994f0442047c93a8dc12b1a518c47e9313106a23dca0890670e6e2324b1787c90f9619bc8aa88b1115e047c9e38877261a433423c992f10da23c444293c91fba600c98d92d32a6646e26e0cdc12fb636bac5ad58d28c623f4989883511ee38dca088737119258bc3e487cb0cde57548aa9269329e088408f8043072252d4b25807f316a4c34aab8eb72159419ea3188fd11ee19bc98988351192575471b915524d2653cac694112c5e088408f837f20ce1f9c9b092932ab61f2c3e487e10fca1fa4986964b1b82010c0228ec301de36bc828845b08c24eb4b8d93a3200a3c6447883250e220d241a28f1f25fe39cca638eb4aab7518caaf931391f65634a3188f726264ef447e866f2ab63e5c41f884111e25c5c9e499472ac263a48e68eb72b6a) (ReplayFast.packedGroup 6 0x23e447785490dca557475a50cba19623e4477901111e1447e79a955118f2408488f577191ee19bc464977127214a9e4778603254d432e47d84ff31a54a9e47b88ef0aea4a9c865925f2b0a085aa03cb4920654db663c902126d95e562d088f09ddb3bb4bca52398e5e585a7e2c8f9202223ba75aceb50aea3f12bd4d27920293cd68108f34a45b4084916521998da320490c97a91dba49249019238aa5323bc4789421151a29dc5a9907111e54d16c1a93449cef39dca9456dd8e5e202441085a10fee3f44b6e9726ab1716847c64fd18f96627aa08d2032821660647b8105045e1344af6539b823e0a2c02780b327355c9e43b9727330165eecbd8fd0a29b2074a37511f9902447ab16d20f2435383e16f8e0ea06b31e46369259206937e653b8df911dd383e0208e0e9bf323c45468df8b06b29dcc1a88eea4734da491c4e5d816202ccc40500798525cd4b2c90071ece58fc72e942ea06b320481a541199d24b72c40d5693265631647d8ce51fea63126fcd421216d518e8088c14a5bb3e2c796cf2d25b949166149245216d5a2e05880b32d15546e3e0951aa5073194a7c9282ac6723f43e09632a6274c4c47d4e5b9cb650e2989d31328c623f46fc9881106a65d2c40d88128c623f4a0887b5116637e4989822f0442047cb808f972c5a4534ac594072ffa13740529725279e3b6c47888f924b6010c7e48f4d2bda5ad407f905c9e9b23e42318f4d2d3a4abc12c8fa724ea03b40b2505d84da4172a08d8811bf2504439b8e6d262608bc110811f28c623f47578835110e23c4b6097db011202041a598152b0608640cd93df05fa1f24af29361251e136426481b107160e54add91c101824b1abedd8811bf24c4ca318eaf2abe23c441088fd28221cdcb6097db110e20d4110811f204a560cb6f959130fe1f24947910b1b5e4d6c7c793dd04ce096cc929427097612f4c8083a701765d12812d46311fa62046fc94110e6e4c4c757955f11e25b04bed8887106a39b41178221023e501c812821925420bf43e4928f221636bc9ad8f8f04ce5fa4c929921294e640425d84bd074e0b4416981bb320d4a8673693130442047c117821928c623f4a038eaf2abe20d46fc92a12d2a58f401b804f2a9a0b2c16482cd2f6e4802b1ed3130336518c47e98811bf2504439b8eaf11e25b04bed8887106a088408f963d1fbe653c94797b49d5f37e4cba93129bf3088408f946311fa37e441a8eaf0f6a56fc7cb4eafa8c637e447e88350442047c7578081069652d4757946311fa5234ac1981511e152d647c839104ba52d49b09427313656feb6f9406a91b39b49898221023e08bc10c819b291a4094a3198811bf2557c757834b2b7e022491f874109b65a8c01b92c7030e379c4784eafa626518cc408df9247e23f4bed8887106a1d04110811f1d5e23e40218fc9072209748be907f31b65b7c47882fd0f9220846fb8f7d0aae5784ad28ebb2306612cc13884f2ba5636ea3188fd1d5e23e47368fc904ba37e4bed8043072245f483f98db262648fc44388350e82088408f9407235a612cc42884f1bee23c2c90d9212b8a5fa2a46ce6d023e4c4c110902528c623f46fc8887106a62043a0984b291a1114322864b1f6a58dc9f588f123d6583ab1bce6d2626088408f822f04323f7cb1b88f09d5f4c4ca318df9247e23f4bed8887106a1d04110811f24f63abc05495832dbe417447892b72c7a61fc3e587c904e24a3c8858daf26b64f74a5195c90f26574c95895e09d5f518c6fc88fd2fb620d43a08e6d262608bc110811f280e409475780371f2a417cc25991f2c060124759505fa2164d6c7c7905f04d6096c8bd8793310a4cecca14eaf9cda047c9898221204a518c47e94071bf249ec082923f2fb620d43a0822f1d5e09c4ab984451fae442c6d798852946213cbf58793323937e6c408221023e518c47e8df90f6a5b7ca03943311e137e6c40946311fa37e447c825d072262cc41f88412efe02041a594272c6e23c2bbfd31331664ad4c3e8df911f20e44021825d2d3a3f2426d822f023e5dfc7598dbf21e562ce6fc88f907220974989822f28c623f4c598089010244848ed58b39bf223e41c8804304ba5a745a48e6d262649ec91f91831a2e3f24a3188fd3166636c60a84db18ca3fd40828cf531021d046148ca1045e2e2cb20907f244a406c7748741044223f43e0951b1036524cb6f96450fa63acc7d787869dd32c3c7748fbf256e36ccc2a93412b723cf4672980b1ce93efe47c8fc92626136c3a0811f1f7e5dfa6fcd313247e136c93d98810e82518c47e8df901120d2c7db91e32d463adc77d96c111e13ede1a58e6d04424c4c11795bf011248fc26d927b020a62043a0811f28c63edcc41946304424c4c1179881020a136c7db834b2b7e022491f927b0e82047c47e887727aa502c77e814f1fe6365c6d993d311e251bcb6093df231a0bf43e491d1261a0ecc95e8e452e6e52c2c41d6a3015200dc81292c7030e379c4784df9a62648fc26d927b0442047c6fc92b530fa49d4c41988128c623f48ce88f0b107442c963905f006e620a6fcd0ff28c662049068e6d2626136c6328ff5020a33d43a08c29194208bc110811f26be2e2c6fc931309b604143a08221023e518c40d94932ef63c2c3e9803722164b1c82f927d24ea096c135965f22f64d0494a4df99bf2)) (q (ReplayFast.packedGroup 6 0x23cc865970311f606740cd96d2ae0751c46328b8b14ee483479f8afb28ba608447788f128422a34b2e924322025cd4bcd88f921fe30a4609921b1e72489480d88f326be2c3c795974718da23dc5af97032f8231e4640902118ca4924901931924564db476e8ce519d23e2c47d8eb52d7b23dc47e88c928e2221c41a88f90e5e23d486593ff11de2084b5e8e7d313e3f44c97878f27fa1f2474187809e7f23bc47c88091e7e23bc47888fb11f223f447a93af0ada5b5c478947111de478447c887711fa23d4b8991bd0c8a5b628d0c58123413cfe47c902118f251c46328b8b241a23cc5879457304255d4b9a979b263243fc6148c1316be23d447b910f1e7e3ce4912901b2456393c67a88fb19ca48c45a48b532f425d1c636936d190259f475a920324925f04a039240aa6b0be40d48ef52a6a09b493f547191de51c447d99091ed623c2a38d4712196081cbaa88ef21964fc4a38894b040207d447c96af32f54fc647788f111f2404447888ef0b4223cc9af8c6514ee483458794573042486c6098b8b1e7223bc4789421151a60d492191012e6a513c80d88f52f424d949168c1d11ee443c5af94712196252c47e93f11a2e23e45a49345248248a46368f3511f640eca5c8c7926da1b948108c811dba2bec85b9249240633948df54b991f223d44788b8b241a23cc5879457304223bcc1a924322025cd46098c652f424d9460e88f7221e2d7c5a49345248248a46368f3524363ce4a27901b245a51c4865894b11fa4fc4a25820103ea345c9ff873711f640ec1b08ff526da3b7467294b924763fbc90492051a1e59f467a847f21624fccad4883531aa50c445792cb27f151c6a3888ef11f223d44798ee71f1a432c39b8809033e23dc47894e71dda3964a7385ad1dda394ccb45471a8e24f9c47d547191e251c447c903b11dd51c6a38990911f551c6a3888f111e6047c8658fc504e611fc24f849705f2069c97e93cd2ff20d1c47d957b2f263bd4aa29082a8e3432ca3888fb274a5d52a38c8ef11f2202447b947111fa23d447787c129ce3bec2d59412a8e32e2c479920d161e515cc1095752e6a304c63288f511e260d492197a1183a51c490d8f39289e406c63c9021245623dc8878b5f19ca23ec47e93f11a2e23e4aae97711fea33d481a978924822d24a03555d98ca2e2c609920d11e62c3ca2b982124363ce4aba9735289e406c63c90212456339447a88f1306a490cbd093651e5a48c460e88f7221e2d7c9af88fb27e2345c5a49407248255749148afb18da37e49b68c812492480c6748ff525b94e969d293a0aaf70c14abd53f1a7e223bc478901111f13cb663c902126314fc69f888faa743251c9d0933ca80f2c3c9a288f2a69b4d7c9a650cb91f223bc865940711ea3e3477388f29f1b3fec47e5113a82e5e848898f2aa80f23d486588fd280e23e44778f8d11de168447856af91fa40ec4784efb91fa3becb57540791e223eca038f2d219623f454688f911de1684c32902118ca63cc8088e13284243fc6148c791716304c53b920d11e62c3c9af9071306a3cec5a498212272602c60e9747244a5cd4a388e7724b231b480d922d19024db47fa8edd30c2504647e8d1730962bec67291f32f824924a08540791f663cc8658f2d2e272a347fa8cf511f223f447785a130ca408463290111c26508487f8c2918f22e2c6098a77241a23cc587935f30c241c4c1a8f3b1692345cb6e98212e26501c60e97472272602c57d950328e239dc92c8c6d244a47cc854922d19024db491b4f2d9e5a5d5647c88ef202223c2796d8f311e608bc08f997a9f4731b4918936d1f45656e9b6995ab1e723e4c7988f32196047c796975511e223f447b872d0cde23bc2d098471fca5dc441092a7110e4ab2baac8f311f633d49af88f931e643fc5c58c1316be483447b910f1e7e3ce4587945730426414b9a944f185259648548c7911de432c47e88f1306a5c4cbd08f6b1692339460e97472f2231949a2925918da4084920923119024db4be0967d2492480c75a4f2d91f2432cc798f2d11fa48e443788f12d7b221c47e883511ee2324477944b0e5a19bc40485a1308e56a4b5e97551de6262491e93b90a8246f2796d0cb11e64d7cc798b8b241a2c3ca2b88fb19ea3fd4b7ac8fd1a2e23e487f8c1316be483447b910f1e7e3ce4c1099052e6a513c6149659215231e447788f1306a3dacb6e924318ca2becbd090212f365c0cba3979126325f04636924924965bd49018f2caabb23e447785a1308e202439b955cb1e723e447d98f311e223bc9f89010b1e723e447788f1219623f4b6e90cb11fa23e4477944b0e6e345c5c58a77241a23cc587945730426414b9a935f306a5c4cbd08c1316be23dc8878f3f1e72513c60e947131e65e4447885a1308e5084546866f18f2202447d8afb23e248a492c987918ca40846368c8126da3b749c893f3106a2324ad48ce5115e4b2cb1793b70f921f2c9dc85411d6218cc9fe901f297248ec7f79209240a343c9bb8ce9240649245a49782a72340846328afb1a2e23dc8878b5f18f22e2c6098cf51fea48d491d8fef241248146879759240649245a49782b0f33dac47e5113a2264a14c3c4eb599ea3fd491a98c49e5b5d6476e8f2c9e773cecb898b8b1e02501e9af9406ad4308bcb5051a18aea180c8d0597b91e6041426d997aaabb) (q (ReplayFast.packedGroup 6 0x60d4a10924322025cd4a278cf518ca406cca48d1732fa652468b920d11e62c3ca2b982124362e2caba8c151e7260d492191012e6a513c632901b19ca23ec5a4911324c623f47cb88fb11de23c4aba96d70ada23f475c837b27ea23dc70992813101444e57d91131852656acbecca126924d94a8e87cb2dae2bec9af8f2ab293498c47e8f9711f623bc41f88f11082423495a88f33292217c42b886132fa4cbca8e8821112e3ed42ab8e51311a3c943c082750b9a172474a94b3222e23da7cbcf9719ea55d460a8b8b14ee48344798b0f28ae6084546983511de23c4a10924322025cd463290cb15f64d7c79593651e5a408463c921b1e72513c80d922b28163284aa88edd11f63fd491a8c1d19ca65f4b3e8b4918526314ba79378b2fb33d47fa902118f248344798b0f28ae608490d8b8b2aea305479c983524864404b9a944f18ca406c9158ca119ca54c491a997d2f424d9460e8f2d2aa259f4c6295251692501a865cb8b2aea502c47d8ff5194248344798b0f28ae608490d8c151e7260d492191012e6a513c632901b19ea4d7c86588f326be2e2caba940b11f63fd447788f10b4232848108c79241a2c3ca2b98212436305479c983524864404b9a944f18ca406c9158cf511fa498c23983b326fe3394a988b49246a40cc7809365183a3cb4aa8967d318a5494a0391e12a3a30a47da8c31292a3e4cb948b610c5a50ba865cd1719ca4d245a490cb26c9502e479811f24c6408463c8a77241a23cc58794573042486c5c59575182a3ce4546983511de23c4a10924322025cd4a278c65203648ac67a940b15f659749af8f2b26ca307479690c12a2a31b49b68edd11f63fd4ca492351a2e48ec7f79209240a343c672967ca2273fd48108c7914ee48344798b0f28ae608490d8f39151a60d447788f12842490c8809735289e406c9158cf504e60e848899365183a3cb4a038fa2a817498c1bd902118f248344798b0f28ae608490d8b8b2aea305479c983524864404b9a944f18ca406c9158cf526be23ec7fa99491a2e33945a490331e024d9460e8f2d246248d491d8fef24124814687967d26da31b43a095b92682501c614949516be502c709814f24e5501e4799263222265d4b9488f716be43048879407248155d6aba90ff18522e2c90688f3161e515cc1088ef26be2d245a9980b22725cd491290a911de5b7480888f0a1532bec8fe90331e025e94854995b202223c2cadcb8b241a23cc58794573042498c5a4980b2e6a4d7c57d91fd16a640cc78097a511f63fd46728cf53292345c92cd02118f248ac47e88ef11e2597460f96ef24b248c491a8f6b24763194636995aadbb23cc93188fb329223bc47e96dd11e155d6aba88f324c623bc47d9949202223c2abacb8b11e648345879457304223eccba95752e6a23dc887998319ca2d245a997a12b0e23cc9af9021171629dc9068b0f28ae6084cba95752e6a2d7c7fa8d1724c6444463c8cf511fa23bc47894211ed65b746328afb20364d349159241183e61ec7969231246a48ec7f79209240a343cb3e936d18da5ca454695cea19740cc7805263a4c6432c4a58e56a4c723ec93193e69cf316b473c87bf2c91498e47c926326323fec4774e5791de498c98c88f91ff623f2931d31911ea3b9c479531991f6642447c931911de40ec478534d91e62c3c9a65319a1964c64931894b27ce23ea9a8c8fb19ca3fd49a8526391f2432c98c88f5033e23dc9318e57106a38dc63c8d1728e248e443b8afb20422e2c9068b49241e6414b9a90ff1852304cb168f39244a596485495ad2f22339460e974724b248c46328c6d19024db447a90cb2632067c47b88351c6e319467288fb221e2d7c5a48b8b11f251c487f8c29182629dc47788f1151a50844798b0f26be57349b48ce91f16523c97c4e57a4c651c447c872d11de202498c8e572196067c47b88c911ea4ffc4789771313e16844108fd111324ba444392ad1cbe15d484293fca4c7498c47788f90e5e542c478526398ca31e4810926319ea23e4a3890ff18522e2c6098a77241a432c98c8b492c5a3ce491288f5033e483cc8297352cb242a4915979b1a2e23dc8878b5f11de23c45469529284223ccb6e97a1161e4d7c57d97471bf24862931c8f121964c640d481a711f223bc80892631296127c47993b308a623ea98cd31911e223e447e903b11dd4c6698c88f90e5e23bc47e950b11e14c6647888ef11f231e4810947118ca2e2c53b920d1692483c4798b0f28ae602cb9a979b263223f479f96f51fae2bec8fe8b5326be55acba38c6d26da3204a108c7911f243fc6148b8b18264834b168f39244a406c915920f11e62c3ca2b980b2e6a5e6c98c8ce524624d7c47d8ff5151a5042b7ad4712dea23d447d971311e15bd6b7a96bd11e15bd679f947111ea33d4479935f241a2c3ca2b8b8b11f63fd4b7a4f3f91f223bc79f8fe511e13cfe47e88ef1e7e3dac4784f3f91f223bc79f901111e13cfe79f88fd11f223bc81d88f0acbb23cc9af8b0f11de23c4a108a8d15f62e2c53b8b4923e53cfe8108c7928e231945c58a77241a3cfc57d945d304223bc4789421151a597492191012e6a5e6c98c88f921fe30a4609921b1e72489480d922b11e64d7c5878f2b2e8e31b49b68edd19022d248f997c12492480c47d8ce519d23e2c9c4948f24163d0490492051a2e) (ReplayFast.packedGroup 6 0x23dc47d92b52c2a12e408f82f9033e1cdc11788f111de3fa42d0950b307250f2c9dd5813276406430591a2b0735604c1c5677acee5172b7fd6ff05f213fc917926f2a8959de47b96330e82221cb3b95b8a8bb30544798b8b2c6648344778afb26be5174bde973527fe3284bca965911fa20d4b808c651e6e554479693651c7a2c3c8fe4f3795f651745c588f326be2c3c8fe8e3d241a3cdc60a97bd2e6a513c47796592f2a4ffcb1988fd106a5c045b0902118f23194be68ca126624d7c60a8a7711de23c454694212f0e622c47d92271902549c6729588acb3498cb2c88f311ee582411798c905f2047c23f981928765e34c6c82d320f559669ff8ca11716483457d945d2f7a5cd4479935f182a30a4b2c936727fe43529b3cb0f23fa4d9caa88b492d954d9e6148b8b14ee483457d945d2f7a5cd4b2c902118f23cdca2788f326be23f458791fd1c7a4d9cb378ca126622d8447788f1151a50847b5978718ca489c640952711f63394ac450d5a1aa642447d50d591e658cc41a8741110e21ac9d5926311de23c42d0992b1ed65474450889911f6521617c811f24c63c1cba498e724fa4a6ca42815321a94ffe479926311f65cfc9ff5589ab12523c7fa923a9c870ed480a590386f6640ab3bc8fb256b4ad441a88fd033e59dac81d25b32055b8e0cf926311de3eb4b7194e52e560c1c7218fa724b664cab80c8fd2e02532ab7fc3c3061e5bfab3fc7af116658cc41a88c72cfe23dc117811f24c63f5447d8e5d11ed48ee91d96b7267158ceb199835078e3e64c98578d88f608c4bc65501851623dc97780b12a8a540408194472d3e50f4af6815502a65fbac1acf9911ee58ccc1a819f11f60ed4b3b583591e63e6447788f128422a3453b8b0f306a23d4b268b61315223dc082963309a2483483898212872486c67a926331a6126424e849b20f231e47739135171630a4a7c84ff045e660427a84ef10423dac650961918ca4084be688fb19ca3fd497a987d1e0e54c491a9381068a3c0483e900931d941e6b1998d311de13fca8d58d39f3223dcb19819f31a623ea7ccd6331f3213f493188f311f655c483c91149f3358cc17c84cf11e63e6447d83b51d263662c76d02118f2168465098ed28de319460a94632cf962a683898a89b3323bc4788d99245658cc93190112c323dacbb1567da6ce3cb4b839551190259f4a9396b726a6481c685970d1fdd366647996331b3211cc93183c73279366693196331f3213fc6cc88f2a203539427f922f01664452915d90911f53666a728d991fc15ade68796b6ae1b345cb86523b9a2e48ea903cd17240d59beb37922aa82f505c8805839b072498abd4d7a911f95936838964cad1724bcb45573fae7e23e2b95c19b2e553e66b1988fb0972498c12e83b51f3223d49da88ef2a360dec18088f10b16209c465866f08c64354a40904f15f61b9489d8f072e923d9494d8ebf229e46c41a68899263a4c02827d2632c6623ec1da904f11e64d7c53b920d151a23bc478942120e260845878f452486440447a910f1f324ed45a48f971e12486ca7c951b271e2d7c9a28ed7318630a4bd2924111de546cb1988f1076a0c0427f8fff24c6167cc5f9593277e047c8768ebd1cd6364c2679516a4832e2c92096ef244248b47fa8ce506f60c0427f8d1719ea49146378f35246248d47b5958b18ca377c60a924b2c8247fc90197a32eb24d429dac8f5221e3e6453b920d151a23bc478942120e260845878f45248644044798d171852486cb198cf524c63b9c2678b8b2e6a53e49da8ca1202258647b582f9182a3194b2c901b11f633947fa97cb1e0e377c1a69381234255bc7b3911f18da5ca46188c1d2c7e2d2481953b591de23c47cc88f32c66498c27f830b11f60ed4ab4837b0972445409a80b3052e4ed49828f6b31a2377c7374f97a0e22c3c7a292431f2e23caa7cd21d29f13e66c8488fa9f2f4d7c8195203a3fe40849015633ac6623d2b9fc2972e7d58ceb198f9711fa1ebc7cc88ef11e23ffcb64563391fa23bc7cb96332a3564ce9409932ac6723d447788f12c6623dc47e8f9724c623cc47d927b270e4ffcac5973ea7ff55a447b822f27fd58ce47892631f2e23f433788fb04ba23cc4778fff05ea0decb1993c51df640ec95a92691c2a6344999985908c636e482553ffa7fe62029c3c8f7045e4e1cc5e942aa0e341c4479504f91f6118c8275463a8c64d929ffd33d31793e5e7cb88f31dce23d27cbcf9711e9630e61498c29f2f23f447788f11ed623f47cb866f16c24ffc479920d161e515cc1a924316d2608490d8b8b2aea305479c8e5b2e6a513c47b8cf524c6319480d95d11a2e23ec6728ff532ea4d24aba8c15171623cc9068b0f28ae23f47cb866f1cb65cd447b926327fe574447d99751852596433e867b20c63fd46728d17204231e4c10921b1e72513c632901b24562d84c1a88ef11e2490c5b484db045e041485a808b2bda5a8467a8ca11c260bd4ab48b4928824d147a38c1d24b257bcb6b94eb206a56e495b892f06d24d049da983d2be14d269a49283200e4a1478055d191ee136c479822f020a42d404595ed08e604dcae897f7252e0f2caab8db11c363d8c6d5960d085e530a7cbc8f111fa23bc7b588fd1f2e23ec7fa88ef107e23c4420908d19ca29dc90688f3161e515cc10921b171655d460a8f39151a)))) (q (q (ReplayFast.packedGroup 5 0xc1c17e8f4f1f4e5a348db9280b097612c47d92ef2c66557c17c88f1103a23bc2d092630e821c84c9595091e0e0d34b2887c13211612eb1992ef11e256a447785a1309623f441a866f119263d447d984522a25754ae988b10f92398437290ad219a14fc88e8ef32b353986c2588fd2c664bbc41a9845116219bc46488fb2ba657548a88e6119ca23bc47895a90b422e2c93188f3161e51dc888873710124b2c77993b9110e4062888d263222231948108c7911de23c4a108a8d14ee4834838982115f6505cb9a921b243a4d7c79595872f9a047c2d08c1526ca3cb491898d119425544ac4952719025c1cc458b4923e551de9779633309623f473088ef11e223ec931846311e6047c41a9845116219bc46495d304ba5754ad485a1110e1d04410992b213651dc192929b31ce56048d8948121b5566eacd93b8b1a3498c231825d06f60a2cc6887e1222a5d5ac25c8f1309623ec93184630972097417c88ef0b424bbcb199101076a6424a4187411cc220847ae87ef24b65d8ac25c8f111e6612c47d990910421d04b19888705f24bbcad488ef0b42498c7308fcd0cde55fcb0c97491e0e5474b0b880d2d1e4a6c93e88992756426cb61584b91e223ccc25990911f5612e931837b2c664bbc47788351cc2612c3379615275623eca428899313e5cfcab45115ab02639aab4c4ff2ad24452977c8ef11e24bbcb3b903b11ee58ccaaf88f3229a047c0cf84ff20465a2c47d52ef91f6498c23196772c66557c25c825d25de13fc87688f711e25b8c47795630b422074b19955f24c61f0424d84992b2a52ec3a6981ea5df58cc47b88f3045e59dcaaf819f25de5064876926324f223dc0cf822f08fe1344082998129ca4054b0283cf2f52385cc28803b0302052cbf75279ac6643b4b3b955f11ee23cc117926311de546c9cd80b124f143b6b1996770e8257a4c0390ed2abe23cc72184f52259390e47b96772c66557c0cf88fb1c86498c23196772c66557c25c88f711e6047c81188ef0f82546cb3f97f506e65a04c96512d91ee08bc08f912d24c658240cf9633020a6604853902930aa41fc93a83f92f7549e627f88f7033e1344a7292792a0159deb1988ef2cee1cdc95a88fd106a512c9658f7d2e4e5e54b1794d3206223c27bec8f111e623dc7be88fb023e59dc95a88fd2c6620d411798c909b623bc40487372fda5e5493184632d06384ca378feb30665c3cc7295db00824574c9d4e1386f6384c70797109efb59dc39b92b52c6623f441a88ef28964b2c9318887203258543af88f111fa23bc40496330b422084c4f93b91efa1f242f385572bc23e1c77952b591e659dc47d99092c66) (ReplayFast.packedGroup 4 0x498c47d825d309623bc21f992b303d4bfe97f820eac5f23c4bc788fd2c6620d4479978f2c6623f4b9588c911ea58bc3e488ef31ea20842d0950b24c623ec12e866f22aa49a4aea984b0246115c443874123c264acad49475064a4a6cc73958121355caec25972b11de55c47f288f0aae3612cb9584f109ee23ec47988f7045e612c09192632ae2502426d81052c0649d404495ed283a4cf40ec95bb2b1d5cae47d88f711e608bcc25812d24c65024b01972b300a041493a819d21e1542ebc788f511e223f4459963311de1ed4a8590690e861cf4af0578f899e612c93188fb2f1e0a641498ef520ad5e3ec2588f309fa5e3c47d51e1ac6623bc8f09538b097612c47a55bb871256eac25d84b1e0e3eb43a088fb2c66557c9318463300e097425c96932fae193432788f129d223bc47986692c66557c2d692633196376c7a7939b051654d48db96feafaf23bcc258fad0db25f5c478580791f6498c231984b1e0e3eb43a088ef11e658ccaaf85ad300e57a440d82f9242663ecb3c8e79076a097425c9903270a3d92c65d8cb2d913eb647b8f071f5a23dc47d9633271e557a7d6c8fb1e0e23bca8d96332abe0be40cf8fac9e0f612c77388f2a36f23c4199881d236e3c1a84dc8b12c6619bc931909b2362520486d4f4f903a23bc2d092630602)) (q (ReplayFast.packedGroup 2 0x5d6aa88d2632a22612abc7c8f511e65e3c47e9263309658bc1469633106a5cac33788c92a1623ecaea95d3308a115c47788f10b423b9c7f2981e9dcf498c41088ef0b425e3c47e88fb1dce612cab6825d025a0a3422b967321a20f043a0992b1fc23d74c119475064a45846e78dd1068a0d2416e92feb03f) (q (ReplayFast.packedGroup 1 0x5e3c98988f2af1f5e3cc25963311ea498c27e955ea4c758cc93188f52abe5e3a931d78f24c6612c47d83bd11e604dc4779511052a0a64149951b1dea) (ReplayFast.packedGroup 0 0x11ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800800000004000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800800000004000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800800000004000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 207, 219, 228, 235, 250] 0x40008100800800000004000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
