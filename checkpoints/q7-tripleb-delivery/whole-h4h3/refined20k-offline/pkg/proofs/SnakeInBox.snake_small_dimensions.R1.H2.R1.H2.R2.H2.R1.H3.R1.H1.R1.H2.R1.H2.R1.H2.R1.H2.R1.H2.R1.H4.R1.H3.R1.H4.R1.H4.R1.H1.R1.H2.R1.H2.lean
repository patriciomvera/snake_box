import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x155ea4290)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c22844e899) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1726dd2a0)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a839) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3346288d)) (.fork (leaf 0xe618c29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1568fc)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 47 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 55 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15d6b3564)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c658c3)) (.fork (leaf 0x10616f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1538f6)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d21a433865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2744d895) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2ac5388f) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca592)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc33857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x159eac556)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6985b)) (.fork (leaf 0x12223c46889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15629c51883) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3584)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea19431825) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d439855) (leaf 0xce595242))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2b3)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be3646b857)) (.fork (leaf 0x19224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 48 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1606b9296)) (leaf 0x1822e45b899)) (.fork (leaf 0xce19431843) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x181efc2a8)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12789e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x16ced229c)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43282d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744888d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6a054)) (.fork (leaf 0x1ea2d452895) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x157ea8290)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xc217c2b81f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x151872)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1646c1580)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe61ac31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121812))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1578fe)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2844f897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822c4578ad) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 47 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 51 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1722dc5a899)) (.fork (leaf 0x10218428821) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13625c49883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d452825) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x154878)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a433849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1de2bc5582f) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e8ec)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc33857) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xda1ac3282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5602c)) (.fork (leaf 0x1722d452895) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14a864)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x179eec2a4)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433865) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622bc5388f) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x167ec829a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1a432825) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1ea1d432855) (leaf 0x122894))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2bb)) (leaf 0x19e324638c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4b857)) (.fork (leaf 0x11e23445883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e470881)) (.fork (leaf 0x1822c457831) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619431823) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61dc39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x184f02602)) (leaf 0x1a631461883)) (.fork (leaf 0xf21a432849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043e861) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x16fed829e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0x124898))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c22844f899) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 60 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x156ea6290)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xc217c2d81f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844e891) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1736df2a0)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12581a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14c8e8)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x188f0a2ac)) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61b435863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 47 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15e6b5294)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f859) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17def42a6)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5582f) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1696cb594)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15aeae292)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4586)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2b7)) (leaf 0x1aa33462845)) (.fork (leaf 0xd618c2582b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b235c63857)) (.fork (leaf 0x19226444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(start h 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x160eba572)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1558fa)) (leaf 0x18e31461883)) (.fork (leaf 0xe21a432829) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744681d) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16eed629e)) (leaf 0x1822f45689d)) (.fork (leaf 0xd219c23827) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14227c4e821) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x73066)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1596ab292)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2582)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4c897) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x18c7112ae)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4781f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b866)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a626c49883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x180efa2a8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e635469893)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762bc558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5b036)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 59 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15ceb2294)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a224446889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17aeee2a4)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1686c9590)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3446784f)) (.fork (leaf 0xf21dc39857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2bf)) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15623445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x20238460881)) (.fork (leaf 0x1622bc48831) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(prev h 52 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0xe619431823) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744c895) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61ec39863) (leaf 0x120890))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c4748b1)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x185703604)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3646a895)) (.fork (leaf 0x20220438861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x150870)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x106a0b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f891) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x15e2444788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1566a5290)) (leaf 0x17e2e45b897)) (.fork (leaf 0xc217c2d857) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x172ede2a0)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xde19c23827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14c868)) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a815) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1622a453889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1887092ac)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 47 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15deb4294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f85d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a22c448889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d636c6588b)) (.fork (leaf 0x10a16f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17d6f32a6)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c53867)) (.fork (leaf 0x13a26c4681d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1696cb29a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 49 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15a6ad292)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc558a7) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x165ec4298)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc32855) (leaf 0xced96242))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x2b5)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 48 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(start h 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x160eba296)) (leaf 0x1822e45b839)) (.fork (leaf 0xce19431823) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15587a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc4782f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14f8ee)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023846e8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0xe21b42682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x72064)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1498e2)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2781f) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e3346588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e821) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1766e55c8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x164ec2298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21d439865) (leaf 0x121892))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722a452889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x18bf102ae)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f88f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc56891) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(prev h 56 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x15eeb656a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625c49883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1548f8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xf21a433829) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744681d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16b6cf29c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x5a034)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 53 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14a8e4)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d636c678cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1686c929a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf21dc39867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2bd)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0x13623445883) (leaf 0x129822))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c457891) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 52 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31833) (leaf 0x120810))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1857032aa)) (leaf 0x1a631c61883)) (.fork (leaf 0xf21a432829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043c841) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1706d929e)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1576a7290)) (leaf 0x1722dc53897)) (.fork (leaf 0xc217c2b84f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x173ee02a0)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da39452865)) (.fork (leaf 0x1762744d81b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1646c1298)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2644b893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15787e)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1622bc568a9) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 47 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 51 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15e6b5568)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12e25449883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da334658c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc4581300))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e6f52a6)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2844e895) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14e86c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x123816))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2444688b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x4f01e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15b6af292)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x14d86a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432845) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432855) (leaf 0x122814))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2b9)) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4d81f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0x1922a444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(start h 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1616bb296)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x184f022aa)) (leaf 0x19631461883)) (.fork (leaf 0x1d21c434865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x16f6d729e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1a433847) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x17627c4e89b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0x124818))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1822844f899) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744680d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x159eac292)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfe17c2d857) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1656c3298)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x103163) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722c454889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18ff1862e)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56831) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14b8e6)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1816fb2a8)) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d21a433849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12781e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x16c6d129c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1a433847) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744888d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5d03a)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16228448889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x153876)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2fc588af) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x168eca29a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d432825) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x63e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63857)) (.fork (leaf 0x15623c45883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x5)) (.fork (leaf 0x1e22c457831) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(finish h)⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1626bd296)) (leaf 0x1822e45a839)) (.fork (leaf 0xe61ac33863) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15687c)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x20220430841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1508f0)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1822844e899) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9822dac42f0a9116c65298a5d180116a64f585a88b5b0ba44e385a993de0d222cac2ff0669020e04187f48b1b1cdc3894589823e048419f4583933a268419d458186fe0df419a457f97da08a4620822485d32fc44e182e9138d15ce1ba8373066915c61a08347067d15b686790de88bf117c780455b88be3bfa2a7c45f1df9150622f8efa8a77117c77c43918722384a297c3911c2114961c88e0e8a370e4470645178722382a1e0c3c11c0914561e08e028a1b0f047004503878237fa280c3c11bf90f1e1e38de689b30f1c6f244d5878e378a266c3c71bc1131e1e38dde8963040c6eb44af87e63602256c3f31afd12ae1f98d7c89530fcc6bd44a78792357a251c3d11a9d12561e88d4c89270f4c6a0440f87a634fa1e1cd31081e0f0c6914491881e347a16ecbe305b905ae5f1816a81132f7c044405b97c6016a247ca2119962892246cb6b0c821ffa245cb8d11da2aa2241cbe7013e11fe20d811088fb0dec19a44798f8e1c7c3c64475822a2f9a237cf1311de3c5222fcef500023bda22bcde90e4e37aa221c825104e20a44158349132e2664600402797ce0444013811688532eec576442797d21e34641878a87b32c9455943cf9aae35641e6c64317d50f1e6ed83511bb90f066fc8dfb0e7d0e8e6f48c3b1bd5065e70a8e17032e1d7c5f443919c0e0d5c70440db8d0e036c5f743879b8e371461a8d9a8207040c6e08db082071094081837187e6360c1f48d7507b235941e88d5507460e441e083c7079a0e1c1b890dd21b633921b8c37119e50e1e1c38d00879b0f3468543c7878e34621e0c3c11a510e461c88d3887470f3c6a3410387e60fa41e483d107a6365c6cc8d851b0e36046b88d731ace35846a78d41020606161e183a31a42348c68e8d11030a343a081cd311a56040c5f3442587e60fa41e48dab1b5a366c20b8d931b0235cc211cd5f1aae307c6ac44179b3636146168d86881f103c686834b1a1d103e1d18d1087e735dc1aa8d7887d30f241ec8d6287930fa41f983c907860e8c6998d351a5a34846918d1d1a22060c68743f387a6350a1f4c3d11aa10f661ec83d3079e35121ecc3d11aa50f4e69d83531a790f466a4834f1a950f3e1c883c91a6d0e461e083911a4d0f061e383c11a2d0f1e1e683c71a110f361e683cf21b6436467143cf86e233c21e6c38719fd0f261c883c31a490e461e083911a290f061e383c11a0d0f1e1e383c921b2435c67043c986e233ba1e3c38719f90f0e1c883a31a250e461e083911a090f061e083c321ae435466f43c386e233b21e0c38719f50e8e1c88d0307460f0486990d119b50f061b88ce887470e1c67b439187220e8c86a90d319b90e8e1b88cea872333e41c3cbe319e90dc65ef8ce686db0024640800a86c3002463f800a86bf002463e800a86bb002463d800a86b70024639800a86b3002462b800a800b0014608800686af0014607800686ab0014606800686a70014605800680030004604800286a300046038002869f0004602800286970004601800286932f945f08bfc867f2f8c5ef8bfa86772f845f28bf8866b2f7c5f18bf68667002c5ee80088663002c5ed8008865b002c5ec80088657002c5eb80088653002c5ea8008864f2f44005431d9792002a18dcba300150c5e5ce800a862b2ce400542f194ea002a177ca7100150bb647f800685d723f400342e991f6001a173c8f9000d0b9647b800685c723d400342db9176000a166c8b900050b1e45b8002857f22d400142bb9162002a156c8af00150aae456800a855322ac00542a78ea6001a151c751000d0a863a68006853f1d2c003427b8e92001a12ac747000d09063a18006847719bc00342358cda001a118c66b000d08b63348006843b199c003421b8cca001a10cc663000d085e33080068423197c003420d8cba001a105c62b0005081e311800683e7188400341ef8c3e001a0f4c61d000d075630d800683a7186400341d18c2e001a0e6c615000d072e3098006834b1844003419d8bc2000a0c2c5db0005060e2ec80028303001c2eb800482ff001c2ea800482fb001c2e9800482f7001c2e8800482f3001c2e7800482ef001c2e6800482eb000c2e5800082e7000c2e4800082e3000c2e3800082d3000c2e2800082bf000c2e1800082b3000c2e08000829f00242df800a829300242da800a828b160c00441438a4a00220a0c427001104fe1778004827b0bb4002413b85d2001209cc2e70009043e1728004821b0ab4000410985560002083c2a7000103ae151800881d30a8400440e1853e0022069c183000902de0c08004816b05fc00240b382fa0012058c17b000902be0bc8004815b05dc00240ab82ea0012054c1730009029e0b88004814b0514000409182820002047c13f000101f609d800080f302dc0024077816a001203ac0b3000901ce058800480e302bc002406f815a0012036c0ab000901ae054800480d3029c0024067814a0012032c0770001018e03a800080c301c4000405f80de0002023c06d000901160348004805b019c002402b80ca0012014c0630009009e0308004804b017c002402380520002010c0270001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a7c4168ea0945b24941858a2094371f740fa8349141b001419f4a099db60a5c76c4a059d5a3abc74f8ea11d26314c7454a019eca261c7b349f5902e2fb24f9c2c317e120165f58b57100a1fe2458c5bf11620d224f7c0d90b3e09b24f6cb6516c230024f5cbf316d62dbc5f882c308c527a6596886315d927964f689e9180127865f982c30aa6118a4edc513031a13724ecc7630ed60cea14bc89917de0a5c5f349d797de09cc3ca49d3840a080c19a49d18e761ee23bec77b0efa0cea4e7cbf3086a139c23149c18696178a4ccc7770ede0cea4bcc909160625424b7cbeb0ffa329c3fc496197d62da438e87f491f32fb4399882710351dfe4d389a30675046e5f384751846046a258c3bb076e2ffa081c96112c60e441e084a31bee0f1c47c84b102060f241f483f31bae376420b877f0d3b361c6e3869d1ab11dfe6af8d730efe36146e28d6701fa2f9a3bfcd811ade35fc6ca8da71b6236f2258c77f1b1e12c44b6c3871b4523e6258838711f2369c6df81031bb1258e0cb8e2092c338d471989610747388c1d18e2492c3128c4aecdf30a2a14bc4acc1971c3d128e26c895d12b236fc25188f91b5125766ea895b92b236e46d84959894636946d18417127b124c6c544a389261dfc6c84493895624f41e1c9590946124c49b83c292b30f3c6ae493d91ae35b249bcd2b0c1e34b249acee706b23ba248fcf21000a3c8a48ccf2f124a3cc2481cbe71fe2107c7f748ffa0ce2c3483446ab8d56425c43590948d571aac5f948fda17e0d8486048fba18e0db486448f98efe365425788d711ef0fa46b8477f895a1dfc253c3cf094d1dfe46b8d6e832f38540cb8bef0efe385a47ac21f17d923c65f58b6911d31c943fa48db97da1cec447881e91b3187c5a848d79ace02846b448c59b8a371c38488c38e060d22310cbed0e76223c3104323922628f42f5894886432fc41918321073d22f61aa833e91772da45ac48b985a20c2415748b78bde1e3a45ac7310f7d22c64668950915f20a441385be915b1fec5f548ab959a2aca454d043096e4112450c9ad0c6e18ba44dc9c117e11fce3f98bea90933a7c750884917d5221e5f68225043e02ac0b5447d86ee11f2114c22917d922065778cb515ed21ee5c68b5090e30ea409c83ae90df2fa40ca84ef03791e263c48be890d72de45f544eb89c213ac5ff426197de07e40d385a305160982432c165043d218e48c891f067521765f984e9086e118a429c49d093e0cfa425c0c501920cd241cc44b08920cd241bcbf1138e32f44e4483384c609b462a885e9043270c5f848158aa610d42a4481195162fca407c7050e0e3002406cabd15722adc55d83490dfe1c046004809a0862afc822480782a21912400cbf3093e054423447e797de0a443f2c1890ba51f8e52a8a6118011c36385870d18011f863f187e11801187e4dd861e8fbf243419d47d793721f5a3edd09f0af642823ebc90d14411f0e33f89bb14411aae84a90970d562db45f847b5906e3002337cb250cdd1ea648789488f3b393c732411982322f9a3cccbef0eb221723cbc9cb17e118c633f89bb144d189e31886268db728f436d479584c62fba3c9c4bd17fd1e165568cc115611e0e5f3829102351e0639b8aa88ed341f41ae907e8eab313c131475397ce0a2c08d475197de0a24335474f9f6a0efc7db474da08641145668acf06911d2e08d8be68e930d2446689ca8e8f228423a4745885e2fca3a1cb811716197a37cc92d12f904565f38c21022900c60188be916161be23a0c75d15e502860508be68e7b3e247cf470f9ffa0d6c7ff46f980622fa4483875d17761bde5968af88daf429436b46dd91ce2aba36dc6851782241c51146d98d4a42c236bc6a5215d1ad635a8bf08dab2ae455b8c008da31d5c39b85da8d972e1c5be8c00858b0b1436546cf971e1ccc55446cd955e2aa45648b8718011b2e46b8bf284f72fa43c4827b0f0d1ade34a8bec8d6b0e6c62d839c8d631f243e68c008d5b410c25090448d5742542ac90968d5325ec64689788d4f27cc60046a5a1520d7c85546a3921a26e446088be8d431cec554466f961624243374695971e1a3e39d88168d172eec4888a228ccb26dc332468795522e3c04f8bec8cfb19fc35d466f977e2bda336c9070c4519ae5f781fd0c5119a65dd86678eba2be2332c9b50675198e4108bec8cc308c414f83488cbf26044c18c008cbb08d41a4465597d2192c38c871f06760d2448688c11291192e5f48787195e1e12322c46718b611a2117ce9f045e3a82321c973198a25c2316c86d0c2d18ae4698b67151509961328bee8b5b16b45f8462984c22fba313c9bb0cfe18ba311c9b114b628a2310cbed171e205a30fc9b906751876585875d165a186e4848af08b0b0d7c2c2426b84d62fba30cc8c71291185e51e86850d75185617d82f50669021e043864517e1184e5f9846308d602cc24e833e8b2b0c142ca40838102020c308cb6b17e117865f485f30f961e3a2edc3510e321c4a2eccb6b16a5175e0a885d08bab0d4438c87630e25174e1358c5104c917262e488b28ba30ef41dc833e83ef07940fb87ba8b9f2ea45b28b17179917361b68bb3165e2e1c5e945cb96c22df42e045c9907a171e41d85be8b8b25d466089788b872dac5b783968b832d6466c8b548b7f26144bf83488b6f2fbc2ce8203034e)) (q (ReplayFast.packedGroup 6 0x3d5a48cc91916662d7c5048f0a923324647a14b3398e22ccc639cbbf1da131c66378bb5976a3af2637cc6117672ecc7534c6197562ec65d88e9097572eac5d7cbaf1cf52eae50d8ba99756399a45fc00111ce25ec49688be943723f428bc5171ca123f638985018a0238f2389c8fd032f065c715402f801e00341a580550c2a00ba03dc34f018a02040fd807a8c931f540f68a1a8c4f1db42d5c3510e6e1c743894421869e192431342e188420b82045c42101150176210805c85bf16ac16f44938926301a5d2c493099b36d42668ba91b9923f624984c7898e23f46db4a49974a29225facba517e92f8e5f18bf498bf40fc82a4c5ba082414a62bd03f20a5315680b902a9883405c8144c3f9fb62e7a61dcfb11f8d30d67b08f76985b3d8c7bb4c239ec63de2610cb6f1e992d3e7628b4e983f3b1c5a74c119d3a3ac2607ce9b1d61303674e8eb2981739bc742410382063972604c1031cb5301e6da84c6892730142498d8c980b36246d04bf7a16a2fda601d0b317ed2ff685a90ba97f742cc85d44a38946391249ec4a31c85040e25181031c8d146e28d8e2c89472fec4ac852f0a2a24f42518df497f7146c7184bf98a3638ba5fbd0b70ad91b6685386d89493424c5244bf5a1222922522d08f14892f968468a44974b41945d24be3a0c62e925d1d06117452f8682f8ba2974341745d04bdfa03a2f765ed900c973f3fb45cf4b899fd62e22481cfe90e1e240c7fb470f8e1e40125edcbd917b63f8c4818ff297b71c3c8004bd99f9a2f5e7dc8bd59f4a2f467c88bcf9efe2f367b48bcb9ea62f2648c8f3e96df3c445b74b6d9e1e2db25b1cf0d16c5247e7848b5e92332824237c919123e3c1c2378f16923f247c792491992323cca5a7ced7169d2d0e76a8b4296773b4c59d4bc59d9e2cca504cbbf0a7624d47668a091db924d649a8eea977f3ae45dacea317673a345d8ce77175f398c5d5ce4d0a2f38e4280c1971c4d131e6e584cc832f2ea40cb85170a0237b46e484c6832f065c70c4ba99b6623f66c48d9c91af347446b48fb9a36235a2b6c56d11f623f486248fb91f643322b6c56d175223f48614ba991f6432a5d2cba520f623fc8384ba58ed2421a5d1cba320f223fc8374ba38ed242125d0cba120ee23fc8364ba18ed2420a5cfcb9d12063fea5cec70f20112e265bf89031ff12dfe387900696f32de44818ff496f31c3c8014b6f96de2de42378f1e96f3247c7964b6f92323cea5b6cb6d16de11bc78e4b6f923e3caa5b6c9191e712d8e5b18b6d08de3c6a5b6c91f1e512d8e48c8f3696bf2d7c5b1846f1e312d8e48f8f2696bf246479a4b4f88be2d2c5048ee4969724d47794b438ab62cf45048ee2967b24d47784b3b8a9e2ce45048ee0967324d47774b338a822cbc5048ede965f24d4776451b8a06149449e850d9be21432281c1971c391336597851b0a0613346f74b2f832e386a46bc4a911ae2ca61e78495081e124449b47298e522faa590c71d15a9107e20f8be68b930d642e448ab91c222aa58bc001122e239c45f4b1397de06544eb43f587de0fd245ac7c7116927ce1b08ba7179911ae5b48bf316de2dac4f9846a9173000445c414786a210cc0a68146916f2fa43e588b696230d3c05d809900f527ae5b489ea91430d3c4504b0981b207e414585a3034e09b2407c34f013a01ea403cbf3093e201a406cab71572203c40646a3869e02041b4807a87b3000435142d785aa0b5c1ec447988f22fa257fcb6916a516361a8858c95e30ebc63083b095d70ecc61183ac8ffb2fac3fe8c910ff5045608a81188c8b19145f940b986aa02e240fc81f17d9206e40d8bec8ff31fe45f547f78fee2faa574c7fd17d52b9640e8bec903320645f6478f8f1e2fa21cbc39717e12b8e00088be951b2a345f9435f86be2e922d7c3610b5d216642c8bee90af215c5f7467186aa19c24e4c9c917e127164e28bf08b9b29842e642af80020aba4e3c9c717e118961a9862494f30d6c53c446388c62fca570c351028d0e561ca8bf087330e645f8439b87362fc21cfc39f17e110ae1ad842a873b0e745f84adb869e01ea56cc34b005d0bce00282f295af11ac5f9446188c22fca233c46717e511962328bf288d311a45f9452786ba149a0e1c1c317d106f60de8be8837f06fc5f441c183822fa256ac3510e25088e1118bec844b08945f6422184422fb2152c3590549089e1138bec95232a445f9478b8f162fa23c6c78d17d11e1e3c38be895272a4c5f94ad386c22f32568c36d17a5216e42d8bee8feb1fd45f5411382262f9a088c11117cd256e1338bee84d309a45f745d38ba62fba42ac34f0c5d17e642a8bee8b670db42d94041808217e45f4493d89aa256c6e783871ba22f9c6d88db51b3e24f46c280db1b0d2b1e145826c95832fbc42b8cb310b12a6e5f5864116d61c9c3fa41bb83762fa254bca370d0a123a184c309061e0cd2068c0d701a20cd2545c8690c821afa544ca1f198e2892543cbe70532014c0884a779c921f3c725462b8c562fca53ac439066929c61b685970b65045e08b8be693f70d2c485860b0bc527de4fb89fb180129ae5938a6795ea33245764937926e34ba524c6ab21392916355909a879f0f3c6ad48d791ae35aa521cbed013e0a6447a49c397e2234c52689c294732fac31f89cb97d620a43fc43f597e20fd446989ca946b) (ReplayFast.packedGroup 6 0x9aa1a1c343068a2ffa758ca5b14553a965198a209d471b645f286d71d4937ae482890b067537a62d38bbd17dd30265818af68207115c6048de91c6e372475181029bd324f40814dc99bda388a22bcde91b9237a46f58eb108ae2faa758c15317d137265f987291bd523ee596907291af235c2fb88fa9a9b35346e48bf09d4f3f845288fde9d4b42f45fb4ea38a36128a74ecb8f0b813a6e0ca8e958a121372748ca771c493a3e5a68aa89d1b064c73149fd93fa226a025c04b00622b62667c1df199d3a1620183e49a972fbc05f8d4a906b37bc41a833e9cf72e3c5ae48dd859e0ee457548c1918223745714e139c262ac273cc05317cd39de1f783e49b670b6420683b29aab2fb46d9873b1aaa26626a8cbb71aa139c619d85d58e721752736c0551cc5399e5dd8b5c9cc700cc56c4e5f879a19041ce4c8f991e1af2728c99515fa2542727cbf111aa393632088209c5738ac6478cec9c7b142c26e4e0597da2e3c59287331c0a2ac271cc94f12a217dc58681ba99db2fac4138cec9c572fac4138723115938a658586669c4f23b455a4e2197d22c54392864a9c3f21cc43e865e93e72c1c4f94e1d85720b4a173c94b05ce252270dc5f70bea2b6470cc19317d1385e5f4875d08f135de19d89990e5635da14fc7f5053e1fe269ccbeb10ee34e2169c2d3055d385601b8ad883d307cc0f486b89c270b94554454b8a961522708cbef04e606541324e0f85222f9a706c0b7067d360e2df8d829c1716fc1a488cf12a138265f68b8f1a1935f66be895088f32fa43e3871f08f2321c3c74e0789be2ffa6adcbef0512356a702c2a7103d380e5b587f89c031f1c1a44dffa09e4144356902d206d37f624d85858aaa16126fdcbeb105218fc5d24df98aae16ba6f9cf9719473eac7df4ba597d61fdc65187f88927124c1c38ba49be32fa40c48de69bdf2fc404283bd0d6937b672481e71c95379e5f4833f197a00e46814d43930a350a6f2d023206d378e5f38d53813e04423c5cd530f1536b64e8873b1b59378672487dd1c9508ee73a8e7c843b08ec10e89c69bbf1e5c11688209bbb231c5714ddb85060a5424d430d861a0c1c19a4dd183f207ec19a4dcd8506099265fc975197e25da6bdcbeb104e35ea6e5ce490faa392a6e4cf03058a3c126a6cf0311aa3c1224dc49b1a9936de5f98b030e4618aa6dac27704e22ffa6d9c73b164e27446d6c1cd0f8136ae302873b16621f2c3dd4d9d88222f9a6b2c8251ac9360e1a488b1119a35f6643894e9a1b2fb44138d0c9af72fac13c8273115a1c7c5f44d7995aa0cea6bacd7517cd35de19d871515a935d614881109acb20ac6004d639f5a3f0a6aecbef0522356e0d086289ab30a2c33548df8b7e0d2446f897a9aaf1e1c0ea878c9aab195c4fa4d5399461e226a5cd4b17dd35465958ad09a9b12645ff4d4b84e61f9a6a4c8290691351e1458be69a8b0c3418389d28eaf1d5c3ad833a9a8734ec65f8d3f8c0a2cb44bb4d3d929632e44a64d3b8c0a2cb44ba49798b7e0d2446789789a731c7c3fa4d138be2252c68981f3191e1b0269bc63510a931165f78629188a256a69ac5f31296081c3c445e78bce2702699cbed0e5e209c40f4255854e095440f4d2f9606234c3a4c94903d225422d4cbf10b5a16a431f87489a572fcc58189c29a5313a44ed4d2797e2234c5bb88209a4b13f426e4d23949617d4690c64110ee1aea68fc75d0ef2275c5f44d1990da341268bcbed0aee059c5214d1597ce0364145811096f72dec2ac8bf09a2707cc0f486bc99e31fd410e88ac93872fcc6708cf08f332fc45bb89c28197219c3cc40c7818e032c19a476190ce1d8442f4c3d9462290436a4223844630f41124d11867633fc4e04d0f8ad215e45a84d0d8e66207a685c0a10cc52c6e58d8d0995fa2bda683c8671a0b1d6442f4cdf8aa6337a681cbe9037a30e40e1483597e20b041dc839e905f16fc41a882e9a0317ac4e04cff8ee21db419d419183220cd267ec41101820f923b0c7650ec20cea67dc43308620cd267cc18715c133de3b98cf5965a2bb2640cbf111a63202679c3490b7e23844bd4cf197e62a4c54888cf0e460d22677ca9105d62042676c7230fed33ae4648ae299d32fc431f87f90476271a673c663195a2b92672c8c7162d338e2b7857b16a1338655d8abd069108a6216843f17e62bfa113cbed044e309c1144cdf8ab22d4a53ac43714e933765c78bec99b70ad41574cd385aa0aba667c1510381331e15c82ae998b077c0f185d0998305845704cbd83be078c19f4cb781b210441f24cab887a21ae2a985488ab321ac2ac8bf2994b2fa401e81e3037d29365b38b52880310045268bf099230c441898334905f197c41785be991b23945714c8197e228cc410487997de1d64433885a8b9f28ec1b088790b9d31fe80f903898fb407c8194b79a01e3f945bc4c7b9f763f3a638cf931f4d2f7e7b58f80923324647aa4bdd9e823d525edcf411eb52f165e2891e97b33a9475d4bab97563a3a5ebce791d1d2f5673c8e949437286c7324bd19c523902389c7131c752f3e7148e3a979b2f2c8248bdf20612f2e5e48bdf20692f265e58bc917b640425e5cbdd20412f265e48b7917b23f9a5e4cbc917ae3f425e4cbc917aa3ef25e4cbc917a23ea25e4cbc9179e3e525e4cb33179a3e0a599ca0917963db2504c9191792))) (q (q (ReplayFast.packedGroup 6 0x3f525b6cb6d1a9a2dbc7a74f4b96da3d2a7a4cb6d1e91240e4818f0e97133f645c4501f81ba40a243fc87f17d5036e06d8be6955b05e45564ffd82d2056449190049c532c9c7144fdf86120cd453a8fde99d333a45f54f8d88362f9a78cc9a51f193bbe80f8bea9cdb0de47fe4ccf999e2fa205ec0bd1cd938ae4828eee9c3b38ac5f544318862387270cc86917de21fc43b8e1904c9347e3b98d1e99cb268c672444588620b54663418b80a6062a15ac4450569110617f84411e3141a64dc8f6893f717b44fd4f7989823de2833c43706ca0ae445c4cb999722fc2746c0c91d190dee0fd80dd06f6203a044c3cd011141965fc8bd0a0c72f9c04981168aff15fc5f650618daa203443986bea0bf0a5c14589f4a0bb248c490833a96b72e345ad505b97ce04646178112a0ab2c2c173505399fe217a7c6cbc11f1941262f8894ea08f20e4157504191a62ddc4e6503f8e321fd268cc685111e346281cc19517d140d62878db4a0672fac32088f190ee23c27ebcfd717112ab65568bf2a063015c56c502f86762664815c735164140664cf9018a053037c19a502585ce0d22556cce10e462a32471cabb11c62ab2810c7cb0f7d15fe145857ea03f1c544138ae8a03b119456b8727161a1e1a80ccb6b1f3d405e21d843d066940068008bf28f072f9c0298782a02b046401183e4a02710541f24e63819e035419a4c1997ce045c60c8118987f30fc620418b817a062c7314a1b91fa286c808c79d1bda38da60dcbe7022e306c3a5500f9f7e3f4e7878fd3120528b65198a2c8447088c5f64c838d7e320c3604e018f9638027b3c2a306913d966e38dc5193704b45f34c7b92363272632cf6518ca3d9a5bccc7b16f11f7e48987de8b4316845e34c178ef62bb242dcbe90386305c0e045f997de17e464d885aa01b2b94654881a96f72dec5f5500997ce0a2c08b42d38cfe18d41695007831e064c19a5005964e400e4cc8aeca0031c947ffcb0510212f1e5e38bee9ffb0d9c5f889a9152d04f609e833e9feb2fb47448a351ed73a4c7544ec797d217d476346898d123daa64eca29193a287a181cb6b06053fce1818bf09da324845714cb38e622cc43dd8cb30f7d1c865f98721102126ce4d789b306750b4e4d9865710a90ad61b982b505ea0b4a757cbf316d23b42703c4e51c0d28167578a051d123a4a7f3c7d706753f961b3856f10293f8e0fe8b509fc333845584fdf85a20d946634fdb81aa2b62752c9a51d493f46305875b1f9f17a44e04fcd883e009a4fdc75b13f53f2651e85f50d793f164d28a37144121965f6857710c93f060678fb49d6b3adc12f8eb49f7b410c82288a90f253ee674f8ef91d413ede5f4827303791c9e0a9872717d13ed604d8ada9f6302ec05e83349ef312fc19f8acd1ef13ebe78690249f5328fc35d4c5998b20e6a7d3c69b0d320cea7d2cbf105823072614c1111852044a7cfcb9116b93e764778aea98bb0ebc62e83ac9f330b2c19f4c1d97e20e7c60e83989f2b0b0419f4f93813e0eba08ac04f02293e4604f8be69f172fa42778f8a9f1b2dac5ae4f8b807e06ea4fcc9f906913e0e5b587f49eff028404f86209ef30d4c1a44f7791d62b8a7b8c6851ed728f45104f69921a33aa7b1cb271ec324447144f5b96162be27aac02502353d364868ae290f321e45f74f41852e207a316c5f50c593cee5c68b5c9e73011401581be90f3223c43c4f3796d22fca79ac09f02253cce0a8849f08d91ca623a80690221054e0a9872917e53cc6795802710e20cfa797ca011edd3cb64a887491e5934be4698b0312a234bc796c2ed06913cae5f3811f012a045a26fc4df1a493ca61b180cd081a39da793ce491c9607b40fa833e9e4b106c791c09f07513c860dd80af03793c7e4838f1d947a288a78dc123024a2ffa78cc36505aa336a78bc09d0d453c560c981ba9e272e3c5a8439597e20e546338396949f291c5278c009c9f2fc45b58e4e9e232fbc3428bc115812f2e753900b11ae353422b8bca987f3a9c61f4b79a0163a9c5bc4bc988ae402c75388d71a9a2f2481c49039d4e240a5fcc45717f12f166a68bc496c735345b14b6d9a9a2db2610cd4d184124f622b893c8a37115c28d44a388ae128a504c4571a9a235c504491991ae115c6a689189757115c46b8baa98c3115c46b8c609667235c22b8d4d16663e02389c8d708ae1c4a637c8d708ae31bc75d4a1b88ae235c50d48fd88ae235c47e449388ae235c2494c0b8206302a5f1c8fb17c5292647d8a4897eb23ec5fa4ba391f62e8a5f0c8fb17c131568058c549883402c6204b899d4e2e225cfcea71fba2e7a787d00b20253c36805901491ab293c56942c591aa0b145f84f09866a11f4783c2d507513c160dd802d0381067e0cd819f066930ce5f78269186609aa781cbf106763bb446388209e03069c0d483349dff1de44f44efd940a39cc73e4efb95f62c046004ef9908e210c1a44ef7905225ba77ac34919c223845574ef397ce106c08b84750136015419a4ef197d209cc0ca81ba9ddf239c6ee4cb9938a32e44e34eed935626b419d4e4d97e20d8c2e886b4860728dc72642fd85fa0c0c19a4eeb97da2e3c39d881e9dd32ef467b4df397e23e3c3a78df29dcf33843c24ed199c22a42763c8770f0d3af65f7828b017e256a75cc8d708ae23f4759ca770f390d165f78273032a) (ReplayFast.packedGroup 6 0x2fac881cbbb22032dac73d50fb852e3baa85dcbbb08f6400c4dd907d947a28aa078cbe7177611ec80189bb1dd22fbc07880db01b215e651e848e81e33ba45f7847b1776400c4dd8b2d15da1de45f5907d217611ec5968bbb15da3ba43bc8cb117de2fac8018881161a26ec2bc8bf120fa027c67184110cd619fc31a80f121f621fc4778b2d1a2a183c19b897712e2280c49c86baa1f72eec5868bf101e2027c2088bef05162fac2e98b53063a2d842e150bb97e62da45a9859f1ab1426e022905a8123024447a45c3947a2bf451587e314c221cc08b870d0d7d03c604f8ce308220d8c5f48bef05162fac13983ef0ba609ac5a985c317de03c480445c38b860ae46e880331e423cc283ecbbb1dff11ec801893f947a1f0a335c93f075115e65f78beb1ece356451b867f0b3e123a23dcb2d177605d40b988811dd232c477f8bef17d215e4335847a98cf201c87f493f98ce0eaa23dcafd16062c1c58689b900022cb45dd8b1711ce38ac49f892d17e228a43eb90bb083e298452a80db17d6343c83e8be70516027c088860f08f625dc6338337075511ee5f3860f12ee0b6402a804f08f6025487d447b8752426c23d8806a137009c84d507d97da2e3c6b28eeb16ba22244f6466b97ce2fbc4dc8001165a2eec83e8b1711ce38ac5f6893f125a2fc41458a290fae42ec20f80db013e009c088860f0dfe25dc6e883370cd602ac2e883aa8cd715ec5a885330cd5387e70f85d1067e0b3c1d54df39be63f4a87fc5d111ba0ebc04a833ea0fb239c37c4e398e762ad270fcbf302a2127c230430386062fc26edc9cb20f933ee5f58a3716d619040f48a388d0f053423145799dd22eec4408b2d19622fa45768a3d0d0e15e237fc60f00aa25da2e4c39700e60e7a0f6cbe906ae054479081c1006e07b471c85bf1c3e197c44486ff0b9133765f98be717d2003c0a6843319f633743228f0504ea376c23a8029004a06fa7f1c165028d2cee7648b3a978b3b245e24b439d922d0a60fcec9183d2d3e7648b4e94133b2450449199d922462599cec9166522fe5f3841106c6027c57880270ba115e65818bf3161a26e45968bbb162e239c71582c5125a2fc487f8be717de03641458fe30af22e342088363013e3b2c68a82d9117d3f8e5f78fe3188a167c5a850ff97da2e3c39d8ab509423c4c87ecbf30aa610bc56b4cdd97e62fa467d8335029a3ce245fc60f12ed1a1e5f38bef13722cb45dd8687162e239c715841f14b628544968bf120421be45f6809f1a2a183c4bb83371e4a338a37ccb8f20491a1e5f389b9165a239c45f86f9082a183c3d086871552345466e50fb813633ea87ccbf1067e174415e839c90cb21940fc8bec99f72fcc19a814d19f51be658b88e70df133ee5f98cfb10a6191287bc1712005049e5f380bf024e045a87ac36521e70b2415750f1965a266457c50ef964a2bda876ca7509ce1372875c7f90fea1ae40e58660a1d30ebc1d6841f11de25ea053c0a9014e070281fcbeb0c8240fa0fac03903ea3eda873c5510b5d43965f390e3813e4022801cb2d20053e7e4d88f9ea1c3059c24b4cd388fa0cd46488cd2a1bf0fac1b183e4a1bb187c1a88fdea1b7292c2fa86baa0430d8c1b5848e9ecf26942ec4d7597ce01646ba49bf97d200fc778423b9d5a281451a823a937b2f9c02c811a916309943aa8f408be716fc45885f31a7908b611689bf137a3cb277cc6052041355e77c8bea99433aac7398bd68f1b355c7b3878c90f32474305897081972fbc44788791942032a404d04b209a202480d8c7ca167410c8228acf21651e3e3c78c870f1943663938462a1af2f9c43f8c108e4f1c9c5f550d58c0a1f2c3de44279c021c9421340ab97da0a2c11280ab11e9434e5f989cf09ce43460598ad6a19f320c35c80db10fe256a866c28b11e9432e03a8224a1932f0473d50c78126306a58ecafd163a2be2862c861110a217a861c73915a943065dd89111d4942fe6a38c44a1772eec48d8622a16f314c5a84f0d96f6154c5ac4ecb813e10441d447058dfe1c143a64ec99d9621fc76444a39e1a128c7becc4d1c7d128e2518e56989b39247258c4d1c6d3dee7be8f7b216b0dac4d48bf0a167410c7bc9044a1632fac5b487f48d031a0468050af97d62dac320872710d21fd2855cbf30e4a42a64698810a14f223c852d08d17dd42765bd852916b1426e2e883b0a12f1dcc2fc509592222c9c5818af8a127066405e5091814223bc4f3841b0751423e0f281e117fd423606c8be699632bdc6588aeca10f2fac5b58ba4a10b2f9c2088026a07f2fac5b58877207d420e4e9901715c141fe5f780cd04e61d565f7875504c9399e5c78b691ccd35666ac8bee947328e483ec29f069141ee5cd90798ad22aa283bc8c70efe2b8a839c36709620ec2838cbed171e34346a4881ea0df26643dc49f1965a199a353c9f10d4d31a6629841f18d22eec64e50258e762c9c5544c5386d626945f84c2f84364092608cbef0f2a30bc1344c0d9822303474f8ea11d2e3a2c6298e88a0db1a24314502997e62da44085027946626945154fd592462bba678cbeb16d233c210dc6bd04361aea62ac0cd01b6215a016cbf308ce07040dd802d10a520ce4198856973f2e7c62a4fbb973e310259dcb3b16c524f649e8e569e1b128c72c4c559e1a31527a7cf0d204d240e4818b6f9f76)) (q (ReplayFast.packedGroup 6 0x292c5f389a519a610442a5823921fe0126018804884732fac69389c705d2118c56b82390e4e214c3fb83531a91152e5dd8f9e81c3010c5f784d1099603840a0c043214903864eb8c450f2a038443f827506f22fac3208b6b0a122424525850709f6132426784cb166e44942b4854b17fe3a140a089a5225e351c5f68be7147233ec89d86051b663e744bb4d3d84de09fc134491992323a1a45fc9110eee22fa62ac1cb0d712b2e5628acb18012f9686c833a96671a0c2f586ba93e735745f3480984de0a04134480591963fca362cacd069119865f7826f1b990b5e4778aaf195a0b5a193c829104e35944c583488637160445c42efa05a40dc40442a997ca1b5a07bc50f0685010e3428beb16d6292c43489f3218219045de84c90986133c26589a5122228ac56c87f5083e010c3b9885710be091c139832705521b0c3308b3305de2334886831b1802437c7284043934a292c5de8911145642bc5f58869218219045b584c3099e1344265877301ee42bc5f588690c8224443b98bbd1496130c2688b3700863d6a07bcd3d10be0a5c42b841f149617dc89f86c518aa03dc41983e517ce049c2a3809f100a2fb269ec1bb161617d41738d3d0d8a07cc88a404383763e2c021405b8c1e016a50dce611c3e286a75cce611c3e3ae25e5ce611c3e3dec7648bca97433dec7308e1f1d9223ec22b900b1d4e353446b8bcd17412f267bd8e611c3e3b245e44e879ef62f7a39ecf7b0e79246670f8e6112312eae70f8e611755318670f8e6118c11c4e70f871298df387c7308c6e91fb387c47e44939c3e124a3cece610f39302e7308c0a820739840818e6f9cde3a1a36cc7db0db11b5e3ed86d69f0b3dec7c24e6b9cc239aa734ce611cd13e1e7bd8f86a2871dcc5818bbd12121bda8a0c77d15f144fe52585f70d7544f65258d26a1b31ce45544ad992de4362024c04915b144ee14f82e919d244ec2df85f121d632fa89dc29f0b5944e617491148cc30ba4330513783fa2b026a4c8271a9100be01b802ea26b024c0895133829a2b82898cb97204943663fc87fd16f64362897ca3705d144b639387f4a2570a14094906282af055c570512997861a1442f4b3390d228dc3428660941339847bd8e1f14122f7c6328b329d471f6c5fa8ea2a24f0d9c85b50298e3a40a2892c56910d5448e5f4803f17d2053427b81baa24342d44d2839ca1430b541d6509f92222202632cc651ea11f6e3ed909f173642823edc7db17d9281674c8a04a23f18ec88ed1150d85446e5de8b588d871afc64286c2a23320b411b8beca22f15a45cd90248cc31fa454586bb03a6198288ac7f50cc21fe2660c14d19813bf65f68e8b1d2e3bf2022c045067d444e7d7903a923b245c48e833aa19b05fc0bd8ce1159a2fcc27390cc8e832c2c3a051118ee629aa887cbef0516398c4ad49cf97e60b0c4e7419183320642886ca371399442e5ec8bc4a20f2fcc161910680f702741b4807aa2132fbc1458e631889441e2a98ad6a20b1a0c51e89131445010e02186ba9fa31a0c48e8fd0a1f731c45bc50f791c225da613c3b1184e0eca866c553058610d456b50bb8586118284dce9f04663a827b5c2371ce63a8473e8f6aa02b2fbc14580d918893e56145819504e602fc2ce826c9e4732f478ac151037d26ce19d89b315c52bd657a8e1f9b0a361c06d4cdd813e4332668cf491eb926be4d78f4c999b243c48a833a938b212c589489b97e2226c66889c495eb124c6d84af395ea3334579477b8ef62b52661caaf19862ac211cc09504712a165f480331e2922fe305874491432f9c14588be8c272fcc19f82c10c25202e2bb8f228e8b1a0c68043cb9f2a17441e5833e8b870ef404a8af088f72fbc4348ac08797214c1794385813e19aa18ecb3b1d523afa016cbbb08f63ba48018bef005a26ec5dd831597ce0364344402d977611ec801867f005908f65f4803d037a0114014811284730f2c57841ed8a8e14fc3ca40f186ca0cd2016cbbb08f6400c4dd857908f62eec80189bb165a2bb43bb80f117da2fac69b80a117ce18d44408ee919621de418a86f9005a343c1a78be917de2c3487b836308220ea457882d5077a0edc0f6887f04e608e45c58b81101625bc57487f919ba1c9c5bd831d1e122a1470f83850b8628f411e8afd0d7e1c3480a423986c6343c46c8b5d0b3e2dec5b48bf3085e15244008239114107b60508be708222cb45dd8aed0eee11ec0788bed200626ec687836307520b545788beb0c6a0d3c3bc8cb117d23ba45f78881161a43dc84d8be7082202841b18af1076e0ef45dd8d0f07520b545f58be917de2c345c58b81101642ec5bd831d16d22fcc66e8f0903da05443a241ed97e62bc41de8be91e0a174470f82c5147a07b285dcbe917de2c345a987f70b3e1c9c3ca8f050a8a17445818806a13723645ae859f16f62da43ca854513a620043a24a8597ce012479c905a914342142e847458ba200c4024909b037900b64dd8b0d17762fc431b8fc5146e228451580a1083e2fac1818b6b1ece393c5ae89c706f2202c57887f70ff20f2c3938a8510fe1d140164315977611ec0788bed200626ec88290bb14aa298420f88ef165a2eec576877708f603c45f69003137632c45f48ee9110243dc5f58d37014219ac6878e7b171e1cec18e88d90f0a14cc29c8315188a359487d510597e2) (ReplayFast.packedGroup 6 0x41de79e8bda9ed70d9c25883ae8233026c08c4f2f813e30620f8ce4903e2392a5edcbdb1e5d37863ea8c61221532867458bed1bc23dac6504c1fa2be3922486c90d02ea41da5b6cc1f16d92d3e5a78b6c9f37307c6104e03969e30825fec6d917f92fee36c8bfa97373e1c7cd493d927a39aa251c4a31cd52d0e7618b428d473954734457b973615ec5f6408797d62b6c35180871c062fc254dc2e915352b2605f8ac8a03b30e480e42d785aa0b5a10ec21d17e10c564838314a1d33174874485990b22fba4fec9fd17e1323644f91188ef72c943bd499d933a323251cc0db14713e560fe8f9483eb07d45f44aad82fa2ab2799c42d031a13a471e47459e662fc2222c9130e890ac615890f483270d94222402f832600ba891c72721852f168cc8bc48f330fbc3cc411597ce048408a4ac984e6448a1afc84115920d7a637c5fd0bcd2b2e5659044932f265c53c44bb98de2f1225cc4bb09720cfa8aad15520852b165629044a26b2f9c64d913495db2f0c48d8aeca25744ac5f351a383fa0a2c4f750a997e62c0c85451a197da1ce440d4c7b8cfe1a0c19d484994b631ea41fce9f1d42212441f519f85462aaa31fcccd0c7e0cea8cec79d17a9466e5f7828b03fa31128ccce7318dd465e5f7859f03fa40528cacb9711d640925c4cca31711304e0e08c13037d464e43f8d02a32332f40df5123a00e2b1a88acbe904e6063c8914ba78ee6445207cc2e9053e03e246acba7160e21f446a4f6b8f3a00147b58f26a31f371c0998dc49243248c490902e98732fcc56b8c3908c900be06a802ea31b0a441364cc1830e33028a2cdc5026a45128c5cbbd0bb1169e2d3859f0bb14626458887f0ff1461e0f781cb0f75456e8ad8be6a30b02047da5183a08641143a684c1097e22f28c0c0cf01aa398c0a690828fcf2fbc3f38c110406398a614cc2917cd45fe39f8ab09ca3401c3ca42339d3e3a841198e50a2fb10447c9517b830205ec0bf8ef49bc33a2c7548ca11bc23ee28bcc4bf15ad45de5e28bd9046f3a7c7508fb9046e08cc506517584de09b26f0cde10f39429685286baa2e723bc3354f85959e3de2797cf2f1f0945c65f780cd13ad45be7ac8f6ea2db04ac5ff516b9466244451051578822455a578c36309622bc28b4c357067d459e4cc8a66a2cb0a0c1354ec19d822d0a42cc86910b13c1e2b483350b023c1a09ec0470279458e7298e689fc7063c7f1516186fe455a8afc6491c953dbe7b78f84a2bb00fc7db515b8532120a8acc0db21813a1e5f38de70b123a1a7d3ca331f4e123a1a0c34105e5455e04d83a8939b08d44e6416182c2290a8aad033208903460688fb4a2a71e7473f51518cd6043416ec871075223bc16e514f8f3a2f5a522c733159e1e1236bca450dad29ee53d878493fb2d9c4fe514d80ee0ec23eace491c963c9c1aa87d4a12f223c84b4b3b9d7e2cea8a5c09f0155451609b8bfea27b027c543402d923600b2897c2d1055d44665c98d50a06712fc260833e9f8b17c44a54e87812a30623bdcbbd0ece3d6a396c7150e5a1dea3fec71f0ff90c6e18d83349853027c6144bdd8b12306a116c3f116062ddc3cc83f50c7233341164ba597ba3a1a31fc8c71eed08765f5863f043a2e9269ccbbb1ecd33a64888af895bb2fac5bb88e889a33a7c88c8ea08087010c3428beb0086036c26884cb17ce269456e4ae783de1ae256ecb6b177639ec5f68d591ecd2a6e5f588771a7203e66748348808728dc0218be901f221dc5f544c3971e2f9207cc04317d213242618beb0c822dac8198a9b17e6118c56e804317d240cc26484c31536118c5f584cf09a2132c5f389a5228a44f406c89a5082240cc5f98beb16d6190469c875d0a620de4294886b07ca44bc6748bbb069220cc2f780f91a412b764d28bbb1f8a2fa469c875d15ce2b7466f8a4d19d244fa8a4c28b01b218a266eccdd17d9451e5dd8fc4a28b2dac669513f85d20d227adc9091eb544f65f78bbd158144ee39a8ad484f72fa42fa8b0b04f544b656b846716f644b2892cbef01b2357241fc83f180144565e1910d911e217a742c0d91ab129365f487cb0bde1e22021c04317e62d9c4d28bbb1cf62eec4d2804317e613442658bed1d0a036c51c8a4c9d0b3a14875cbbb134a28dc24750afa05e2faa51cc6851471354e6568d529d0b26940218bf31d0a399c5f550a583a61afa742c9a500863a145f690a5099613445f98be71ab22eec52650a5977a010c5f98b370ee636ca7f9c76f20553e7e4769130991b232c6464ea397463a8a799c64122793a1606d8beb17ce03646e64e51a2320cfa6e6cbef177a11ea6d9cb0312122be26a9c17b02fe34f24fec8d310411f7631e89fc8fab1f543ee83489a7b3384559878511c21ccc1a44cfb9d3e3aa2021c04313e727cc4d28cd397762d4a5aac4111aa527ce5b58bea82830ba410e834881c32e3c5aa4043808603845f584d109962dac5dd89a51cf62fb451c40e181c22eec4d28a3701b6123a070c04317de03845f58b6b03fa2fb44d28bbb1cf50386070804309a2132c59b814113ae31143ca829717d621fc5b58641149627cc26584d1147335645f349f397da2e3c4f9873b1c2641c42f890eb0d7207bc3dd480990122fba11ccd3d17dd03860218bef0992130c26784d101c2080c0fe85470a7208142988beb17da3ccc5b58641211a)))) (q (q (q (ReplayFast.packedGroup 6 0x197c3f185c480472eec9248bef07b62f9c04f8d1500460f841f1892514ce1ddc3b78779246e00044cc8a3d0c3e19fc5158a5b0059299e5968a66a4932494923cbc319ed3b2e7658be6a10b2f9c04f9084a48b2e3c46c5139a14a44e26bccbf311e32da44e14091814a0242395cbeb11e11c5e39587171af13a8e82590891d4546f65f785a323793b1e5f489d916163b1a921c2c11871490649c85bf1266086a706cf051c1948fe5f58b691c39272e4e58bea871f0e3c1c98ad69d8f1c64763523d97e610b424d8644a3e710b42d1830b23e525e62df89091f8a25e291dcc851299272e31d89caa47324543be8680a46f0a2c6e886288c27182c5968642854b2d6445d8b7b0c250a1e143812905492bb65928aeca46b02047e0515d97d213bc8ae413d8b9204f41cf523397de274c7318d5c99e32fac392886719e1411e8238334a37302048dc523197824832917cbbb164a246c658522d802a00442c0856f075148ae20f8411144540fe14b82910bf13cb65f58bf116d6348c320903f0d0619fc781413997ce0364208837917da0a2c7658f2d013e009c09c922981560cfa913cb0311011dd60ca877517dd1e065938780a44b1b4419d522391de23b41d6522197ce04942048116a43f2cc455449f1961627c290ec41f14b60eba90dc8671f0548664778cc6a42f0d74258521597da027c11150d397e60b0c8694f839f062faa8ffc9a517e20b048ff4fb197ce3ec419a8053023546168c28beaa42724447b8465da14a1972115c167053208aa908c60f12e1483e19d861f162d48364d28a9686072fc44d28302a417187c73351858b3a3c42818cbf309d21a1e3438bf29e772da45ae4efd9f62062c8c2833491272da4449499586761c746bc489393623cea2e6c8930b99264e2b78f248be70ffc27a4443920e17ca03bc9951326110a039c87f04e61aea033c07300ce0eba034c07700d20eba74cc3350c2a31660cf903087332fc462c8398847739f477e8e9904753c764888f1c91eb1cfc39d88f4a29b007400b80950ba20eba037cbe7012a453482d406d80da416c03b806f073101b6033806d073123a65f5887711d148263208a370d7d455e52d891b11da25c2038c07900e20e62693c36505aa2baa05cc3bd012a047c05c480b85aa202a588cbe90eb211e2060c3ef018108061008b1117d60f340408d26953b40b454e499d933a2b8c477847d22ad41264c29048939b18f44e686bea40f08448eb44bb9d1612ea565cacb2085304e6098be8906320c44174ba59e7a2e92902c8e719d5334e30f8cd29e4f3c9c53b8be881a7028408840ad81a602b41104f21971e15ec5f6809f10e101166818f210089480e5dd9201936221ea8ffcc53077230728fec9d915f143161d7841f12e102a605480b504413c563b98b1d218a30026fccbe90ba2331478a44f589ea37e28fdc909161a13a487751f997de0a2c6e88c44a3ef2d143c251f589de3a6a8f9c4e91d3542ae8558bf2932b35944ca8442a1b7292c2fa86b88c7f18dc86d45838bea1e221bbc5830c7d0c1e1bb8306a3e31cf461d51ef8c6e320a14ec29d0b6547b60c68cbd03b947667008788869b0d3429350ab96ee42aa56ec64115b944d65e08f66a1572fcc58a90aa8e372f9c89a91d88c572fcc58a871b0c5547ae0d085a309b912d625a852698532f9c02c8299185147a65e1905d1455479e2b28bfe8e431c843cb51e589de276a863cbe7023e431a614cbe7083630a2562cac52085478e2fa8b0b199a25228f0c40d07c945065819140a0c72f9c08f9062a3bf21a48eec68510ad45167548b428973371c6e281331eca12e48a24cad956632b455751db99fe46fa88ccf4922314766099833ea3af339c5f651d59106207a88dcb8f2235006600c91d4a2e30c4c8b851d5802e006c6f351d3a21628d45f54bab97d62eac51a910aa2bb45745f451d190fe09cc3208b329b5b2fb439d8dad04ab27d412a881e860f0c1c89751cf817e38424aac90712aa25428e6cbef040a033c6224ba59ea228045d251cb97da2e3c39d86b71dd636b412ac21704a90c9e4c48326a35b0a5c8538c449feb2cec73e8ff49f6b11f47da501997da46b45f58bbb2031472644791c78ee647125caca5d172a227c56850fd894243f212acab11c2609541a451ad808600b25fecbfd17ed34ee69d8605235947164349128a38715bc2c08548a2e30c448b851b5a36a2faa8dbc5bf236d3cb61bc8f2ca2e32fbc4e99170a28b45146e351c190d225ba8dfc60b0d01466647788ed1d953cb62088f928f2f377c796879681a30c440688c90a02702fc8cc475197de407c3a840c18182404a8decbef032a41fa8ddcf4b1eb946e61008b10a36f18144bb51b58c8221a414f4c9797da1cbc4138c96a367112c41c85811f690c6e41c831a91bf16fc46f8605197d35e667f8d7885432c3427784e9152620441508f2ca363371c3868dc4a35f2fb42bd907b11de27d405083b0a35b081c3df4f938ade3e4a0b0c0a10d6d04665f6856f03fe058205dcbe7017604628d5c7230cb946a639d8e1297f72fec6014d539aa645ea788cbef10d23c428c6c731155534ce7318ac699f7398c8c64ca1994233ea64bc663192e34ca8d3cff51675469617b9012a33309cc0c4918ca2bf124c5e751199eba43d67b98b9a9ca32fbc1c08383203e394204cc09915b5) (ReplayFast.packedGroup 6 0x93c5f8825f04b22fac8e489ef17d9335e5bd855319ad27be2a9836713dd3926273851309b927be2b7854893c30ae4183478789ce010c26e425d8bea1e1a127c25904ba2784127824717ce27bc5e1920c85670acc87949e1934a462c5f541578296055a236c55313c20b0c55f846c9247248c4e04847867637ac76544d19c96392474f8ea109a2211c3245237888a187a914cbf30aa640cc8bc86452437054419f51e791de0b6437c517997e60b048bc4039867e32f401c8fb6a3cb32ec4a547578eae44ea7dcc4d11f710ed61b385d10769477e80b83350b02476e15b912e8b6b15a42da4e1583320c1470a509b903e085c4fa4e2197d217d47104fb9946a3ee45f6835321360cfa8c6cacf2319476607980ed07293f565dd89b91376187c4ec8fd48b5f09dc2d751d1867623944d9478b97d21d74700878aa37f2fac5b586410ff139365f883ef1c9946e614b888f04c944ce1019132a36f2fb45cb8daca27b1744874513986ce2d4a88ec313009102365b48cd680ff01fc0468adaa21f201c75c50cf809a046a85dc30123d542ae84781c0a1531074538509789de165415050939976253a83cc4ff0a222ffa087c10f0a4d20c62bd8b8f106245349144c678aee10b46335039866a29d489941c583be05440e245d797e62fc41b282b910ba175c60e485d97e60ae442e500d97e61c945828cee97bb2f9c1458bdc8def246c37b4339867a0ce278bcf171fbd0ce619c81109cef0d8c73b4fa797e610bc75ccbf3067e214c9214e518e0a2b2a6efc57b20f12ee63428bb914c23c7a060c36f01812a2e5f88685146e21a43209139151532065f984e9100d2d9e31a833a943748ec4a849c591de23b461349298c3e338a486c55d23cd1c865bd855319a518ae5f4815103be304a1fac8ef12190a860c68e3c845b3ae450d8be88403242c68040c7886a080422585450892461411689a51c56031c4d2843517e62f047d3862717d508b64e28bee84032fa415040c797ce269406389070459031e1fa89a508961124063843517e62d9c2a285370a864614492831319220d3c494833b0c562fa45898a33219208045f643f58e420d2c41c844b0892031c2a283f48e430d2c41c89a5086a2fcc5b383cd010232021face5117cd08b6116844b0892031c21a8bf30a8a150c8c2900d08020fbc4fe83cd15b60fd42a2844b0892031c21a918505422fa45de8b1287eb2d9c73d809d17d90a868558bea845b112c22480c70a8646144d2900d07e2100421a8bf311a640e41f7843517e62d9c1fa83f1089208b420088d31bbe3c041508b0b0e410a865f4840111a609cc150804103761c9c854422d87de10d45f988d316ce2fbc5f58aad0c4e08b281ccb03129140361f28d9c9a8f183c6a381109897398c768499da30a205249ec87f10d21e52494c8cb1339249e49e8e490946146c7128e231896392a116c22d17e1233649388cd125247624f8c90913e13ed691b8bee9a6b34d45f44f9394664742797c179236d39460068fb498db31b47284ec782ea3b1a790c159247120c65c68f2086570cac4184ed1a3be2fba765c771237d383617c91e49a67425c5f74d07966e147a66bcb5919ae2d4a678d00d17d931d61ba91b896131db42c640b9810a02e22f9c27d0be5034e14b80d2959326ac7154a0b861e424a46acb6511a924360b4890c93f726e4768469b97de07f411c46998036005c79343d5937634da130cb7b16d627ac5f88c75217506ae89e8be681df3cbc5f340d197de37446ad40878aea158c84740838ba2309a011c1ab1782008c18983112492374418583db07ba0f8c4928be7013e0a2c68a9009210a183c7068b2d01de190c47788e704c22f9c0d5802306260c449248dd107c22fac041887f10ce2c2481c8d3281070f741ed802306162f9c5969249013e345430780ef0c86239c706898503560c4c1888dd107c62fac1ea869b0d32282c50c833b06a232440688f17010e0f3404187eb01f10f560d58beb01de008c7068983130249245f38bc106260c446e883e1124a409c5f8807b19222b241a88be9162227ec68385bf0c3e225c4428cf113da433c5f94261947a1a145159027136226ec5f88c2723b6174430f835706a216fc0688703079a2fac43486c281df008c7068983130249241ed8be7013e0f8c1459085201206ac5e08313062237441ea83e107ba296c5308a03142228540778b0910fe09841398be917d62c4468385bf110a33c44f68bf3219e0872130cb0910fe2f047c940ef942a280c0118a611c1a26144c1897f130249241f183db17ce027c8048313062237441f083dd192203441e680ef069e285450181ab00460c4c18892491ba20f8c0ca8be90c5a27ec78b826117d63b2c5f840ef958e21fc07786bf0e162fac4f6911ca19f3f945a94f93930a260c4bf8981013e2fac86783cd0c7619042df8bf106ae17441d78f93073615ec5bd8b56a19f2fac361911d0e1627b2765c719243538365f3924900460f6c04f8d150c1e06ac18583dd124a2cb44ba8cbf12ee28444778bc119c63b2a130c37b1e2e0f345f58bf116d63c0a0d5c02306162cc41f183e106260c449248dd11ab60f6c1ee892517ce098404f828b01a248dc80a910f1a2a40241e681ab17d221fc30780ef116a28f42fa90cf0d761c0c3848a1519e511a62348e0d038149267888bea94cf)) (q (ReplayFast.packedGroup 6 0x19045bb88e899d737ac675515f8bea28f44a54f5f883e10445444f4b8a1647b2249c49322c61a8c626915e9817474c71f86a323de38948af4b4f98162d3a418cb8d1061019e0338bf097373dd45cd4f499e963d7a611cf4918452d0e7558b4296773aac59d4927924e3a02081c9270205128e2518e809d07128c7414bd58946040a116c22d17a9477e1168bd6a0cb08b473f4af595ea41925fccaf517f1124e24990648f2305f43c8405f80be4a0a8edcc2724e547465dd926e8073062401c514197864502466c8cd17d1026600680988667167c1994e3d885a38f28b8c91d23a1424e30a91de84c309845f94c6398c645c256ecadd17d534665e08d18948f291c8494fb793623eda86ac30b21a9440e4d291028aff2fb404f857ea16b26c485a4ed19da22fba42cc85917dd2c861b18b20a39f0bd48ed513386ce3a52854c2952151447621e91329e5f473c5f74f218af648520c3c1771e5d051e0c381468ccb05a433244f981aa0c140d4804886531c1c19443fb87f613e21a0c2cb0681035e06b911c9d9705a47904ec782e23b1a482c9052409242e4858eca9ddb05e493c40ef9e3e107c0774eb1920e3ac23c8ce010e3e1e422d3ceed0b4d2d3e6068b4ea4ef2424774527184e649da5a7d271169d4a663ae929796162eec94ac91115dd4a4e20d928ea3a7124c5fc42a1887e0a8274bcbed1d1228d474b4f83823e021407d485d9782219c342885c86cb2ef478941c186ca07020b1d05d15f1051e0b1814698c32fac3208f828977318425d509393021c0453c478f8f1e2fa262ac1a518a90646274819109b912ee8e984ba941b3d948c78a0d11890ee61dc8bf09f4b18ac2c44e0b8b7e424c7054bcb97e62c9494943b987723e925e4cbc917964132949cab51552128456b5039832240e2590c3ef1641456e5f3805922b54a4692a833ea51f2fb45f3809f051634147984a15942a49fa946cbed05163dfc1124f7797ce02fc14590c6822b2f9c05f81148ccb05d43328f768f131e243938b0d08c547061bc85b4955b2fcc5b48d79069232ec556486190c24702928d25112e1237e48388de9fcb46147f24f55920e26e4902406997ce02540348c18805700ac7aa475397ce02fc2c48752a517036c34286288eaf0cec38c8756a513461421f8548a50f2c9c8e55285858a0c0a2e4c5c901120e5a74cc63924c100de19a80371d314a0e1e6806112c224f45f54a7d94fa2a0c4a6528195422a944bd527f8b7e171459891d58c0a33ca195cbed0656475432f527da4da4782724c2f90342392293dc311032543562d18f289953323c3604a4fa1aa32a477c499790fe219c4ad4333882a03641b783e486632fec2d28bfc865b2c6457e8af886530cc419683290666293c4cb52798302355a143cbbb1ec502666e8809880e301c41434993817e2fb414581fd1326027c2b7841b059602ac92a9279067d49865f8926100850a6e14d85b2a4f30484027811ca4c30b1441050b5a16a26949308c269f6f42d44d283b1077a2fc207ac0f51f6d49de0ca8754a4eb274c2ce8b12a4e70ec457580a10af627d28f7ce3714ee47ba938c23b1d811ea658188c90f5145d61419174a4df2e3c2ea88d8a4db093c8298bf28053095415f8748804b009401481bca4c30ee45f8525597da025c9308224a46b1dcc5938af8a45b15ec92a4ce98ede2eec6745029a0522fca829c773178642527aec8eb136521e64768b3110f113e613a858b09f2439a616c367066a274c91a4c23984630b46328f5c81830c340604fc5947a1a145e087d70f86414a4c1c7c3132920be20d809f05a248b23dacaf5179d0cae4c1898106561ed44174ed197863b4242cc68510b1382e2df8fc51c1547966508b3aa09341244c285f123c945a67b2918f22d223128f7ce3f22c5452e51b867f23dd34168a58bec80cf0d9c033471782be05c40ba8716855f0bfc1574b21804633f242ec88f1a09176e1a885db16422b5419a8be90e4e2172935cb6901690d0600f801b068149a65de9110a4cf2e344cf8b5c84ff09fc1468bfe9e6f112421b8f370b81438e5f3841121c53a167428beea0ab17d482a4c2f92222fa45858c2e9c970be47254ead97e61c8c153884110763bec54846258f96189274bce971d59160e585858299ab036c3448cd51e394996488924ca4c72444913516f9ea234d6500916e985f28f42fa827b1a6a30ba930c06b00f20eba92fcb271561497636d908c876f101c1db8c26a383220c42f408386c6020a01ecbe903c600f44374227a3822faa053c0b1014e089a92dcbed0ade337271ccb271c7149666708caca28324448a0406797e2174419f806707310d062e882bd0681495e5818ce8a4ab2e3c66e41c185a2336a05ac57b0ade2d62028c05103c60772058c0b1016a0702929c8692471097612e8be8a4a307444bd524f869235243288822a48f246c923524d94463354510524b8e4a1e4284ec57b2139093e3b98be701aa093c0678a7515d92a2e5f58bf1134a2dac545523b97d213dc91d8be8a4872fc42e88398a477333c66285d1007a340a30cca4b0c3148e631d86c2a41b18ec1a4471b8e36044a879cd3506913c564338bea9d2b154c2da4e4b89ce3a52344c9110d1138f62738e3c849f2f9c06c824f17860c544dc89bb0efa036c78e8a551772246c5928af9160e2fac2e58f14849f) (ReplayFast.packedGroup 6 0x34467508eed1d3d326e50090f498932e3c45d4b119622034c47c450b97e23e3c3a790fa831b142c0c681dc98172c948a0455f8abe15224d0c639134232e2421c8430e3e1fca5eecbc10c3e28825e5cbe70522093c08d4ba79eca463c9144b9b97da20a4903925296ab46749024b1197da2e5c6864acb8482467a14ccbe70532378a3d3c6850f6621a45e087a710bd2b1e20f8de2833b06745114ac19782224a55ac685178212822a5cb690a9524be5f883fd010224ba0a2cf450289278621d89e082272f9c04a8c9b022505167a48144949b107c2088c9c84bb09745f4496586020fac65b425d8e4a09724afc70324a506760ce8965091e257c5c790d90c3d10f621e8686945b487478f49bd97ce02540958409022526762ca84dc93272fc41618553073d25e631a896e925f2fc41618553072d24160bc817d03022ab23a5d18f046d024e5f38093023e1d2a389ca3d160625e2250c9b10941186e586861a84ff2c342748880847f38dc11f871304fd219e4d28b5c90bb0dbc1f591a48e0f2b045f747058e0a1d343838aca8b53266c2d4475f97ce2fb4049875e90670b0c19247e797d213a431547cf964a455a3d1c41f14b63e44438478d924a107c1ed8a1e8f033a5c73a823a8eeb2fa45858a4c8ebf432c60d475997ce0a444de46a186ce2672334cbef0b3e4852316c6b9042233c22ecc7030c761ae227ecb5517cd12d65f48867162112ce1028f0082732fb40fe8be702720a2c2089254894328f475843c597d6272c43f88690fcd0bae84d8ee6859b272c69e42c78b2a38f2106d24917ce0b348c283c5041a2fb40fe82c6841b08341e282cd230a0b1e56488c917e244cc5f9420d878a1cec59888e7171e2ad417582c7058a0b3421f91850002080c10281fd0a62398c7808beb030e23248388d4917e62f2c8dc881b09422c34274887f08ca1c9c3258ae9125e08344bb87a30f190b361e282cd24910f160b4817302ea483a166c2cd11ce2cc41b48bed159224145f88db517e50da65c786a081e30da407843aba3be453c7b28c1e83d707ac25a438997de09ac624895a870b15d4854437f8a1643821a6c75f0eea2fa2183cbe909d23c1213bcaf523de3892128c2d90aee106c1c2423f9c6e302a0a2d0f51736048e6328f588157477c885407d815616942ce807d17e203b64d285d917d5009e5f3809f004d01f6055859d04b609441248c490b4a49b45f384830222106c04f804f183601f47ef8f1706d2203c03f883117d60f3443480ed003e185c31685f717d213a402240ed867e0b2c85a8b5080fb08fc055859d1892092412d8be7013e09449368483009e2fac89a843902ae17441a88c1b0c1e1694076823f0156312412d8be70836027c128926d09062fac21c815706a2183c2d2875904ee2f74165807d216a337a03ec0ab1892096c21c815724da2f9c04f823f0b3a0944241860f06a22fac3ac827717ba0b0460d81232442217478a858f0b2e16948ff8aff20620514393807d0f1e33743e785631e36381c27e84b3069905160a2856324d60c1a0a2c145044903b65f484e90d0a05340dd837f17ce027c5ee838901e603b4160912119bd0e265f3809f17ba0b048ec437f90d228f42fb87d70d7618d43ef8d10828b118c23281451c0d0c1e703846284ef111418340aba4da2fac05581f9189e07ec0fe913517e204567ef811197ce015424140ab97d604445f89135086a26942b78b6b24da2f04864838924ce2a2c5f381151eee106c04f828b105e264c055833f24420dfc1658f010756137c56383c5206a09da088c685047e2fac6da926d17ce106c04f828b0222009c60d860f013e2f049368287240624443b985cb17d248d41968195160e2b1c43f8273174e217c3348897127e28f4765857b016a1c3494187f10d7d19a620d928d015619ac03a8f9887132f044d2868514590c1e3428bc10c5a28f431a8fe6822b2f9c20d8114847f2fac11f9149060e168c9368bc10cd22fa43429067032a21a468a8dd10ee620ca11fd14906160c1c2d1836324fa294420690d5178236d4833866917d247cc43f9201047e004c04e837b231a0e242f58c27075e23bc2bd8781125108fe183823f048a1034936914906c62f046da8be71a2a4214241809f10623f7c3078b5106a21dcc91b514997d60c2c1838bf1146e26943348be9032a49cc5b58e4f17822d4c02190ce860f168c3348be9032a0c1c8a48be6a50b2fac5f8864116d617c407c4307860e2f9a941cbbb16a226e430f8fb593321632183cbeb03f607e43348be9032a168c06c8d1514ea3ed47ef9285060d19a6585891b164e19a268ac40d17ce027c02a8d14a31b0d8c206809d03f60dec1e686bb17ce463450e8a1924f320c45a8527389d249be1438be88c331f7c30c833a809706a4025518d97ce106c1458e63004d36d60fe8fe484ff454c748906484ef09dc6da827f083229c2867c59d086a13724f9c1fd13e52c56393872517e6154c4e7425d97d22c5412e502b8eda40aa555cbe70242433a362caab231a1b1257acaf522c61a8c62687b4a42b2fbc06c82910c5148167398beb063a2cec51a8e8b229d2b063428ac0a2bb27b43658b589e6b2f9c14c8f349f172fc41b18834815f45740578f8a9c4321dc710429b883a0a6a23fc05908fd0c9e1938d4891bf296c46f438187023c0474251d397d6))) (q (q (ReplayFast.packedGroup 6 0x3a82002c869005a1a140118005085a2fcc5e08229137626e467f890b132a1eac42f4005800a2fc4011802d226a031c011802d000a2fc489a843517e62dac4d28f19170e1a1443483030c8228dc90488d1214a20dc11a82f106921c8c756848c800b1dec5e08037005a3b440118685000a017c03d806117e62bfc4dd8f55181501865f380bf05122fa413981a118ee10dc21c8a751f62062c0d58a851f4a1e3422891fe80bf3b445f4800504e600dc89a8bc1005a1a1401181a117da3a746248b8f16f62fcc893824f18ee1f9c00c85d1106a30741f784531de203cc0ce8758800b3b440028bed00be2f9c04f8289178200dc3428023147a01840348a3d000a2fb45f3809f005a3b4407a82890f4e21a401180370b962f0434281a10b46092412d858f04be1314053915b20422ee448386db091e03bc1b2922b24d602d40d58bf316ca29d440783cd0d7e04d41134069947a00145f68be7013e00b476880f5051221a45e0803717d21a1401181a1049e31dc21b9021120e48ac60c8027035629d46e8880f04da45d441883cd04ea2d4430b86bf0bee04dc0968871216a158c0438bff20f2043a030cbf316d249ac7038091120e48ac3359151021a0b7c227844c80bf49b48ad400597822e3c8938be71da200b4034805f12ca1b6c0118bc1171e449c5f38ed1005a00dc6248bf308723cdc5f4824f00d204cc19a81a1226a3a745bd80611f820f34148809b0b9a31dc5b28f1310d2172c342841f199627fc7e68c19214a1aec35f85f7025a1c343818df9000a2c7c1d8834911de1b3a113cbe7083e332c4ff8fcd18321aec35f870d0bee04dc1ae8b1f1bf22ffc2b18f0480c30914030923b073101a65f3802d004600dc5e08c4917e610e4768824f171e3cdc89387a710d21a1451e8907245601a403e809f201206ac4af8dd1066a203c1e690a5166649145928eef179501a6768802d0d0a00dc74e8bc1171e31245f989070b9a2d943d385cb00d23b445f38291049e3dfc23f406980d217344838bc114aa2c944268adf15fa21844f640698b8a197c19588830e662e6c2df405f805a134c011403797d200dc7688023005a15148c2901317cd00de01b8ed117da0a245e08023005a1514224844b0a8614dc3428be70272398c04f8d0506c900de011802d086a2fcc5b490c9137621a45e08ed1034246143d385450892112c2a1853717d21a145f382911cc633ec1e2829909de00dc09983352366173404d83cd00be089c858891d0e4e01a45188a4113fe3594193898f0b89043e09d810e86cb241c51e8a23145a3f342e8432792de20ac4128ddb064e40c46a9406997ce2fa4039922b0bee01a44389190853310d451e8bf3160634ac4888d12844325cc66589768047450c01141d797e226943a2413380a63852084c26f096102662588f1680471a140168ed11f8a02645f88be7004644d47ca877b17d103d62888384816313942ab83ff0b5d02667e28be7004602645908bc10af202c40168bf31da23f1403e8bc100460a241278aab17ce0264590857918a6246c04f922103422fa43f384e90be61e9c2e88b251e0a021c07a80ee81333b4401685a3178202642bc80b081333b440168bf31f8a21a412d82490b46008c5f38bc1049e06845f487e709d233049098c5301de02647d282b11df9008e5458022809b01347a540b18da20422011c7a7004600b45f980b11f8a3b4412789b9137636d403e877d0b961cb2058c02d1da22fcc7e2807d164a26e448d8eca804700b47688bf30266246c3d38fc517ce2f041278a4d0532008c0ed849c80472fcc127891b17822f9c52682990512009c6da807d17d213a401181d71ee20684592809f17820a241b1836516a2338c9168f050442091405885d0893b2fcc7e28ed1005a2f0448d886900463dc424e876480472fcc27481a109ba008c3b34133805a3b445f985a31f8a36d403e824f0b9604cc4dd89b90efa1cb2099c5a30ecd04264dd8bc1123a1d8204cc92517e62fa46608be7013e0a2451e8f1f24563f340d585d1184e042419a809900fe0f3409982c1027644b23b3cbc124251cb6592891b0f4e2f040778a3d206a2ee446a832d12be2f74386872d195217c45e547658d0a1d9c61747618d0a26ec4dc861f0ec21ecc3b28fce833b241c2e68bc10ee6446c430832d0b962d9453389ed0fc628bc0ce4fc597823c8e5f68e758d0a21a473a403797ce11fc04d80369e2f0fdc4c94e05813611fa57cc88f1f89213651e8bc115f23c5c4268e049e2f344c57c8bcb109a2e6a765cecb178221a44dd8a110c3e1df42e2872d24822be224ec4e7217504ce5f4833f197a3c5a096cbe9049e2f9c0998291245604b4791833e825b2f9c04a812d022d0dfe2168577059e12741bf50c59e7a3d445009118a06b1e9c3404ed18ee63b42221ca33088540c62e28b1f0fc53f9e7a2916e883b0b1418d429d883a0a727d3c14d1921319e5f984e918cd299e48385cb1d3a2d945334f77a31e1c2411b4f47881a0bdc86f4f1b964e46a278bc02b1a051c266e387091b893c5658387e2979716fc87b834882672f9c02681331795326e7a891bb19353c1691190c49dcf17144bb841f22e53ac66e88d169d431c246544e758ee6443271ecbf11e1a2fa4139818900323e9c6f890b70771381e62991389a6b3d1c69a49199402246268ac4bb1749) (ReplayFast.packedGroup 6 0x45b2202c4091ed50e0e20283828aaf2444585915e82632c2c2ab9296825f410c82288a922aa12f409781308ef712c478b890c892716743bd435b892639f46cd8e93063a2cec688835a8f130b2c85a477d97ce0a440678e048ef710d472446899aba1a223b5c0d502211da64cf8b5a8ecf128c16f47658d0a45aa1f3cb27122228f48ca924d0cfe459a1f2c7890f1d0e0e1f383e487030e0c1c04763a04631fc19383028c7f19fc31f476181b221723acc75d10ea1f24079413182622ffa358c7010d610eae71b8be91c4a1ed41d547459cc6009a396cb0d213d1c164848cf68757453c74883aa8db334d47cb42d5a0362fcc816918305a91b5e160802c8d4b2f9c14580d9210919be8c784ba8757366c1d5914e8607413c18145d786c6168c4b243ab9b96477c1d5817f118911fe4708e38889f2cb448d8bbb160a199a1e5cf5112310d6e46291de86630a6c825833085e7239c164cb3106d10b064d88bbb109104ae04f8fbd08124024013812b22a90aa651e902106c909de5fc827684133f443ab41cf93722bfa0e2cb2717e62da4581909519d21ddc6694163960a47f2034c163137226ec48d806903172fcc5dd8b0321e1058e23f806901272fcc5dd8afe80d301a40b18c2880d311fc69c844f17de021c23f920302c6113c5f7858304e606243aa8069005a136c0c54069889e2fbc0b1858304e60624144826b03f22fc403483bd012e2c9448d8bbb1ba203c415c8c1d213a488c0494069889e2fbc0438069205a280423f835b17f2113c5f7816324062fc403d8f8f0b062eec8fd8f511f960a2413981891d6e1d541358e7303f2128c0e28e25003218ac6f38af522aa174473e823b169e3b0461a873d041200cc681802d09b6073c746420997e20b047c79203164a246c19a80f1059230745bd909d1d3a0eb474582091d263a7c18e8c9b0552136c26982b285ab40dc18142a9a0ae302415441c5889e2fbc2c1818902c609cc3aa847f17e22c945dd922f1eb6136c3b1876b19a61c845b481c50317062c5f341c5889e2fbc0b1858304e60624144826b03f22fc403d83350bae2aaa034c44f17de01a4043c0bf17cd01a65f88583177647ec592891b089e2fbc0b1828904e606240348033038a3d8c00c8de70ba2214c1bf82cf05820bcc60489871c7a4a0473c8ac680d3113c5f785830312058c13987550aee01a45f8807b177647ec592891b066a03c416a819309b619bc60480190c5638f419f83cb154a1e8c4c380868b5f0cd407890a088a32664535435b86b611442a1cbf107de150a1adc47f1a720d6a228c47f1a710d6e2c18bbb23f62c942278bef02c60a241398189186641fc2cc8591237a2fc41f7890921de32c400c862b007239347c583cd16f6155466b8f0d16362c1c1ad83d79ba20b241eb808308a2100c85543d785920ac41eb808286b7113c156cbef04e606240198a851a061c9c84787f50fee0d6c15686ca824b04945f3416388fe2fb4367847f17da058c5dd85f30d4a2e3c85b8b5916f6113c5f783b9003a16ba367cbf30d572da474e46a58b0611fc5f68bbb0be624445c790b716b22dec1dc844f0c372fbc1398189050e37c413f862a8c2f20b47a0416397da440c5f8847f0b062fb45dd844f17de06241398b8f11762fcc0b18019216e2d645bd91fb0c5620d41f78b5123fe26e44dd8be7017e113c5f78583031247ec315827300320cfc1aa89091d0e107c8828d7724fd0c0e1818ea282c72c2c0b142a9a0363e8c3a782a88be72dac2e6cb8f10cd16c6302826c8b5f2f9c05f85890eb1160e5f48579977627c2198cba305320cc22bacbe910ee03ca2b6cff50121058e5dd91d10baa2c940ac876b02c513965c884e48aaf1d8c7ea454397e20d8c6f7451b9616333444044e5977626c45a842a998760aa2262c8ef055d040e5e48102821b043418e44439bf6110a1f8c3091a510bf61f882fd07c912765b59266891b209c3fe447f889e2f9c6a5926e88a72c2c3c542a9987e0aa2227cab50009113659688de887b214c80e42a99ac60aa2219cc5f06061ab481642f5a0460bd21eacf51140230d2154cc571fae0aa48898bfd209e2f8414c43c59f7e240a1c2cc7d20990cae7a78c5a864f3d3c81e43039f5e316a17acfaf20790bc65ea8c0e85bf2f5460642a9a1122f8a14dd08917e90a6684482a882072e84493851b1c7e1ed43518e7d140a3b0466890f51f5a3f0c7eb8faf20763a4c18e8f451eb23dbc7cb8fab1f7e3f4c811903720a22e8c36b8103181a3e6c611873d187630fc62f8a4905321b6485e429997ee300c14c90570b4a2f1a14cc2991ef6387c7308ec91d4e402c46b8d4d08ae23ec5e69059053641d447f906a85371da484042998532422c355909885331f6c851856d21721a948564149829237f2049d0c7012509b665f8ee684c33174782425f9eba0cea12dc17319d509266429284830306043c8403980722fa2122c84317d508b64d08bf0845319fc1ea422789d2186a0f5c42d1c9506765b482608163163c058404b861e012a09bc575053504d627881ea821b0434116412d85ea0702087c18f2239043657a90648127418c049841f242103ce2c18be881df37ec6c140c797da2e5c58840a789ee20ca048cf3d1fcd021e2e287b712f501a60fc84331981018621e8bf280bf16c48f440379ca21c0438240238be2)) (q (ReplayFast.packedGroup 6 0x188c7d18db117ce3f2c5008f5117d63cf41c0810304922cc45f58235070203e45f38bef032a4614608887f120e28f45b49049059a2fb492d8db514721cfc4828ef522f6447a081d185041a03e45f98103230a2fcc21a8907147a188c4f78bed0e761a842bd855309d20d9c5988bef032a2f9c1488d5d0d12473494580d51d1e3c7c91587a912ce1e9410085db0c3d040e739843509d21a844f78e3704ee15ec5f68e890ada1cec51a8bf30aa6406c3a78b31205a366c2f9820923521e147c78df31c4a45e45d390230faa040a166cb69171e0b32124c235147a2fac2b48249046a241c51e86230ad22fbc5f38beb070246140ca8c1110fe03e41b386a125122fcc245861916f61052245cbef17da496c04f828b1ab228e40b291cd01aa48ac7834381846a241c77f424997d204c41358bf30d423cb2098c9070aae32c40988957193903e65f38bef032a4614608887f120e24fc51e8bf10c8226945b58ea51f263c0c836824901f228e43448b2d052e1ae45f68735230d08d65f5823500520e044348e6d08a22da438281d70e2e0834105c905108e3f94105445197e61c1c888859f086a0f942b78fe50bc215221f2cbed111e38221c0cbeb046a0bae4348e6d0e0e1a14888859f22862fcc21a8f230ade3f942a48bf116f6190452589a5237e42940a0420b97da18841058e7a846b2fac5f7859f05d611445f488770c3a2f9c742834d08f200a42288be917d60bac30e826b17e62f9c5f7859f1d0a0d341c08db504d62fcc21a8be90bea21dc5988bf10c82292c4d28b6b21b632e41748e4f104208d470088cd06920f940c385292331114622882eb97de167c5f58bed09160bac7048297214e46b4314895b069a1d5a175cbed171e00a45988beb05d60e0e31f88de85d71eac2e685ad17d62fb45c78bef0b3e1cec1c1848b086a13a45988379235a36742df82eb0f3e1ea440a47ab97d2241c71447a98f0a09548d78353077a48a23cfcbf10be517365f68bef0b5a167c89991c117e22dec2e6475790fe11e231fcbed0ca220a467845ad97da2fcc91f848b17d62fcc5f7826b032a2da45f6859f17ce036449e841489172fb4596848b17d618745f48bef0b3e2fb48d685ad192e00b22d6c0291212489c5f98beb17de167c89985ac89171cec245802c8b5b24245f88641149626945b5802d1a8616b2175cbed171e1cec17587850be2242453e4619a47e2fca2f0cbf116f646d229fce63052231121facfa30e9e2e22014c3f517d618642f08beb005226945f983f516d6292c320904111a621a434289cd0a7d178643487730e0e01f453543f58052292c5f5864107ea2fa443b863f166617821fac02917d60fd424e453f97e636dc4888d2e87eb00a430c856f1f1a0fd430c8451a32e2f9a1fad0c122b219fc5f3919b013e14fc8c283a907ea114230ccbed17d600a42f945e197d23b1c2fa8b0b0c310cce0c78c6c847f366c13b823f22a603ce6e38dc51eca1c0c60f402997e203cc014862d01e646140148333147a2fac788826b032a28e40f4c7d7034f244484a893f133100a64888bf10f1e2fcc2a980f3086a2fb45f5866517de16741998a3d127e00a40ca834d034e06a45f4857310ee17d440a84790af616d43cf86830da21d5c30f88c116ba0d2470085e107ca1fc416281e91af9114e5f485f520aa114a3cfcbe910ee24fc51e87d70cf900a6199893f01e62fb43328bef0b3a28f43cf928b17ce0a5c14880290f1e2fcc3328bef17e203cc2ce913280531be49438b8f0e762c9c56f802913311e7e199878f17e619945f78bed01e61e6e2ce8a3d17e2288c5108c53102a25a488b478f97d61dd65f687139fe642543bb920a8cfb2fa44ec8c2e8ccb2fb48e48bea866703cc5f88beb0b360ccc5f3866501e62fc41998669a0a618b2332d01504d618b67f28bf28abf15342af433381e62fc45f5833317cd16d65f6863b105218b21c1cbed1052426c46d91ac86672fb4699926f17da166c185836f01b20ccc1f68383032a45d449e85b506160dbc2cd8815086a137c48645b597e62da423ad23f082b272c389427b97de223c42c426b9c422fa212ecbe90bea21dc12e87a913b1068e31a867c81e703cc01641618f4a05846ba40f3882a03cc51e8911249a19fc5f3841b19aa2fc49318bf30aa649dc5f78beb03460a2c8cd853d0a662204396826b01e6068c9318bf30e5a33545f3927723362fbc299853d0516106c5f88553100209ea135c3e7171a29ac59384510ebe1de433288eb04d60b144a08ab3155221fc61c92290e623de402785d908e9105694c8be884f72f9c16c809f004e0ed20d1c0f3122226c464e8a5d14a62fac46a8bed172222040c0cafd1aca278c67840f3a4ee2fbc2cf80f314d61de47428be681e72fac5f68b9101e649dc0d18bed17de167c5f8836f24c62fcc2a991ad04f616d494340f397d221dc2fa875d161606040798775122228f43a090550f361e7c927427ba4ee2fbc2cf8bed034646b45c88beb17e20dbc9318cb504f646548d48eeb1aaa352213dcbf317e23a520d1d27717de2fac0d1827b24ee2fbc0c4866884f72fa443b85f5161609ec5f3903f082a0364488805908ea28f42ec878e834749dc5f781a30cd319a45f347a78fba2fc23c8c4210e251e3e82a90f28f1b1ea419d478b9f0a2aba026c017009912f681984bd096e) (ReplayFast.packedGroup 6 0x8de6cd8af51cfa3a4c8a28b431eee477a02cc05917d5069e49686a880b300a402c920282af034c678407f8c1e176408d4059977601645f3809f02ae241c51e8bef00fe2fa443b85f503462cc47e886d10c3e0cec9078a4d062a239c6a390e5030e25dc2ec892d0ca901fe02c8bef17ce055c4838a3d0ada00a48fd802d043201fc13b893f14421f5c511823714c22954167805917ce00b413b81a6859f03540678a75147a4084483922b1662027c46a88bf1332187c58e858d06a21cdc2ed915d0e4e398c5bd909d10e61914405914d0cd60e04477878a84ef2fbc2d19014846f28f4483902117ce48ac5988bef013e0a2c1c48d4721ca009c43f8023054a20c45e583570e620d942e88577138a2aa203fc02902ae01645f78be7051600b410c874f1b6228047a88fa30ada3adc79e8bf901b613d41c485a30b1e165c7b3826f1ce63f2c7c784a30ece380c61a873d187604ac03f8e3704ee08ec73e8ec1218a358c7eb8b9f046e3adc5f7802d00b22f9c14580db1ce601fc2b684f50b1e165c1c4826f025600a40ab85a31f9621fc10c842d059e19fc3418907147a2da43558f550afe0cec4b0871d0c761a7c4568eed1c150b3e80d8c81045508de81681a72036444c1818287206e389481187b51be603cc048422b8aee1d3c7d18f671f1e366c5fc84a304ee08ec76090c51ac63d445008f3d0ece380c61a873d18763f5c5cf8e7d1c6e2f9c04f8db1120e0a1c71287b501e602446f99023064e0c0c63f8b7918e22e940f18209067e08cc1aa8f65221612ec1d58dcb1d1649fc5078f12841336c45f386990cdd078e16788dd18d219aa079cd9b01e501fe5f7856d00b2036c01684f50b1e165c5f3828b071209bc095802902ae1a0c75b8e730b463f2c43f867f043247ec6d88fa303c62f9c04f828b0aee3f8c0b38d17045610b41bf922d009a1aac7868807216e3ae42e8807500fe1e0c2d741e383c62cc44838a3d16d21aac7aa904906761cdc4b0871d16b245ec31d88ad1e423bb41a441e38e9e3d9c7c78f5114023cf46cd8bf90ece380c61a873d1876406c61f902d1bda128c5988907050e389457a823b1cfa3b048628d631fae444c1819037204637cc0488b5511fa371c6e2918f0e121c0c11b831d1d263a2c5c782f31aee0822095cbe7051604aa0d3cf55034d00de01b8ca90be2078a152c63b0e061afa0abd26f00b215b401482a517ce00b41ef8bef177608648338a3d0fae065404f841b0516244449f8a2113321e241c780cf01aa398c53a90dd02ae17ac2228ca90c1e1c6a1c7cbef09d22eec20d828b188a0e246f1826f0c1e11141c743df8ada00b42748bef005201645f38bbb0516036c341867f09ea0e241378219071f09442cb858f013e0a2c60d81110836009c59384d307be106c3558b8f0e763c4c8f390b7156243741d884bd071e3f021efc3df0af62d4462989b90c3e266429f87370b1a2ac439384bd0c890f7e20d8d050ebe3e6433541e3995217dc3a691830c76078c8c986be854b01645f78029081a2eec5f39015013e168c1ef8ffd14d61dbc352861f24f2169a10ccf6717e1016602c816197d2173c2fa887717da28f448884530eba18ec2da85750d722e045c586b080b32eec014805901f32fb45c7890711aa22fc74e8b6116a226e44dd861f133235dc58e913b0fd63bac678889f111245743f1927f0432291a075cbed171e3a745f3843914ea398c1a581611aea2364050858d0fd6468202cc56d005a13a45f7819500522fb47d18a3d1d6e3cf46cd8bf91776122c1438b27171e1cec8818e2516a22fc47c78af5137226ec3a790671d06266474b8ec117ce36c40758be708362eec5c78b51137626e44cc910317e2479c85b873b164e13a45f78195147a01643be80f900de188483384e9085a32040a382a51cc61732310c6f9156222fc4b488d921ba1a2c2c680d500961054393903309a61912075ce370f6a08fc8d38f45028a358c2f086f9156236b414b8621117e25a446c868b06a2163406d928b1de61c9c1c4858f0b2e134c07586451e7212f2310cbef0b4646b22f0cbf10e9e3e8c7c78eb71e7a3a245fc8bed146a0bc47018e2515ea3a0c74b8ec118461cf461d901b1f76106c85b84e917de1ab421691f31902170c1528fcb1ce61a648c78fd7141212ec638907716f237cc3b145cd80963f7a245cbed16d23fcc245868319a516b65dd8ffd171e29ac3b788d88227406c81691131bfe0b5481b81770be20c0c85981130e52036c65440f997de168c90a40f381f203cc5aa45a78b4e2fc22d5c76f0b5515b601485579776071229fcbe70836027c1458b69067649ac2e083511e4a20c4168874489eb2fbc06d90be89172fb451e8bbb1222235458188bb1a26122c5c08b8b0bd61ddc1738ca917ce495c4918b1d1a921c3420d860f0f621eb4685905a89172da47f98cd2882b383c945421b85ce086a1c0c17702fe447a124cb25179508d65938dac8437086c689834884130d245e587af1c2500a65dd80288403418431d8fe08263442c2688bc4821b14fc5f7410387da09d427a40f996aa29dc2688e25021900a65f58235147a241c5f3893f005221a4918868517e21f5c774890b1e222be45f6925b1b6a1cfc4ca8bf2805308d40148907127e2fac07c8be9026208343688fd1067503e611a8029120e24fc1248eb7147a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68c229863b0b6a272c35c83170e82146c3808b2b175a3002024cbf100622fbc069808f17ce2fac01481fd17da0b4c4888a3d0092034c5f5802917de07f42a58bec80932fcc5c88049232a2c9c08981fd17da0b4c8ca8999164e2e4431f841b01b227844e9834b00aa29ac5f280c71e362bcc5db8bad1426279c088411387ce044c47c89dd13c6279c513868317c9044e5d68bb717da0b4c8ca8999164e18fc8988f1b15e6279c4ef811193aa0d2457e8cf106523592024c1fd17da2e4448888d513622eec0248c9d11022974529818080932eec5f9842f05b215a42a9841b040a351406c89e113a6401c39680491002443c04a83b481a72fbc0698be7240600c45f88b270836027c01481f9189e24445dd84291ffa1dbc494812e81a7023c2728bec811f00c4016408d9c4a36c46cd8e37075608248bb403197d600c4028cbef1da100c60468031005201440fe8bed040a2fc45f58be705a603ac0008f0100522fac0fe8bed05a603ac51e8ec717d2478c162808f232a2fa45f588770052244451e8bf30aa610d42fa8203040a0c2406983351cc60124229875d06aa10f2075cbeb1d8e2fa443b8c7b0cf9034e1b98430811f2fac01481fd17da28f4169825c811b00c402880290406081418481fd17da31445f88beb032a023421a84e900c60fc426f90cf166e143c39d919517ce0b4c8e4899901a60c2404740d3a36e44c466188ef01a60a5c5f383351cc601547ed80490cc246e49148275036a1ca4322840b0f25034e1b98cc6811f2c0c04740a58142417a047ca3d1fe6023c1a5805501aa386c3c6408f8ae60cd4000912f205e0b14191403180a200a41018205061207f45f68bf117d628f41b3808d086a154c8338fdf1e020d2c0188be90bea21dc58581a304d6192c393871f0e321f7c19d894904360afc16280db08ca2f9c024841b00aa01b48198853195a2c9a018c029040a080c7ef834b20ce3c046288435061207f45f68beb09d2018c0c88b370e762f9c20d80551fb600c41b3853900de2e3c8a69229156102360288bf300520196101820503fa2fb45f5891b0c322c0c0328a3d17763fcc30f879121e2096c464895480df3fcc905406586961074191405180a2480a031c4e9085a3a6a028c08d17e22fac5f3805100c63c42028cbeb00a20582031d0670052313c0fc81fb1cc60452028c05117d604447888195011a13a45f686ab20361cec5c78e891b362fe451a82f117ce106c5f890670e9e3e8c51e8fcb1f1e3cf45dd89112392235459382871e361f0c75b8db1156238942e58b511e1a380c57a89b91d061e044cc8ec1065a308c39e8c3b187e01bc196802917da2e3c5f8912723ce1be45f588d500260194031877d07624a1c1df8297113e2224779870d22ba26044b48a7880df08d40378513099238dc94391790f6a0a5c44f87d5047e46c48d38bab1e8a051419e88bf20ee046c86e8df31fae03540249023022501be5f68b8f17762fac5a880291e1a449c39d8b271562479c1438f11032a13a43559067046a029412b824309a645e4047841b00aa01240378251067d02965dd891117da2e3c5f58b511372266419680290b963a7446a8f11083628f40758191250e029453a8297113e398c779834b00aa386c70c870d248a034c35c87ed234109460a88468846b0c3c047c8bf21b901465f88beb17da1aac046842d190214247888195171e2f9c20d90671f1e00a479e8d9b17f22eec8e482871d6e36c471291271e1a2bd42e18e830f023ae47608e731cfa469c7a281450236178471b82910efa01440478e631fbe0c24024408d97d62fcc0468be717d62fcc7888bf10916106c5f58b690052313c0fc809f0b8215ec097c66b05a2374473180551bc5046e7d1874f1ac5045e5f38fbd22560a1409781168223480c18e8bf317d604443428bc110d23c4403e8bed221a1db43b8924482232fbc08d8bf1063a2fcc83380291ba2037c627811082372fc418e8bf304a22fbc8338bed171e168c2068a3d06162fac5dd8911164e058481291a9032a172c7898be705b626ec50c8a1101b226646468b1d01d608d414b91b910fe046c5f588d5054a008c3868349195217ac6bb411b9de6046c1a8860f1a024912075cd290efa03aa128cbef17d647cc5f3825102c10c765f581cf96d22eec5818911039e2d4c4dd90f0811b2eec04642cf920e28f45dd8b03117e1bdc3e1876f1332187c83488c9193a254c50d40599f46142a014c05924ee01645f591c900522fac02c8bc10d0a0b3c5f38bf308f6093c51e8bed05160c7448386db12162f7420f8ac7013e4394307831500462cc4584871517950c760148beb00b22f04342847b00fa2fca167c05917d6472402c8685178200a45f5847b17e6093c51e8bed059e2ad402c42cf80fa241c7c88be70822351c5458be7000a2fb41678b31063900a602c8be700522fac434835b120e2be21adc685178211ec51e87d717da49ac66e873f120e242c4c1402997ce0164342802917822fac434835b205644343b8861f15fd0d6e3428bc108f6075c5f6926b156a10441b1809f10e22fb4208828b0d4a3414948431d88220364145831506c6045c352802310622f2c1ab8cb30ba22714565431592be045a167c57701b2341445041378a1e04da13bce8b1b36389457a8e7d1d262fb45f4831d23ca0d6c47e817b0e95) (ReplayFast.packedGroup 6 0x64651b8beb0c821fd490490a5235506360ea8ae682cf0de409c8dcc827b04f4053416197da0a2c04f844110ca398a06bc87701ad04ce78081ea826331ec094c5e91a4103ce17c91f481d7035409940d99f720f2a06bc7cb0bde492a015ceb117d900a643b85f5147a068a010c021156a00ac5f5802110d200a434280d7178644da06bc0210cc902468e48bec805700845f588690056035c5f580911e21035e5f8864116d60a7a048cbeb004200ac04783e506ae242c3428a3d01222f9c1b186a517821744494917c8123241c5ee408f8e2a2c22015cbeb00563c42018c60f158d00ae0108beb10d22ef4484877311aa00ac5f6832d011e00845f58be7013e00a43b980311212093412c841121c6351c51e91c5109e0c540118248811f2ee436d912914aa172c4428c0080572ef473a402197d6023c06b802917d600c40158021011e02440bb40d797d221dc70b409197de07f45f6923f17e62e4416085450a8e209c101820518a23244106819514b61cbc8468cf11162195c43f8d77237e0d2c3098bf12432274a047c031004211345f7802900562fac0fe802117da2e4431f40758c763bda010cbbb005a00a45f7802b03fa2fb45f585f3005600c41068beb00422fa42fa8877147a068c075402197e200c45f58029005600845f34053831a141c258402197de07f45f6873b120e28f40ca820d171e15142a3853918a23d8c45f805304fe01bc04785390a8e2fbc628827f03fa2fb439d8195041a1514298820500ea24fc4cc833b2276176c393801101aa1914330849908e211dc854819115d6008425882750375023e37c8f1b0f0a23bc7ce83bd24520d4c6a48cf101420ea420f8411149a48ac3188b4901b635dc906918880eb13a45f78195040a080c2a285470a7214c40fe8bed18a2324406c8411041a49ec08190cf0cc245344e984fb0a0e035c578910f014208a48174053917e28f448488d517e618645b48b031fe611d43c8833b0c3e21cc4648f3b0e862542015c03117de00ac0988bbb009a168c0bb404d947a19b2015cbeb1a7200b42c18bef0262168c7e58bf10e9e3e8c7c7803114023d4475b8f3d1b362fe401481611ce61d9c7018c350e7a30ec0d7901b187e2fcc2518bbb120e28f43e18db117ce165c2c782530486095c1258beb11aa15e445f8e250b962bd411d8ec1218a358c7eb802b0262132c26d84d317e62fbc0148e7317ce027c0fc85a3120e165c2c7825304ae092c75b8577034e32040c981e302ce374402681ab0f06014c2e8833f0812077403a81290292423a015d02d2226317c07980911be6408c6ff90370536023c5fe9043208a22a40958299097213040f88ba3036a241c8219045158a04ac56784bf06b207843f18d0324fe00ac45e41b585de38dc68a805881e7366c7128af51cfa2fac13b80f3171e3c6c17988fd1aee23120d7cbef0262168c167418d890a1204575413197d634e409882c1005a160c5f8874f1f463e3c0188a011ea23adc79e8d9b17f22fbc01481611ce61d9c7018c350e7a30ec25181f9189e04c46d88be71f962fac5dd8579059e0714712901b15ea30fc11d8e7d1d82431408d8fd7036a2fbc01481611ce6366c01881310af2389457a8e7d17d62eec0e284e9120e24fc16788bf032a2cc40fd81f9189e3e8c6d88be71f962fc475b8ded03b62f9c5f780f509d2065404f857702ce078c216804d19020cfc2e88d270b5e398c02982650cc206344de8275035e48f20edc1db1be60244079827711fa2e3c1798dc71b8a1c248d48d771185076e0988fcb17e200c47c78eb71b362fe45f7802902c239cc25185791c4a2bd411d8ec1218a046c7eb874f1f4628047a88f3d0ece380c61a873d18760b3c80d8c3f17d62eec0e2902d222610cc483893f117e2f9c04f81fb1b62408c6ff90370536023c5fd9043208a0a645678acd097e13045d18a0d1f720bbc47e8059174a442c8a78e8b042a2e3c17982c90e7649148938f0d1332488c56a85db0ba21c9c06a8f390f0506d671b87b501e602446f99023064e37fc219829b17f60a645d181a7205a0bbc81b8059011e2e948219045041212fc2608acf159a08cc5068de0834f00c4167901b120e2eec49f8beb038a2f9c04f8a3d1f961ab42bb842d190208ac3eb902106ca48ac4cc880b189506065b485c0826304c49014177965a242452d8bbb094219fc57b916711ca069c4d7413197ce241c51e857902c204c45f58b6916062cb445f8ce919a504c60168bf10e9e3e8c7c7803114023d4475b8f3d17f2389457a8e8305be380c61a873d18762fbc0148e7304763b048628d6320363eec5f9809f03f607e4627841101b22fa41b18beb192213a45dd8db10d4a13f48718c67205a0604745827701223e5c1fa8fab222604c454381db036904c60468ba518e20f148118dff05aa05e40bb8a15004502366d883ab1c6e38945f48d9b011a1c2409841b594ea47aa0c0c21523321be20b0c03117d62eec07c408f86560cc2018c03117d6023c7684031811e00a45f58031025f47244f98bec822b1dac5f3408f80522fbc0478beb0062044e0fe8d3882230d9c10289d3202e0b4466340d391de1b12063cbed0e762e4c44f8254811f2fac018804997da440a018c049006249a2024c03100522fbc06981fd00922fa45f5875d0aea1f3443b85f50eb23b1c5f68a3d1222)) (q (ReplayFast.packedGroup 6 0x1c9c2108635045243345678349026e2ba2084cfd116621cec5f5887701c200840848b150fea18d40634137900636aa084cbeb10ee2fc416786410fea1c6419d88e720f504065f58b6917d6010c02d810110ee1c943fa86350282032c0708021040a2fac43b807523a62fc439d8545171e04b40848133026d05067e880c682032fac5b481010086016c5f585690af621dc39287f50c761cec09bc75d164e2c1406b8fe082130cac5f541018086474c5f88beb16d203843508beb10ee1c943fa863b0655031e070820d2449016e5f58f11164e010c3ae8bed0ade2f9c04f81fd051623d477c822517d621dc070844f17e61a845f88a370c822dac4d2824502821fcc38c830e80872fac09b91c90212016c0708beb026e06d45f4804317e610d45f381a723ce040202ed10317e1010e5f4802101c2016c5f58137036a2fbc5938195021215a42b2855d0ade15ec39d84ef1bbe497c47782e5157e010c1fd8be7083600bc08084490896132441c8e63239a026c3308297068641cc293896b03ed010e5f58ff30af61cec92f8be90042038417c81b517de2c9c0ca84ef17e206ac51b864118f62f9c017805d17d63fcc0d58c7b17e22ddc3208a37156e03840219261058a269c3bf889b133206440d7887310fa338406389f680bb1374224844b0a6a20e4731834f00ba06da080cbef004200bc20d83fb01c203de0ca85650aba0be4277812d09ba34944e98c1104de243407b84b120e60fdc21580fd020218a2084c13717d6472410040899072479c8b0406d832a0be4277812d09ba34944e9850f23ce30440848aea80bb2fbc608862900e60a5c0c1906e80b704dc5f591c9040215a42b2802117d2069c5f783fb01c206541b381370e762fac0da84ef17ce0b845f984350aa60b0c883868706aa08142ca899d0f0e050c6838523011601742e483f7121a09bc141866101aa411c1d283a1074e0e6411e808900b601b21aac5690aca15ec0108bef07f6038419ec19506ce304413791030f0a12dc3bd420180422fa40d38bef07f603840ca836717d604dc0da84ef17ce0b845f986a1086a154c161820504062674869859504020cc616488ef1f3a411c27c85d085c32fac09b806f917e01ba100c0e117de0654010844104020b76731866084f72fac7f980e1041a05be5c7806f247e31ec03a8777035e05ba123c9a524c1069e09b819397e22fac8814107a4c226a45f58bf116ee19046768bef03563fcc63d8a3701c2406493082c5134e1dfc0d38999020e06bc0c98aea84030384029c4fb00a505be670847f069104de0708beb026e059e2ce85a117de1a144348bef0ee6215a09bcbeb026e21a434280e102ce04e65f88bed178644dc33441378042038409c82f902ce2fc45f68be909de2fbc1fd8be717de065434d81fd0ade106c13d8137013e112c6928f6a827303848c28beb1e22059c5f8836717da03846da8bf303fa2fac2b78b6917d2065409c8f9110d22cc401084ef0ee62f0c48d8be70dee33741458d050bae1cfc112824704021124225843f110e45ec0b782e105ba107c5268d3b1aae2d3453d88ac84031cfc5e187731f2221a434283670ade0384010854910be225c4428201090e12240b28aeb133a0e4c56d420197861dcc37b8afb10d2076c1008a31187a1b2c92f420190d2076c48d8bc30ee6189c3428b31091e288c5ee8b4d14aa06bc100424785164974123841f0f4608f48a6833e8273059c5f88bed01c22fbc6da8bf317d616740fe85ab17d2065409c8be70516086a09ccbed17de0d9c2b7813882cf0cc45f58bc30d0a2fb42b789a502ce2a5a198cbe912362fb40708bef0b3a065451c8331228d0cce0708bef0b3a28e4875433197da2fbc2b7837902710cae3928b050eba035c75740e181c22faa0f6cbef066607b2070c0e10ee60384576418d98aa06343df432997de08140678628864f0084191c4f7029a043c236917e84bf2fcc39d8b27172e3e7c87e8e2682ef296c43c40e181c20084016920317ce2fbc5dd81770496097a18bc2d312423fcc39d8b27172e1f3c4768e270c0a182c4d98abb19c229fc5408d490c761fda08ac28b02290c3e6918ce518f50bce4148d4905e32384362422b97de473411542ef92f22762088c2f71e8e037c08882df06ce167c7a38cab203d097e4888021038a19fc3418a6b0ede22044a1825e85bf10ec1be91ce836f06ac85741298baa28dc63d81291ce106b60d681b718210b3e5f88a370c82269c4e382e910ee190415f871f104e1ffa070c28701c10afe51b867f0cba452a14dc47315ad0a161018205212509ee417910884bb3d4436c425b94c23232070c25b17d21b5c0708bf10dae37a45b5825b0ed200b2070cbf1134a2fbc5f38bf116d603845f689f32029096e5f48be717e21b5c8cb804884b32dac5dd926684af2fa4582875d084d076e5b981da84a7414414d4251a0a22e8a126d02318fd08061008ab083b72eb40ed41d583aa2fba079c59d01e501d603a8bea8497167c3b04249891a2faa104cbb70411040e2c88102847f2db41ea4235969e0f52115cbf3005e13dc03083348437246c5dd88bf0c3e41b2104cb2b1729076e5208b0115a507561379164838b28f493241b58b42167413d41af8bca17f449140f3887e03ca0d5cbf116ee268c40241a793a60d2c857419397e228dc44d87a713f1) (ReplayFast.packedGroup 6 0x4462ea920b02b2058a080d10721a622ac52281370aa60d9c01080c786a617bc92185d1079a3ea44c9406780ce016c5f58bf316d223a431d900d04ad01d60218beb000a2fbc14880e1034216741948d5d01aa20e4608836700422fb408c856f013e03d42af91c304461544074810100e3138420284ea80cf01c41b38bf317d6016c43b80e1008600145f7859d00422f9c14880eb018e473448d8e0d164a019c0fe820313a62fb42ca90970002336c03a8b0503b623bc16b925915722adc2f7925114aa29843f08d6505de492a033cbeb17e6010c0028be7018e03845f7859d16d2016c038802109de0fec14891cd03422024474863b079a474c60881b3035a0d9c3928b0520022a441628abf19c20d4c0338595099e33e40aa92430ba2153472f831907ee149c486829d17fd019e5f58bf3008600145f380c701c22fbc2ce8b6900b601c401084ef07f60a448e681a1101204044748e0d06ce137403384ff0a22243425883f71cbd04061b380e100862fac0028bef0342167401080cb97da04642b7809f01ea157c4ce907909fe1012038c05b17d62fcc43b8add17e1016e070804317d600145f7859d00422fa402d857b0aba15946358569019610d4592811117ce0a448e68071064e1652038c0e117de00845f480eb07f60b0c2a9843509de06842ce90cf0f0e040401ec1e1101209bc4e9803d199e0ac4038833e82632fb402e410181c213fc0108099813241e2065cbe701c2010c5f5800517de06842ce802117d203ac06582ff13a6304443f805b17e615bc5f680c71c1a09ea065c05b17e600845f4804301c22fac0028bef03422f9c2b78bed0b3a031c70680cb17d22fac021800517de2f9c063811100b615bc5f682030201044602d81078ade2fb40c9405b808603845f5800517de1674010805b17d238345f380c781c2112c2248bef0b3a0084039c0eb2465016e5f5804317d2038401084ef000a2fbc0d0859d00b6031c18282ff13a610543508bf1146e19045f38d5d182204348c08073029a17dc0e481be818f03845f58043000a2fbc2ce802117d2016c0638f3300ba0d9c16186a1040a080c5f380d381d6411c069405b81c22fac021800517de1674010805b05fe0c144e981a1018e2fcc5f380cb982221fc13d405b80b62fac0218005018e2fa4070802117de032c10282030202041a065c0e117d22fcc02d80c700ce112422580e117d22fac021800517de1674065410180422fac021800501c22fa42778bef0b3a0a841b38be701fb03ac9198cdb01a723bc37c406780862fac00280e117de06842ce8809004213bc59282a107f60d9c48d84dd0a92083473384ff0a2215344dd8bff09620fdc5f38d5d182210247ce887f1ed6130c16680fd0bfe10ac4c8897680b72fcc5f58043000a03845f781a10b3a00845f8805b060a0bfc4e98415134a034a02dc0e100862fac0028bef00422fa45f9806700b608140808107907203ac5f3410180862fac00280c700b62fc45bb8641146e03840108be909de2fbc0d0859d09ba041c5f340d397d62fc45bb8641146e0ba44e390d70321016e0708bef034200845f484ef0b3a2fac5f88b770c8228dc02d80d2818f2fac0218005004203840638bef0b3a2fa417f8be717de2fb40fe81190219031e0708be917d6010c0028bef0b3a2fb40fe80c701a7112422580cb821a2f9a063cbeb01c2010c0028bef0b3a2fb40fe81a1004213bc26e81d914862f9a033cbeb008600145f780e10b3a06840108be909de2fc451b864117e62ddc02d844908961d44199405b97e21374123404381c246145f5804301c2008402d80cb02022fcc21a84e7018e04c45bd80670af631ac2b4818d162a0b0c88390d30ad231ac2bd802101c2081410185950eba2c9c5f58877149e2f9c06981a715d20f341cc9243074213e482340678086016c08080c702622dec5f98beb019600840708205164e139c21a873b036e441c8698b4516922dac5a3814105be0a14088891b02663274558841f097e2f9c27c8066836f2fac30841a78e760bca069cbf30042038410282030b2a2c9c21a878701a612ca0c6c02101c22fcc21a8beb0196081410185950eba2c9c39d887717e228dc3208249031a034c4e984b30f0e0b142ea81091392069a069cbeb0c8200840708bf309ce1cec15b8ad715b20abc41480d2828300a40a041a781962f9c48d81298252190451b8877057e068c17182ed0bee1bfc7ed4129962e04a2098cbeb10ee272c01080e117e6139c21a80cb040a1d74593873b02622c541b38553220e1fd45c78c61079a18d41cc83bd1f0a050416f8133156104c639d8beb10ee2fc451b8641134a063454d40c7804203840808bf309ce10d40218beb00b61cec43b81a70af615bc2b480c705be2c9c3ae813116f611ac4f58d190e4e116c7098ab123962b3c14b8be7045622dc09b4131804203845f984e7086a1d745f58b270ad231ac2bd873b10ee04c458a8553220e434c3fa83cd0c8218ec4569243104e0d4c1a482f0834f03840808bf300862fac02d873b10ee1a845f88a370c8226945b582e9164e1d740c68d49210d04de6a483490c762ba2098cbeb164e1cec43b8bf1146e19040c68beb10ee2fc432085690af6384c6ed4109946e268c098877e818f15a401080e109ce10d45f5873b10ee3f440848b6b08d627ac06391f717e2))) (q (q (ReplayFast.packedGroup 6 0xac0148db517d901d601480e11b6a00aa033cff3164e0004104873b006e0b4c5cb919524be238c63d902f13322adc40681af1fc2352431d8651103219c444486a6805700ac5f9800100b3152c5f5402b800223b40158bed03fa2e3490f873f24b62f9a015cbf3004200ac070804381e6113c5f4402b80022fac0158bed062e2fca01bc87d03b500ae0158bf301c20834068402b97d207f45f98beb17ce00045609015058100a65f58001004f09645f8402397761dbc3bb9244800349bc5f58f1100022fac013806717e22f9c01080e10bae010c27780291776008a014c04301c200843558bf305f2018c16488ef171e1cec3c28b3123523a745bd841b005e419c16184ef177647245a890b7005203840ca8bf3004213bc06790ed14ea11ac34384711cc613141644029a3f200a40158353009e35240ab907080572fcc16190330682486c2304029812a3eda013cbbb17d63c44021800100422f9c070806717e2175c5f584ef004600045f5802117ce03840338bf10bae241c51e87c3032a010c5c78b5113722d644838a3d17ce008445f899921e203e4922894500fe430c3f887ef0d75008e5c78b5113722d644838a3d0f8622fc92280e10042134c4cc912313d5001652a87e31aca2224775400180ce2fc45f5800502020004070906717762fb478881950b2e163c03e8be7022a0a2c6e8802317ce106c04f804301b60ce424181d5004e0cdc197866b0af6158c5a88c530f123edc1db833f026a2ffa011c0431e222fb4070906717ce04546e8841b013e03845f38a3d0b46134c0c68d751982398a000c101008600145dd8e8b17da019c5f8874f1f1e038401084ef1b362fe4739876709462fac7d18f11032a168c7e58907127e2f9c6d8809f0516008c5f68be7013e241c51e8f111662038401086d11fa20004907861f02c215dc4988a4d011d008e7128af5047608dc11f91f100522eec78880e117ce0a2c04f85a3120e28f45988eb71d6a1a14485922b17ba351c8048315004500a60158277205a326c0b085770d5a00a408d8e37011a3f5c12e8b9f1f56403c01b8bed0516027c0a880a91a0a090c42d4037855200dc816890700422da47aa8c7b0e3a2bfc0c08a0f153a01d49404037a0360bd4181824d00b2078c01b88e707b21f548b480d8806f010c2bb89071662008463d899921e21cdc56a893b0e4e09b40ce860f0b822b1c940402b80ce2fc47c78beb008600145dd8f1101c236c47398be704ee2fe42518e2515ea08ec7608c9b02363e8c3a7823523e2168c7e58fd7173e2fb4145809f120e24fc2c78597032a2cc40808e8b004213bc45f84d30212406c889802b01d600dc1818de5201e3eac12e80ab01b602b44dc88e7162e29344988d47044102b602188bf0212241c5988bed004231ec4cc90f106a21cdc56a893b01e21c9c65289eb0c8a02d4056913c81572fac46a8907127e28f47398d9b1e3e1f5c52a8a611332172c58e91b1107e02aa015c06717e23e3c5f58043000a2eec78880e11b6239cc5f382771b362fe42518e2515ea08ec7608c9b02363e8c3a7823523e2168c7e58fd7173e22fc084901b2226317c51e858f0b2e3d440808e8b17da38dc0c6808d01b609747d5900f1bca094c1818bfd208622a40958299097207c41178251123200aa047cd4704d901d649d8931152900de46a8be7013e241c070819517e200842779043006e036c095814f03c209bc08b81bd10b648ec6348459064100de51e8f1f14c200da015c059070900a6070802101d6038401084410055008e0478023179500064838b3101c2008443b86d11fa2173c014833b241e000447383d91262061c4bd8221083e29543078d4720b6036c06a80cf054a3f246e8903906921c2c39f86cd15861b72002cbeb1e22019c5f88021020203840ca8bed000a01f48338be7022a175c14591f91ba2398c1a8821a800b246c0218bbb1662019c5f8802117d63c4408082c301c206545f68be7013e175c51e88d5127e22fc03f8f1f0fae48ac810818d14c243c4084800501d62bf44a2893b0b9601d465481290e1a183c79a407f9236008478880e10bae2eec49f8a3d0516027c598868501b6099443f807f083e283c6a38ce30cd609b4477893b126227ec878407f917e246c5dd893f1662008464e89b921e235dc4a2893b24fe01fc4ba418d917e246c5dd893f11aa2cc40108f1f0fae295453090f113320cec57e89450e6e457465482bb05561f02094c0e1004203ac277822104da23bc84e82af0d0e3744086410996d216ac66940d197d60342080cbeb0086155a068c6d11fa22d9c395407597de10e421b8e6301a1019e5dd804301d9016e5828b2717764174333404381c200845f58043000a2fbc2ce81a100b6019c249843512362c945f38291065201d40fe820317da1654163810905861e1c094407580862fac0028bef17ce03840d0859d00ce00842498b251236016c20a912500ea06341068beb0042038458a8877086a0d9c2a98c6110d615ec89984e7177604020c6c0e10342167420a81639236050203ac0e117d6010c0028be717de167489281a1082a246c03a8141a28e2fc2094c55317d600840708b150baa139c21a8877171e08345dd8c7b020104260fe8bed17d61754070859d086a0084592887717e228dc32087870492042416282b7139204a44e941018202) (ReplayFast.packedGroup 6 0x8b41bb8c6f171a28cc02f835f009d01fe63a80c080eb0014012802100ea01f66a28f2903fa04c203ac005005703342c18b131a3e00aa034cbed21aa16b2030cbf12315016e2c1907f0ef20334938802b977629aa010c00500422f9c012858304e600ac026d1a3012100ae2c18195248e008600280cd00c2160c1398779009a2fb48dc876f0eee2cb430f802b005a009400280cd00c2347c101858304e6016c1028be708220bf43bc8adf18c633f473b8a5100422fc4274820d219e2dac74c899880c32cb448d842917ce001406680250b0609cc02d8b2d032a318c2088cfd177639dc5288db317e22fcc5b589a5044e433c320926080b7151c0f6404d800a033401280318b0607f448d8d1f24e22eec67a4025804a472402d4025804a016c011402b992e00c2010cbf1000a2fcc6db8020804b00a402d84e5005a2f9c0028411019a160c1398069165a016c1f78bbb1b6613941b18b2100c24a1c5f98227020632dc0ca8e110cc20a5445f80250c3e0d4439a913b19221ee4393809b009a48f2012c4d7100e10441b185c317e6343c66f8f6111ba43fc0158469004a02ec7d340618b060014066805b09ca0a5c708802c80b7016c5f6800500c2019e5f889a5231501865908be680b72cb42c18005008f2fb483f8779019a49c4484842880632e441c1402188022fc44698b6b0f321e5c31c90291bd50016002926f00622eec01089a522022fb4023802104b1011e01680870b3a49c2010c04717e6008493784f7007e09cc0188bf107fa154c1618061050e0b041b3892f005a165421a90d3027a21ba023cbe7008e00b42278be900622eec7ca8774808f2eec449403180622fcc0e74031858200b4010926f00622f9c5dd8b270052065417c803f04e602fc1fe80a71f063d84057857080630b040168d390b06065401084f7007e09cc48d8b2d17ce02fc5dd8bf107fa3e0c2bc9115137e21bc057872700b6029c4c38047067e04fc49f88bf01f20a2c938803109a6239c2358fb519a5016e18283fd1f06165404080fb024203c487c404597ce2fb42b781fd022a1604022404f80ce2fc2018c6a9006225da026c60f024a416a010c021000b00145f889a517761d92010c005004200a65dd8218804300a4010802c808b2f9c05f929317cd0086022800517e2167403a8bbb000a2fc40148045134a013c0028bf116d626942ce804503fa00145f88a331776241c0438a2917ce107c145809f1d7a016c6a38127004208742df804d01dd01d65f4915924e1013e2ce856f03fa28cc483808714522f9c20f828b1ab24a3c2db81a90b0101366438624808b2fb4002805c80532eec002802917e100160028bbb009900ae090811f221d00a652d89071466266c514400580562eec002802917e649a403e8be724de06548fd868504e60a2c7c88b31120e093c03d82870ee648d445f804506a22c2439b8727060e2a146098a750bb603c4322909d016e174479890e9126648aa022cf911662241c494861f17ba3d7c499808e805700145dd802917e62f9c05f828b005a49bc1a281f924e206548fd82731662241c04f807b050e136c269802b0ede1cdc56a8727060e19145428c131ba203c42ed80b7056642743a985d10c1e0982015cbbb000a00a45f98be7017e0a2c143802d1b6a49bc93884d31ece06548fd8273120e027c45f893f1252187c390920f149a0b1487290630cd6476461c813b008900a65dd90950eee04245dd90950eba2fa44888b27181200147ca8be6800b00b45f68069000a00a43b9888f250d00a6015891117ce00145968bbb050e2fa407c819504e62fb45c780bf0e7616742e98b13237222c482f853904aa22bc014400597da1cec0158911177600143b9888f171e0f947759235163a426c93f882b104a3c52002c02b177603e403a8bf3050e2fa40ca827317762fb45c79127016224440158be7017e096c39d85690b3a08344588a3d11aa1f0c45f800513320cec3f5913a80572fb48e4891117da2eec5f380bf083601d45f9802b17da01d45f98be7083602fc5dd806905b21cec1439103171e2fa48938f0d04e60ee402785ad14d615a43bc866b014a174a015cb270e760a1c5c78be923ce1be413f8ab1224e09cc03f8bf317da2e3c7869103224e0ee45f4827300d21cec593841b017e419c0ca8a0b24ea00ac01191cb052e46e4269846902a205342c48ef280ff16b453587790ba60a5c82f91db04aa42441de83530a6e48a2027c41b171e449c2e1828717d209cc5f98f0d122209fc39d8b27017e10b483381951902282c88781f508d21624027814d0e8e30b401187c080eb2fb45dd871280572fb405c86171e5500164838bed032a09cc39d8b3117ce02fc3308f2f237200ac458829520be426c4158077014249fc87492170009016e7ca805a80cf28cc2d4405b896a02fc14581fd1ab2265c1a684788057209c6bd88b0805302842d8402196d635ec221400180020384010859d24050086010920300010086014802b0aa600840708beb011a000403a8be700fe016c03389cf0e4e0b4c8ca8999049600045dd90c318f6071202dc07f00022fac0708021005200ac04682d3086a0b0c2a984e701e60ad40f5813317d212cc1ba85d50a92016c14d408d80fe00045f5802b00522e340bb800105a623b401082c301c2139c71c825f15063fcc8b8407f81c2)) (q (ReplayFast.packedGroup 6 0x37406f8a7484db19d43bb8d0081c305ec30080e084cf0d0c2158bfe84c722543b9885e84571834598897083730a2413441918236115c0ec8eb282632c2c115411f9052193440d405f88ae06e40988e371b92047c02f41318262017a08dc11b0bee064208fc11f00fd0986346865310a909165318244840f1a44303820684bf2eec0b5425d87f20ffc5ff425b947e0fbc0b54259930a34fa12bc0870cb20eb2128c33b13320942129ca6f14be0eca128c6910c0e2702127c8c9102107be3468691067507360e681ef0dc1093651f83ef144d072e37281cb0dbd092e37785f1043a323a124c6f10de63002003cb25171e2384559800712f5091e1a4860301c10916596860d133203c2121c6ed0c9a1b92120cb2d0c1a25c211fc56b0a91075624d8561092d02fe5f685bf115e02fa095c12b070e075211ec085197908de1a985d0846b1cc455882a30f8108be47783b2845b2fbc139818904c904561398be904f204545f541d383a60694370422b93b22bba0f9c1d103e61b82113c8290ce108861498bfe8173183405c421f8dd23254371421d8be21bbc360421b97de09c414085d284331bb431d86be83eb07d45f6421184120ea2106c64d0dda1baa104c087013e1b7a078c97112ea011407842078bda2702100c63d0dda1afa0fbca2f14761b520fac64d1052339a0f8c5590aa62d5a0f6c8cb162d078e5f88cc5197a021435a413b8276310c0dd41b385b62aa20cec19d123d06b60f18e64832f065c72041a7832e38ea0bbc12703663db2093c127035a3d5a093c1a702ee2d7c0938f0a834f069c7a1417783da05dc63941ed976a07ae5d98bb1175e2ea40f1c51703b314040cbc1cf032d05b62be816c825704ac60341d5825613320e7c12b098d07267d98fc6838b3e247d041879d8a061a02fc05f1cb906e602f8e5a825730140958d8c80ff01fc722413180fe390a02fc07f00be391a08fc11f1c5901fe0dc89590a5e145403f81311be906e608f8e30836f047c717418f9fda063a0c6cfeb031904a67f4870f02523fda0d9cf53035b3cfc0d3c12708dd061e76b8186830b3b540c241819da606020cececf02ed049e5df853b126a3b340938edc8237347408d41919a36046a0c7cb9d02523fea0c6cb7f02523fe20c3c45f1696049c77241858ab62cf40938ee28303153c59c81271dc105de2a08b2f024e3b7a08fc5030a4a01fc286411b8952047c5944117904a20a44158827022e23841a4860312ea042408d410393b2218c19d8609020502b61a780ac82d7288464f8a2882c32fbc3ca8c4704cd055e453836d166a29b45e9414f86b222ca09fc35d168104f639f816a827706e45f44135951e2fca03fc4d500fe373c099cdc51b8e1bd2061cd850d2e361a03fc13b026a36bc03f81351b5e04ec06181331b423624254811f079e125420789370922346c60a8d1c80ff366c6cf807f0265030e6c280c31b0d023e3e3808e826b04d46dc413b826a36ea08fc11f1ad5049e76d80ab1db1026e5f68659013504962f68948815722645f7828f17da2292048cbef04e6098c4e9407581562fb202fc13b12c60e441e081311bee0f1c093809100be0f241f483f31bae37146ec8d85082e1a746af8d7300ea361c6e38d690d8d01d66c08d6f1afe36546d380751b7902460928d8f012225b2093c091070e049c6d38dbf00be376209dce351c660e8c4ae813189b204ec09a8dbf0262049c6d4413b9baa04d46dc8daf1ba6371c61b8dc4826b04c46d28da3082e04ce0958d8a826304ac0928d90825712ac1e1811f1ad904a67f78a6f1fe1049e0928d95095e047c47b4125895a129c08f8d6e8243187c19d8917143d047e6b380871ad1046e4c78c00822f25c44bd860302120d244c58c008213262408441158e4a1fea084c98d0691040e33a85e90bc5040639f80871026087a07fc6730cea0cea04ac095067503ee31e834f135a191c05640f18f7a03c4103834881f303bc41e865e81e31ee412087bc81df210442285be81c31b8c06880db8dde0d2206cc4e309da2ffa068c6e304221b7a067c6791455030637886f30d9502fe326881c81772fac3208bf0817323b45988642816b2fb444e86530d6d029651e8679120e289c66c80a4816319e435e40af8dca322437340ad8ce618ba055c89d0d2902a62d185a5147a241c05240a78dbe326437040a58cf2028e5318a2281431ee465787ba81372fb45c88816812b1cdc3dc409180be375a047c7310f81023637d86fd1801021e32d80a317d901d66d780fe80bf017c6e08daf00fe017c1f483f31b8201d46b88d811b26017c1f983c91b8201d46e18da71b52366c6c78d7f084635ba03fcd851862361a03acdaf1ace30946b4405f884a0dc41f983e907920f441e98d971b32361c6c08d711ae635a46b08d4f1a8206146988d2d0da5002e59f800a809f29cc00540079202001a022c8f3000d000e3888002805b177c00140258bba000a004c0090b7a002a010c0090b76002a002c0090b72002a000cbeb1e2200140008f10800b001401085a3005a0014010859f0b462eec43d89b5136e2424802402180ea471c03a80250042160c1398005111e2fb45f391a3031e011403f8bf11336009400280210b0601d45f3888f17da09cc8d1818f12221dcc4278f9510a2011403f8b27182e2fc45b5889715de2bf44428b0713ca) (ReplayFast.packedGroup 6 0x37446ad8b310c1a298c11588e707ca02ac145857b0aee0a8c50c8a1d16a10a8e06882ef0e621eec151878484130c5c1d4835103de08221f2cdd10c5231147808be9069e0f7e1038bea855727b4155414f9076053a1eccd370c6a1b2436143398c3e0af2123c2191a5504ee09d8be880f3091c03c402d977a098a001c003005906c606d83490c9e1b9a0cfc19f036231620eecb2d0671067e19a819f00ae07721acc92506b101e671b8be91c4629dc03c4207840e48921eaca3d04950c86598832084ff1ce44d8827e802b331400a415b82b647b21e9c08106690f464839026879f112445c43cb97de09cc3f243c9913a19e414c40ef81de1fe2067ca3d1362033a1e3c5d118390f165c7864d10450dc65f58b690fed05460a883708787434423143c18826159c538428190da4772110cb83049105561408220829738043e2408d8dc60344046412592260492009c14b02aa004a046cab7157202321c8cb7707210ed67548184876317c437786bc875b3dcc0e24025804a252214cc60d05310bf652582fc8757193433143a59c120e9205cca6901710e9e47789d507650e960fa85bf19e6180c2e243a3961e2adc54942f5912a298c17a43a194c608aa13ec27d21cd0e7e043866a87373da419d4399810e0ec21c8c33b0e3a20421acc67906b10c9e70e8242861f1f443e98c00847b04ac5e741b997de06240dc413d827a147a00acbf107fa08f2009c0150026420a0c3c187184107167c381c480ff01fc73541859d86061217bc2f7061d094682e825085c71dc41714261934e098215bc8a7064d07ae4d582b6832f07ac0cb437186e22fca080ccc315662e64080438f907a211477d4389929e33244a3402d805a0cea154ca4b160e0aa20f5ce7303d50aa643e82a8819f2eec4888a5f019d0e1e5f68b970cb22274347418d9946063216bc2d71cd10e1606d80ff0d810906531824087071804374438192222eec604437388062ffa0a9c1bd02a60dca1bfc1f51a1a0d221bbcc9311f10dd647380fe82db2aec4708ab2827b14840b6813c822f359452c811686e721fc3fa437188ce31e4230436d9332239c115436b8c0609e21b2c7d9029d0afe1b184b1076502f615f81cf017a366a18bc47d062d098631c8260811b02346704079979e1e72035c06b00f23172181c041007e2522157c895055d02564cc809485571b2c5ae41819d7e060211ac91b060503e611a82aa81df03bc07c435f94662444515435d913a07d21adc8d11529040e19d834b0205091e71b824686b3298c5134247834e1e7474880c28487090c123426990fe09a21abc7330f090d5643e887318010d165258f028377320c36085f703750d061a08348868726945dd891b052d0bbe2df82ee835b25dc645897a8187398406181ac832339840618190838b3dec0e2411b8186046a0d3c0c3034d07ae0618e6103d5017e730805f1cdd0d064708cf3191625da19cc5bf197d0cde304897081f303e42e3865e82ef1cc455e8cc2824f39847bd80c3024e2f7c6328176866717445f8432f94c6246c51141c38bf6179a05bc4190b6502ce05b80b303850bd606882f4865727a443187a112ed00ee1fe803a864b2f640cb403b80760c92193ca651aa107660618daf026607620e7c1cf01850c863068a6912f90c66531897c862f0cd404e83a8862b2fcc5818a92839f073c09942079226081a187d01f081a437a183c041007e253a181c3071776400c4dd830285fb2fc432082fc83033b240c041979d92065a0c2cec90309061e7648186824f3b2409341779d9205da17ec2fd17e10c1e5dd89b90607298c15e42fd96d6208214bc679052d0af633c907c847b0e7c1cd82bd04790bd653180f0852b0b1422e829517d50bce5f6889d0e7619344fa42f191de0b4411542a785b633bc153834885df17148ea40a594c60292176c71902a50b9633b886910bd06fe1328755037d0b8e303868085c321fc055826885bf2c3494a42bb97de2ef42fc407f85763df403f8e5685b72fcc5468cbb15210b5e71282b517d2394c72a8ded1c6e2f3a169cb9315a10b2630682c8859f02ac1448ae4859322744e842c186d60d8c54442bf9b5e04ae061812a842315bc108418f831e31020c0c18116c50aee03f8e5882532dbc0948f0e831b3f640c642638cee098a158c40d14de0ac2103c75b040d047e08f8bec81c305e407042b7921e3772136c91504d90a3e1478bee83db268c0f642b5833a2f42159c0ab1122174a158ca370cf22892112c28b04490abe30687b884db181c13642ab9c260d22056c63701590aa65ba8ad2854b02ac622423f83fa08fa0d6c1d9035a404214ec91b14c6287a14dca630c1a25d214cca630dbd0a5e5318a3714550a565f98b6915250a3e1348c2b0c510a164d88a5f15110a0e51f8a33073508be475822e849f2fcc127833a84ff0cec4758f4c837f02ac40f415397d206fc0a940db8dda036a13dc2c317e509e63718c930dcd09de30686e2836f19ec35f41299d4e04a20cec457036d065e6a6819c8237046c22b819680ff115c03f412788ae353408d812682ef046c22b8d4d02ee3e020d3c11b08ae069a0f5c11b08ae07ac75d41ad88ae046c0d641d988ae046c0ec41cf88ae046c0e7412b88ae046c095418d9d4e06320c7cea71fba063a0b2c16515c109c634689bb143d098e434826284df)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb416983670ad20244149821b05b214646a5801d0ba2095c08a81cd03a607cc09f82fd129500761a98bf3003a057424b8abf062a129416d88c909621c7412b81ef039505665f680a305b214645f8826317de15a41b3857917d209cc0c48019171e2eec07285d103e2095c4dc81d104a63c72072c15d093e125a051cbf106ce098c5f7857917d209cc0c4830d0d2e03942d0859d01462c9419c8bf3003247ec31581bc81cb098c5f7830d14c60b942bc8be904e606e45f681590d2e298c064856917e20d9c5f481890aa60ee4189824d057203920accbf316d22c0c4e18b8f1eaa047c0c88aa715460562186c57917d2098c5f783cb01560a2417acb2514c60e92096c01906f60ea2048cbef03120704096800d018a024200acbf106ce2fa4139818907f6005418f84f306e5090e5318679048506465f68b8f0c9a064441491a1067509361268cd901450b2e3928b05059502de28e80b685a7228c53282d2822b2fb48eb81150565052e306814a8577101c1d940b7852602da151c30d1e5107465f6869703de0acc39c89f48257222c4518c00800725c40018aa8823704ac6e4811a82533efc094405f80be30320e0c6150381057e65f82f4803f07445f6401b803e006a0acc15f02b105ce0b9834084fb161c13e403585762fba006c00d0069030e0e780c28237046c8b141478406051a0e0c1c1066900465818203040a004415182c50e92338409a42c194c60f445f880a3058237ba14bc9a5052d0e4e5f983c31069096e6a483c4814728fc1f780a283e32fc40f8825b10690e464958933026909f6276827c86fb2fa41398bf106ce154c1dc8df0869b295c5178a22847f2fa40c48273047d025e04b83bd18b90cfe00781bc834f167c0d342f58b8a25dc5379172802b2fc45f4803f0029078e5f481e31a050ad652b83dc81cb078c1ca828101ca340a0f6c26103da0cea11fcbf106ce0ff401f84f7132600646fc41d190520eaa09fcb1915f604fa0e2c257039506960e881a4834f10bc0d341a997da2e3c05f415b82b60cfa0d3c36f0aa608fa0cccbf311a60e420c2ce8b1d260614739914e82d30ad471b8daf1b3604cc0d381c4802706a45f7834d178206640098be8817705a40b9817516f6154c05d82f4834b06944a64345966205cc306834083370ff40cd43138aa60c4a169cbb716460b4a0e2cdaf02660d12091c3ad0246071215ace3705690cd601a833486b702ac44a8628868b454c74880c2843f1ba410f8398839f073c8b186a3189a0df2165c34919c20d6a00dc40d00360b2c041433794ae28bc515415982b2247419b42f5868a2fc2178ca6305e108f634982f4825704ac8b186a3189a08f215ac3cf1c7e1a8c8f78e250479070e48a81c282370f3c08d41c59eea07120c2ceab030901fe03f8e8080bf01fc02f40c3818639fa0e7c1cf056906760e7819c825704ac15a40f18cf203c21a0c17507250bee41c83c685771dcc15d42df89d20b7a106c679041906463468190837306e45f7423186c608c213dc9b10681066e5b5827a806b0bec01a40179362005a085c0ab010e042c374400f8336003a1eeca2f0d150f6e30f82bc82d72eec4888a3d0c3e05aa1eccb2d05350f3e095819c878f29d46248bf287832c9460442bb911e0aea118c3ef04610ebe1ec833a87532fc41b383c685af479c1d442998d1a194c14c40bd97d202f416b413f956e04fa0dbc6f110e606da1d1ca5107d60cba1d0cbf106850e5e4258011866a0c240198010841b22743068a630419011648d804486b30c041ac427194c609c20c8c9bb032101e603c8bd6864323b4190439394c6239c48e897085932cc4164437d839e2f3a078c60d113a298c48d820d01e10dee22a845b182509065f988cf157604d20f3c1e70f8906066508180808b09045968045053504d609a8bf286e72fc42588c1c8463027467e41b983fa06e210bc217046202ba058c0db01610d3e3068a6d166a190a1a0c097002d0ce64888c0885cb180c17241c3838634aa0bdc17f02f634aa09aca93194e04d20bbcb2702ed098e5e1826317d50bd630682f4835b0cec4738ae3125a06b2051c9070145077e0ef8d02836f19040db41bd97e2154c41a4015802a06f213dcbf116f62da413d8394866707bc3ef8a22862b214c55f8314862f348c43b86411932436a146c28d0a1e0f0205fc1f51a1a02fc1a04035819200d4008431393a61522188cb2502d90af6531890705790bf651d8a2f1ac90bbe18489da85cb26142e242e397da1ce486187eb103d0a0607180e7072d0646319864710a901e60e78078818706440618be8802f007400b8c53134a0ccc62e413d966e04f2008c01118b1004e1408bee801f003c009427d87fe09f215fc3a317e507fe17e8bf082cb111c0ff816485470df41e7428b86e60afa115c01f003a3c9a108cb191a1106ee35f887f0375082651789ec81732c946d9409d924a02745e08a63112a02e43b682e517d502e65e082e306710276924823506160c4c18883db07c20f741f18925017208242b7823506160c4c18892491ba20f6c1f083dd07c6249404e830b06260c441ed892508960c5c47783a0813b152410881951e022fa41a7809d06f60ebc1c98bf1134a38ac1ef42119ba218a4055860d14c608ac47788e7062e08441a881ee84131834531822b11de239c1f280ab0412) (ReplayFast.packedGroup 6 0xc5f68015177617cc5f88017003a02145c790b716b22dec1de828316a226e44dd80330df222744cc896905c60cca019c00317da00542c18bbb0be62fc4006801d010a2e3c85b8b5916f60ef41418c1d058a00846f783ff07f2098c5f7920316ca062428c82d9007e10b401d81e103ca00cc1168597211e1584035814880772fb4169891117de09cc68183070e76227401d403f97da000c2d6403b80ee207a019c29302aa071c0ea4021961604948e8401d8b06000c5f68bbb0be624445c790b716b22dec1dc82630c35003600a858300062fb45dd85f317e224445c78b51137226ec85b8b5916f60ee41318bef04e6062401f83fd0336078c040800d02620bec1a591d0802f000c5f68b8f177617cc00a8bf116a2098c5f790d5142e26ec4dc9004802b2c944848bed14c622741d24011917e0f6a006c003137626e44ec8c5317e22eec1318bef001a0ff4008922f05f2139c00b801517da01ec86e85ed0c0e1a444914017868e00ea00acbf1171e22ec786839280230b141618bf30e4a2da47ff400380060d0a007ca630cf20c9a001c91b04c615e45f48bef0312000c29e85450a5a0a3c4eb8075019203145f988391776489a001c26317de000c2d0859d001e498c5f9400f800614cc295826317de167c2c585930b422fc41b3857917d209cc0c48019047e0ee400b8015002200841dd83730572007434b884b050a003c0a6837d037a01ac073858508aa04ea00ec26317de000c2c9858b0af22fa40c482730b3a167c295823f0b422fc41b383b9002e004400a802106e60b141dd82110a660f2c055828917da0b4c5c7801d0d1a1a440198bed04fe026a019cc5d010e074416789b9104a39ec104825e803b098c5f7828917da0b141dd83670af22fa4139834d050a317404382cf105a35942c28b071476115422d83030275005e1318bef0af22fa45318b25002e0b9434b83cb01560a240d4401797d206248fd82c10c5600e200acbef17e20d9c5f482730312006411f8011002a086c0f080171a060ae4073833f109500565f8836707722fa40c482730032162c2c9837304ba12c415c81e3037a1ad4019800f07a5004600c8bf106ce2fa428284f103ca18ac0968d03037a0ea42938041147e0b144c383888007098c5f78579002200540518bf316d22fa413981b917da1a5c0c4808d051e02ac0fa809104c615e45f48bef04e606e40c48bed00062fc400880c9018a023400a80a306ce152405b854d10122fcc2a58bbb10960b4491382ef003a0c6a046c26317de15e4008801501462fcc5f4827303722fb45f880031606399c0668697056a2eec1698b6902f62e3c06280c91a96080c0e082f3155a489c18d82c5026a0afc0d28749157228ec4ff812b0119028e0648bf106ce2fa413981890aa60c4c15c8016802b098c2bc8be917de09cc0dc8bed031214e414780ab002214a403a8bf316d207d434b801501230d449058777038500562bc8be917e2098c6a58bef04e606e40088565031214e44048529002a2fb414780ab03ea01d45f9800317761a5c06480c5244e09f45b48d2b16060b4c2ae836710960b44177831b09c6036416284b1080e04d40d28749043e1bec0fb407597e20d9c5f482730312006400b82b91096003c08781bd038e039c681401780322fc41b3809117d100465f8826317de000c2bc8be91a9609cc0dc8bed06ce062410d83cb02c20acc1498203040a07d40e085390022098c5f7857917d209cc0b081b900062eec29c826317de15e45f4818904e600645f68b8f17e20d9c8fd862b06fa07c400b82c11372021c0e8401197e62da473380751a5609f41cb82ef00220b442718a0713fe12c40e240759776498a00ec0d9071a0aea001c2630af22fa45f78273037200745f88075019a298c34b800304c62fbc53182e50af22fa413981b9031215ec29c828f01562c9405f4003849a000c0648bf106ce2fa413981890aa60ee418981e305720a02001cbf31eaa2da45f68b8f14c60b945dd8b250d1634ac13880b90322047c0018609153e0e442e240918502077c1d4407584c615e45f48bef04e606e45f6818905660bd200ec26317de15e4051851905b200740488bf300ea16842ce926280eb098c5f785690146146416c8579003a02445f98b69016e2c0c03a8bef01222fcc2b48bf106ce2fa4139818902ba125c55f80b3052a129407380e305020e742a88531101212c203ac2630af22fa45f78273037203945f8826317de15e45f4827303722fb41b385d104ae01d2072cbed06a60d7469540918ad22fc45f48273031200642a9814701ca212c15c83a8803b028c16c851917e2098c5f7856906ce15e45f481891a96086c1e580ab05120a4c5f680910b4216742c5801d04c62fbc048859f0af22fa41e5828902b100765f98b6906722a8455189f50c9a095c5318d2b003a08da048c26317de15e45f483cb05122fb45f880a304e606240b08203040a0a8c169815917e62da4048836104fa2e3c5dd83811cce084454c8aa313720b6c0df871d1aca07bc15a409184c62fbc2bc8be9014609cc0b083cb05122fc410182050546056405581f517e62da469583530526062410d82d90a3215a41b3809104a61744258815d094a125a048c26317de15e45f480a304e605841e5828917e2080c10282a302b202ac0fa8bf316d234ac1a981891606)) (q (ReplayFast.packedGroup 6 0x460c0998bf1003608cc816840d0e9e3e8c80d8f8f1e7a366c6d7802100122f6c7cb803b1f56444c82782d5204604a463880191b96020c477860d01220c6202ac005189e2fac04f8055023a386c37a8ca88127085410982d681032fac051407b97de28f45f591f300f32fa42fa8b0b10ee068c325871f0e321f7c17380b0805b07ec0fc8c4f033e3742002c005005a2faa01fce8b1d260ed42688184800b00145f5401580f62fa2002cbbb057a26e401f8005014a2fbc00a80a7202a168c059403f816a2fa200ac2bd137200fc04080050cf2005401f8a63120e2fbc0598b310c1a0654054829b00f202b42df4015a4de2eec002801501262fbc059819509d2028205aca3d10ee17d40d18206814328f433c87d71222235413682b51e3a24fc0b58a651332172c2c68b1d049230043938ca910e622340dd85f70fd20d9417640159776024c0538005016602845f791f30b4606542748b271ece2fc483382bd04da2354488867907aa28f44dc89bb0c3e26641a887370b1a2c7480f893d06b600543e080f90af6030413d8ca90c9217dc17640b38cf20f5451e8ffd14d6244446a876f0422187c5158b51066e29945be86cb018221cc4468015075e23041a4830f029d02865f785a3014102b645f801102ea35da053c00501472eec5f68b8f16a226ec4dc89991d3a22741368eeb11b21fac2c6401f9d16366c0e78daf03b2030c00f40838d3208ac04140a186162fbc6ad826f1a5100ce39d8b8f235200cc7f0409b97da2e3c78d837e812700142ab4079802a0b84068401d965a33a400840178c761bb411340059776001200ac63b0029002619284d1032d00160528beb0012001400b88691cda11445b4870503ae1c5c1a2820a802f2fac175800997d6005c0048be904d618745f983171fca2fc2004c01717d615bc0048905046a0232004c909003a2fac00280170012465c1bc8bef0b3e15bc1d08815068a06545f9860d166202e4581876f1332090407f863501b61b0c43f8c330156042c374815f0c8e16fa004c56f06f22cc45f7859f14d601e400488d5121209b43bc876f17e6024c4358cab0876407c49e809b0c761bb4361867301fe06b44738b4d169206cc1a780ef0655026e484860d166249fc5e58a0304b20dd41d8409397e2190452589a516d62b24174882112820e1200ec01717de2fac00e8be904d62fcc0d38bf1062d00760498379002e00742b58bef0b3e2fac1d09289102a2dec5968bf30e4605f40bc8b031b6609b43b782a7049e18d41b8409392122fbc2cf922717e644cc14b8bf0803b001400b91970126242400e409392120de40028017232e18342b58bef0b3e2fac04d819525122dec1d0881517e6024c31d86ed014219ec06f80dd0d8621fc61980ab02161ba4068864714de3c241a881650e4e2c0c136824e81432fbc2cf8beb0dda18ec0ca893d0cf21b0a04dd227165a2fcc89991c101762fc45bd91670c82292c4d280fb0ce6087489f401d97de167c534860d03ba350c0bf801c812716fc1ec401797d62fb4002889d068a3bac05a8b31002e23544848999065a045a048c97f0b7e036c91c408597da2e3c1bb8e0881032fa4763810280773e8c3a7818c801324241e0400584c600145f5849d000a00ec5f58005001202045f9856f010a023635083a0810b2fbc2cf8beb000a00244d282b101022fcc1bc856f0cf20274488835f066e0844532808d13c232ac80f91e1010a0e2c11781ea811b2fbc2cf8a4b134a0aa40ff88c7010a06dc155408584da29ac3bc876f127a0eba040c9a50ade292c32089fd01021a849314081934a0ac4525864113fa0d9c82083bf0ade317404383a7120a234c5258641160607ac8148241070a17ac056819880132fb45f585f3000b2fc411a80090c5a001451e867903d100ce39d889d04b5007e74981808013244433c80050f1e2fcc3328bef17da08d43cd4005803e08d45f8862d003e08d45f5802d17de0a345f8836f0b3609ac58181950472033c51e840d1fca19e4019856f001200141db8f6b11de021c834909504522662019c08508961124019901f010102160ca828d06160dbc2cd855f01b234945ff83ed04ea439a040c93d043100ce5f98a3d049623c200fc23517e22fac5f6889d0e76007c33c83d500662fa443b807b8eba30ba019cbed0e760dbc2cd807b17e62054019857b164e095203dc73b16062e3c6bc8ce10066497a03cc90921dd01de3a781c880eb2af41ab406b8622090a02fc1331b5e366c73e811b02d10106377836a807f26ec15e403b8cf2430201cc07f00bd00d632780ae806747cc01a40219b36008200ccd9b1b5e0062008cbbb0021009639d8b310792183444e81730ca641ba010cdaf026601e200ec3490362193c33d82a5014d00660998126802f2e2c0ab40158dda1b0a006c73b1662183444e80a08007000c4dc89bb123600340c540038006024c006c0a5001a00542a1400d800634e40064015800634e2006c583177647ec592826317de00341448273031230cc83f85990b2246f45f883ef121243bc65880190c5600e47268f8b079a2dec2aa8cd71e1a2c6c58383d704c60ab2006c00317da1b3c5f68003171e098c5f7858304e62eec2f98b59216e2fc45bd8911001a007404283bd1bde0a0c60e82c50572008400a80e710960d440a6924502762c3401282de802b) (ReplayFast.packedGroup 6 0x68400b856f17da167400a8e0d00362fa4005826317de005c00a800f001a15bc5f682030049006e608887f00ad005e006856f17da2fcc2b4857b164a01d40b68020801f041c006c00b046a098c5f7859d002e0014006849317d203cc7068015001e2fcc5f58679164e007200ac235089611245f7859d000a01ca007c235000a2fac005826317de00342498bf3002e06845938bf104c22ddc32081ab046a00145f484ef0e763fcc4cc889d04a240bc2fb8183003e054a006c235000a098c5f7800d001e0c1417f89d30d422fc451b89a506b1003e11a8beb0016098c5f7859d000a2fa4277800d086a2c9400b8f3300ba0d9c16186a106862e3c5dd82050406003c5f5800b04c62fbc11a86a1040608142ce8bbb171e0d9c00282c31b6a3ccc0698005002a00fa007d10711562914069800986ce001433c8a63074601044c98349077e0022006cbeb001e2c945f98b6917e6001411a83010cf20032007c3a117e62fac0058263002e2fa411a800509de2fbc2ce82a1164a354c00782050406009441c80eb004238743998b7116e600ea007c23517d22fac5f983a1002e2da400d8449089608d45f4800b04c62fbc2ce8bf3021a003a012c0050016098c11a8be909de2fbc2ce82a117e62c946a9836700c603f4010c89d0485006e0058263046a2fbc0d0859d101200142778b2505420fec1b384dd0a9213fc288854d17fe2e3c11a800b04c62fbc0d0859d0cf2298c00d8d5d081204147b5401b97d648fc0358041015609a4166401784c62fbc5f68017046a36d41d0401797e62fac11a800b04c62fbc2ce8bed16d22fa40dc887f0cf200e2006c60d02e600845f5400b801600345f58f11046a002c5f6856f03fa005c5f9808c802f2fb40fe875d0ade2fac43b8235160a1c9406b801717d6006a00bcbf11b6a2da46778a9119c218ec3f98d57002e027c112401797d618ec3f9883d0cf2086400b8a651879006e5bb8a370eba2c1406b8b2710ee006c33c82010595002e5f580452392002c012823517d601140da8be900be2fcc21a802f00a6479c016402f97d22fcc59385690ade15ec39d8679113a0bcc1d0907b156246a41bf88ef009100b65f78005005e106c1fd823501ed002e5f58045239208d45f58045000a00945f4800b17e62fbc07980531b6a2e3c78d82f3010a00b41a4400b808a2fac8e4800a803b22741b4803311de038400e8a6f073d002e0298bef004a08d45f58045036a2fa4002800b083600bc0278088801701145f5800b0049013e5f78005005e0d9c1fd823500d900960228beb2392013c2b48565000a2fa40298bef07f608d40ca8367008a1cec5f581b509de009448d805f17e610d42a982c3220e434c3438065040a16544ce83430286341c09e8523011617241fb890d0cc203548c0904705e101962b485650af600145f783fb046a0cf2027c00517d2014c5f783fb046a06541b38beb008a06d4277802500be2fcc35084350aa60b0c1028203133a434c2ca804f0661018e70e8b4500e9017e5f5804500dd013e11a8bef032a0014220804f05b9015e5f58ff3068a05ba029c0450325013e11a8052808b08d45f5816717d601144348685046a0d0c09c404586862fc45f48beb17da0114052823517de36d45f981950cf21a6c00283fb03fa0be41b3856f09de465c146840d1e8e0fac06e80df107234942af85ab09620a2c7b5826711de021c37a8229015e2844136839a808b2fac7888bed03fa15bc0228b310ee6246c11e8cdd0e7e0aba022c34317e22fb411a8bef1b6a2fcc5f585ab002100862d58bbb12362fac022829b065e298c138829d009e04844cc90f104a22d340d786b30d5e25bc14f82b700410156002832280a30d9c33c8005001208641df8a3f1325012e592873b113a1d74022820d0295012600284f705860d9c1a986ef0c020384537821f077a17447c28150805b19e41ea400b8cf2298c020891b164a0b4c164873b07920834306889d0eee194c67082790f7600b43798e3912fa2e14005835503b6092201dc67914c6010459282d3008a0834306889d00760d243e282790de60c3a01fc67914c601045928367000a354c6a480751a7a036c004864d04f20efc8d0860903da264a01dca6312360f24329836c807328f41ea8246803305dc1908109164e006406d83111316088201ac6ed006900b6473896b012900861c78348803f079c3dc401d8dde0e0a00dc8b51912023a00cc8ed0c1a29a413b86e70156229c44686d50201005e5f5863b042e1fca007c89d008a003a00ac6790745004e002893b00390016136800512122fac51e83d9008a19e400e8011127205c40ba8ca91aee036a004c64d002d00160028beb00263b42002c013000a2fac004812e802700145f7801317d60024089401397d60124004c23517d601440048beb147a004c03c8005040a080c628830900c600140fe8beb0cf20f545f6889d0135004e0048bf3000a0192004c0a52406098c1858a3d081a2fbc0408bf1063a2fcc83380051ba2037c627867900aa3adc79e8d9b033a39cc01c818700fe04cc03d85a300262c9c1328beb1c32012c00d83630e9e3e8c80d8f8f1776244414380151c4a02f40048dd10096313c289805702b600b410780968013017c04981d9003e08ec745803f1e8a05146118f49024601dc6b1818f1c6e2fcc5f5867907aa))) (q (q (ReplayFast.packedGroup 4 0x4494006801b068a2fac0028235162a21dc21a83670aa63184435857b2266139c5dd8014803719e40b1400d846a002c131800f17de16748928679123600340a040178aa62fac0028235162a1754273843510ee2e3c1a28bbb18f60056088910721a622ac52281370aa60d9c00280c6801f08d4005826317de00240028493000e003c0fe804b17d9003e002823517d6098c5f7800914c619e42ce843509ce2c940038877001e0e8458a83671b6a44cc435910717da15ec042804118c201444558348801f298c33c823517d621dc2ce91d317e236d48998bed00820b32006c00b04c62fbc1488235034216741948d5d01aa20e46088367000a2fb408c856f013e03d42af91c304461544074807106ce08d4005826317de06842ce8005019500265f98beb16d2001c33c88770071001e11a800b17d6098c5f7859d000a2fa4006857b0aba15946358569002a10d4592800f000e0a448e6800900aa1652004c23517de00145f480eb07f60b0c2a9843509de06842ce90cf0686002401e400797de001411a84930ade246c2b48343000d002611a84ff000a0262003ca6317da2eec04280070011005600b82350016098c5f781a10b3a00145f480eb00360bfc4e98c1110fe00345f9856f17da00547068056803700345f9800517d2002c11a826317de) (ReplayFast.packedGroup 3 0x3ca2003cb2d17da22740fa860d02e60a641224005800a480c0034005800e0e1c00482351b6a00145f9800700b1001600388ed000a2fb40fe8b8d243e1cfc92d800717e600145f681fd171a2fac33c80371236001c52d8035056e0062002cbf3000a002c11a804280132fac013800797d6001c11a8f110151001e5f58f1100122fc4003800b046a419c0028011014a0d4417b400b92362cc4009829a800f2fac003855680132eec0768007846a0014005826317de16740d080070012124c48d8b25001e0a44194800d03fa080c5f682c707420d0c00b400d8016098c5f7800f046a1674004800509262c9448d80070cf2)) (q (ReplayFast.packedGroup 2 0x240524003814a001c001877312362cb411e800b0b0609cc0268583032a491c003c235000e0294066800b0b06065463184111cee0e82003c003001a246c003400d814a0334018800b801a002c011400d80062cb4078800b8006002c3b98b2d17da02944848067046208f2005cb2d0b0602940234009813a) (q (ReplayFast.packedGroup 1 0xe05280030b4608d2001c003238e2254001c0a5000e000c03e80a50055001e01480a5000601a40038bf1134a002400380608013029402d40078006) (ReplayFast.packedGroup 0 0x397d63c4400180051e21)))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x808840800a000000480006000000000000000008000000010000000000000, 0x808840800a00000048000a000000000000000008000000010000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x808840800a000000480006000000000000000008000000010000000000000, 0x808840800a00000048000a000000000000000008000000010000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808840800a000000480006000000000000000008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808840800a000000480006000000000000000008000000010000000000000 (by simp)
  refine peel_all [52, 87, 157, 158, 175, 178, 205, 207, 219, 226, 231, 235, 243] 0x808840800a000000480006000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808840800a00000048000a000000000000000008000000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808840800a00000048000a000000000000000008000000010000000000000 (by simp)
  refine peel_all [52, 87, 157, 159, 175, 178, 205, 207, 219, 226, 231, 235, 243] 0x808840800a00000048000a000000000000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
