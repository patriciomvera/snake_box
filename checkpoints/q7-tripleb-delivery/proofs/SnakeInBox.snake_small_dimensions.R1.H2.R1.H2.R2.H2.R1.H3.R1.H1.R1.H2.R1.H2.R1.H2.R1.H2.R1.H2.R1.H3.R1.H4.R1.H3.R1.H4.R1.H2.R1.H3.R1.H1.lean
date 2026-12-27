import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c678cb)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2023c4768d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10815d) (leaf 0x1328b4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14224446889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5563234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e638c59873)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13583a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15222414809)) (.fork (leaf 0x1422644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe95cb252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11be3026e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110619268)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13c8c8)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x105145) (leaf 0xd85a9248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x1151d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x16625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf0dda256)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13a844)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19626c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e22442)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x120890)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13365f4bc)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 40 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1035ff260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c728e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde1ac33863)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12d8aa)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc05792f0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12964b276)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1a228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x121e3c272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x113e2043e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13165b27a)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1111e9)) (.fork (leaf 0xf21dc33857) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd2d9e33a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x112a23)) (.fork (leaf 0x12223c46889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb355f2bc)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11de34270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63cc71873)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb836e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfadee25c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xc3d802fe)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12d653278)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12581a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x87)) (.fork (leaf 0x1a62cc49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125643484)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1005f93f0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcb58f240)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xce595242)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1422741081d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe75c7250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x118e2a26c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf5de4258)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10960b264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1a224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee5d5254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2d4568a5)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11361f26a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xea5cd252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x138840)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b736c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12e82c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd95ab248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x85)) (.fork (leaf 0x16626c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c1380)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xca58d240)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12a64d276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1121ed)) (.fork (leaf 0xee19c2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x124898)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x340580a012223846010) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b8a6)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623c45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c5b8a7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x114621440)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722844c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132e5e27c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x106e06262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4561234)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11ee36270)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778d1)) (.fork (leaf 0x102a03) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdb5af24a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ce12422)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5b036)) (.fork (leaf 0x13a2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x107151) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126645274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c6b8c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1308b0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121812)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcdd94242)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11862926c)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10de14266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10c15d) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5d64234)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12789e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1358ba)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19222424809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd1d9c244)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe9dcc252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11c63126e)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63dc79873)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619430)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12be50278)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd8daa248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf15db256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb9d6c236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1962ac45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc9d8c240)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122814)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x15a29416825)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe7dc838e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63d479873)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf75e725a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x129e4c276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141852))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x124818)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12b826)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb7d68236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12263d272)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c578a7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11462126a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xc7d8830e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e84c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x106605262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11a804)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11e635270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11161b434)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef25c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc4581300)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12589a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5602c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125e44274)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130830)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d439835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xced96242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13783e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc32863)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x79072)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d82a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128e4a276)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e25c4781f) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b414)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d53a8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x113e2026a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf21dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdfdb824c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xc357f2fc)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12ce52278)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x7)) (.fork (leaf 0x1a626c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbbd702de)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x128820)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xee15c1b817)) (.fork (leaf 0x13e2744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcad8e240)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd0d9a244)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1298a2)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb0d5a2b2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11b62f26e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023e440879)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10fe18268)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13c848)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd7da8248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e899) (leaf 0x154878))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e25449883) (leaf 0x149862))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb8d6a236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12363f272)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622bc568ab)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e2226a)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13365f27c)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x10615d) (leaf 0x107607262)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4d62234)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11f637270)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e638c69873)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x111e1c436)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021f42e83d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb024a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10d613266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x101dfc260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x121892)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13f84e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e7598aae9d633ac454c4f199d622a5a78bceb115293c567588a929e273ac45484f119da62a22787cebf14693c3675f8a329e173afc5184f099d7e28ba783cecb14253b167628a029e0b3b145004ec79d8e27d275dcec713e537be4f28def1d76275a781cdef13a53c0645a85649dff22dc0874efd916e010277dc881099a180277cc88b0d061fca77bc06d066a033277ac25d07753bce38a871f065a0c0a778c5c712b61712777c2c31d193bb62b785c49dd723041ed8ee9848a0a5a773c5c90ab616d26c9cd931d193b965e08bc31dc71a1412388c09dc32e8c74d8ba49dbf188c31286270c523a4c76ec7010e0a234a76dc8c1006e0a7c6bf80d09db322f410785790c2d35e60668d7901a53b5e45d85b512aa16ca6f8ca0b141a3ade26788c29d632a3474c8a8e9d672aac2bd8aac9d832a6c4858a9c9d7b2b1c5648eb9825e165c45d4eb595723a8455d4ec3814222fa768ca7914ee24145274ed5817a298a769ced314e6298c7648ed31d9a3afc5398ed5144a28d45238ed31d7e3b2c5398ed514ea296c52e8a4f148628cc7688a229d9328e44818a3a9dab298c50d88f514393b4e7698ed51d7e28dc7668a291d9228647628a091d863ad475c8ebd1d823acc7588d5b1ab22662758ceb1134d3ace75989b49d833b044df4ebd9d7a273275cceb913b93ad675a89ec9d873b0c4fd4ed59d7e3b347658ec51d8e292c5268a39147628d45128a271436285450189f51daa3aec75b89d513ae27444e28df113853b564f280c113bd3b4e75f8ecd1d96297c5308a4f1d9e291c51a8a271da3284c50588ef14193b3e5278a3911fa28ea6f7cdef13823a544e14def9d6e271275fca2b1d3e28b2766cecb1d92285a765cecb1d9a3afc75d8eb713ce27a44f089d513ae27444e28def13853b3676389f69d973b145024ec99d923b1c76189f89d933b145034ec793de3a744f84ec593fa3a5c4ff4ec39d6a3afc4f54eb59d723ad44ed4eb99d7a3ae44e54ebd9d823af44de4ec19d823b0c6ac8d57132d3b0e75889a49d833acc4d94ebf9d6a3aec4ec4eb59d723ad44e44eb99d7a3ae44dd4ebd9d7a3afc6ab8d5513293afe75889a29d7b3acc4d84ebb9d6a3adc4e34eb59d723ad44dc4eb99d723aec6aa8d5313253aee75889a09d733acc4d74eb79d6a26dc75b8eb91aa2353c4c74eb99d62267275bceb313553ad675a8eb71aa635444c84eb79d62267a75ac9ad1d6722dc4d44eb19166266a757c00912a6002a756c00912a2002a755c009129e002a754c009129a002a753c0091286002a752c009125a002a751c00511c6001a750c00511c2001a74fc00511be001a74ec00511ba001a74dc00111b6000a74cc00111b2000a74bc00111ae000a74ac00111aa000a749c8b9116a233a748c8b711662332747c8b51172232a746c8b3116e2322745c00b11620022744c8ad00153a1e455800a9d0b22a40054e83914a002a740c89d001539fe44d800a9cfb210c0054e7b9082002a73cc83f001539de41e800a9ceb1ec40054e738d32001a738c697000d39be34a80069cdb1a4c0034e6b8d22001a734c68f000d399e34680069ccb1a2c0034e638d12001a730c687000d397e32f80029cbb19740014e5b8cb6000a72cc6590005395e32b80029cab19540054e538ca6002a728c58f000d393e2c680069c9b162c0034e4b8b12001a724c587000d391e2c280069c8b160c0034e438b02001a720c57f000d38fe2be80069c7b153c0014e3b8a9a000a71cc54b000538de2a480029c6b151c0014e3389e2001a718c4ef000d38be27680069c5b13ac0034e2b89d2001a714c4e7000d389e27280069c4b138c0034e2389c2001a710c4df000d387e25c80029c3b12dc0014e1b896a000a70cc4b30005385e25880029c2b12bc0014e138956001a708c4a9000d383e25380069c1b12940034e0b8946001a704c4a1000d381e24f80069c0b12740034e038936001a700c499000d37fe23980029bfb11c40014dfb88de000a6fcc46d000537de23580029beb11a40014df388ce000a6f8c465000537be23180029bdb001c23080049bd7001c22f80049bd3001c22e80049bcf001c22d80049bcb001c22c80049bc7001c22b80049bc3000c22a80009bbf000c22980009bbb000c22880009bb7000c22780009bb3000c22680009baf000c22580009bab0024224800a9ba711140044dd1888600226e7c43f0011373621c80089b9710dc0044dc9886a00226e3c433001137161f480089b870d040044dc1867e00226dfc33d001136f619d80089b7709540024db984a600126dbc251000936d612780049b6709340024db1849600126d7c249000936b611180009b5708840004da9843e00026d3c21d0001369610c80089b4704840024da1823e00126cfc11d0009367608d80049b3704640024d99822e00126cbc1150009365608980049b2703cc0004d9180fe00126c7c07d0009363603d80049b1701e40024d8980ee00126c3c0750009361603980049b0701c40024d81809e00026bfc04d000935f602580049af701240024d79808e00126bbc025000135d60028023000d35ce0028021000d35c6002801f000d35be002801d000d35b6002801b000d35ae0028019000d35a600080170005359e00080150005359600080130005358e000801100053586000800f0005357e000800d0005) (ReplayFast.packedGroup 6 0x3af675e88bea1b706c445e50d9969607545a650d7943601bc50e50d594ee29e4869c5430a7a3a4a868c4790a21433e353878f08f61ae2866ce9f1d21432e3c784850d4a1ae2864c23d04da0892863c8c70e2a423a862c47f0b6d430e2b785c2a18319b436050bf8c4e18947b050bd9d36098485e50b78dea42da85ec229044942ee2638600a08f0c5c8238514a173336c1ce8cdca16f1be474950b58e3a130c25d50b38a361452858c4f509ee3a3a857ce131d2542b646190a9130a1d0a855c8c50fc225e43f150a98e76230a720c5bd1c821702853cc6318ca1dc446150a5918e21944c2886c9ddf0afc77750a3837622f26c1ce971b0601540284d839b06361c0ce4ef587b63bd2850c40b212b4254462509f87f6231a84ec8c11e6a3a4401b8f8ca1370b846d882e6a13316c445d509791820cd401d82969d733ae445f509590fe103446350938a623a4a848c09f065e0c1a847c87b0f6a21ba846c09f060d422e1e083cd11a1422645f81710272081c0ee508782be0142842c8c507920d2c1bb5083872a0e5c74850818116023c746507f86c20d7c746507d8dfe1c24749507b918619cc3c5871520f321ec83a507791861d044bc8742a0eb1cf446150738fba2312838c1b1036e365c837c1c31d2141b641a85bca0d7231c7ad83f705c20d8c77188350fe541a629f854111a5419e40388031002201474985390a76234a832ccdb10123372831c76d0ee63a4a830c76d0ed61dcc74985d511a5417e0ce88ed034141761dc89390769416e034809901a541663ce87a711a5415e01f849711813f662118fd89e773cec1da50559e760eca829c5dd0bb6234a7c7c72d1f1d41463528e8ea09f349c2178d28a09b347c6908883118540e61ed9038a09718dc46950499016203c4694fbb9c5e3eec7108e230a1d411e26488c2a08b3d8435d5043853623027fcc7ab1ff141065808b16a07f2d2c0e38b4ca07b164c7b7503b8a6614d47fb5039848a0a8a811c577204540de3338742a06b0d541ed83b2a0671d14461503190724082817ce171c6e3a3a7ccc3491f313e8634188351f4140b645e864b09b217bc7e5502b917617242c985530b6540a625e8f929c5f38bc715850ea04f077c45f502587462342811c88d1ec639263fb897b0ff53f3e45e88bb1f9e392430e4ff98ca23fe2810c3b3128a0eda7f6c3db1fd9407e6848ea91a153db63228f6d117e407649281dea037155c747501999b6337440988151d25405e749866d0e894056325864f01a13ec645e85791f61404e61c8c4aa023328c7538ca4a00334ac800500f8ce62312806c2c10605402e1aa83f6a013187c45e50078cf23a4a802c7230e520c0a801cfef1fe61fe27eacfd51a6940067ea8d329fff200c40088d29ffb13e42894ffb8b2615d47ba4ff9914622ba7fbc889110e234a7fac3ff12460fda7f9ce6d1ce21ada7f8c8bf03c224847ca4fef9cc2398c35b4fed86860eca723c8bb0b62391c2d74feb8fea26343fc4fa59c5a3e92724ce4d1c9216b27d2cfa51d253f3e7e788ba9f973f2c45e4fe989ea12ea7d2cfa51cde1ada7e4c8931f913f9e1f381109f4b38b47d24fe5917617242a985b69fc7172c2e24fe18b96173c4694fdf99b60e6466e4fdd90760eca7edc6c70da21aea7ecc16108013f5e35c897f0d6d3f566978eab1a613f4e2bc87f29fa3192c7e54fcf9c7e39042d64fcd9ec621927e5c88d1f9315e430a4fc78dde207435d4fc58bde17b47474fc3927a0c127e0c4fb0a213efe70e8e8e9f7b22fc0ba8f949f7722f430f89730c2d3ee645f864502d2077a7dbc821105223141a483b49f6b16f44b785be9f671bb437788d29f6322f444688350c2a17bc2f68f631d1e19fc3f94faf8a22258c2874fad8f361e3c1834f6d917e19147b64fab9c623a4a7d4c8bb1f4e15542ad8e8f1d261a9433186b89f4f22ec2d7896f0b593e6646381611f313e967358e929f4739cc7494fa191821b7c4bf86dc9f3f19cc43d87dc9f3b078445f4f9b92ce3e6a7a9cf5311853e6e2ab8e8f0d3a19a435c4f9988120ff27cbcf631df13e560ee88be9f271cb42f784fb09753e462d085a91de13e3e3958e8e9f1b23047c5893305353e2e14f88c09f133aac21d4f87820a158c4624f85917e082c0f34f8386920d3c77c88c69f03199c35c4f7f84be09647464f7d918a0ddc1bf8d9d072a3a427a7c2691e9d3dee44088c29ef322ec24185cd0b6d3dde45e888f0c293dd674c85e90aaa15427b9c88110cd3dc645f81f102d2078a7b7c5750b793db60ad81e69ed7164c7a64f699d5e228c4188889115d3d9e370897b0dc93d96463886d130e21a27b1c7c30f8a3a3a7b0c6f10dd63a4a7afc8bf02ee04e40ee4f5d9116231a7adc3551eb310841fb4f57884a225c45e4f518eb63d427aac2cb059a3a327a9cf370e823d463af8e929e9f098c7464f4d8aea1f142a84f4b8b8e25ac2e04f4981b603747484f47925218027a2c42307ed3d0e33888050fbd3d061fb8f3f85920b1c7464f3d917a06ec48881b69e770d3c3e088c49e731b8c4604f3791861cf473587409e6b0a941558e909e6735346ae4ee19dc22eba798cee117593cbe7708baa9e5b3b845d44f2b9dc22e9a75aceb515893ca675a8ac29e4f3ad45604f259d6a2afa791ceb515793ace7598ab69e433acc55a4f1f9d662aca78eceb31561)) (q (ReplayFast.packedGroup 6 0x341c86f8cfca03f407c68850e9a1d2341486f8cfaa1d3407c6874f039e06340c86f8cf89e07407c6864ebb9d7643846504ebba02232b2782cf0521c2327a782d011195537c66f890e1193537c68088ca69e2b3c546f88ee5179937c68728bda9e2b438c5f44f1d9e3a3c547728bca9e2b43945ec4f1da1c62f9a78fcf1f1e3a3b945e44f1da1ca2f5a78fd0e317c93c9e7938f1f1dca2f1a78fd0e517a93c9e8718be29dc33b84793910b17253c9e8738ba09e633cc4793910b17213c9e8738b9e9e5f3cbc793910b171d3c9e8738b9c9e5b3cb4793910b17193c9e8738b9a9e4b3c947938f1715463c7a792cebd159d435e86b8f251e3a3c5455050d79d7a2b32784cf0921ae37c47828ebb1e0643a28eec34f0f7623128edccff21fe3402830c77120c143460f881ef03ea434445d5071a0e222f27a0c8c7083e3d026c9c8bf076e0eec09d8d92a3b33a64099810901e944166318c65214e44128ebce9b0d5219fc33051d5917e04b4788511f918621ec88f51d39d2e12fc25d50c38b92430a8e8c2c5065a43ea8e7ce9700ae0142864ce9b2191473618a9046a18b22ec2e690c4a3973a5c040806700a141b601c803b20ae41b446050b59d2e42d2833ce9700d60142843ce97210d423e84788c6a0d32004401906920cd3fe67578ff89f433e844604fe99d2e3fa27c1c3431f053e4e74b8f929dcf3b9c45d51c9917a0e241c581b09db3081c76c4f4d9d323d327b5ce991ed53d6e7ad88c6a38f0bac47982e4a38b144c4ae8518a38722fc813891703c53ab61898ead079a11028e0c8bb028624240a24ffb8f8a3fea8dfc3fd118d46f61fb88c6a3770ffc46351b98c3a22f28dbc619117946d630d88bca367185c45e51b18b6e22ea8d7ce9b0cc13aa67548844a35b1f7c46251ab9d56227a8d4cea30d35469e36e88c0a34b3ab422051a39d3e13ca8d0c7431185467e39f88c29ed31e9c7b44eff8af63bfa8cece9b0449466e3a088c2a3333a742564ea79d4e1eca7b3cf671181465e37388c0a32b1b7c46051938dc223028c8c3771189463e74c80f4a31b3a842c8518b9d2e01428c4ce95004d461e7518256a30b0dfc462518386ea23128c0c37b118945fe1bc88c4a2fb0df4462517b9d520faa8bcc149117545de0a188baa2eb051445d5173828e22ea8b8ce990aa145be0da88bca2db06dc45e516b836622f2752cea5043545a60dc88bca2cf0a6446051658fc623128b1c5b3117545862d688baa2bf16d445d515d8b5e22ea8adc7e51189456675688a6a2af0a844605155852e23028a9c869118d454675788aea29f2194463514d8fb623128a5c86f118d452643588c6a28f219c463514587f2231a8a1c1e3117d3b260f288be9d8b3a5c25d50ed9d5e111a893c033091222ea78bcf17224e2a047688a7714f22a0c29b8a6314ce294c8768a391d8628ea893d1271d8a298c7649127228643b452a8a3d1e12435c6f88f051d7643a478189cf11ce2742764ca4f14a63b2487651439472022451d514182b644fe10381e8a27b050445d513b84da09d47465139813a025c746513786361e2c183513595f6174457e4f9f9f3e2312899c34d1d1944c67578446a25f3a54350849308e93bb62e48eec9c833d2c72085cd1d2544b63b4876f11a544ae4608297053608e46bf8e90a1d343a44f14ec59d8a29aa826d04d1a4944a68268d22a24f3b145364df19be2283a86bd0d7143d449645e806d0422436a891c8c30ce61e5c39e5121833e24340d1511f91860c6c88ec6730e89446e07f8da30341446660a82ad182d445e5a5862b16994456631876118c9444e5a586311699444624386bea21f35e4748510d8bae05647498ea31d21442e5c48def170d44265ac8b5b16962d3459f892b166d441e60a86f3182d44163b588d2a207185445e5101860623ec18550ff87ca20dc46050fd9eaa1002860cf6121823a4a87dc309126a0c0a87cc3b9126e0eca84ec8c104b60cbc84e50f78eba1d644694f599eb2231a87ac8bd00da10b486d50f3917e04b40f781e4a1e322f426e8f76a1df11f435c4def841e22fa788c8bf03ee409a76ac8bf03ee077c767c17902ee3a327facff5118d3afe2bc85bc9d9b04b48134ecb9f0e417a769c29d11813c3674a84749f0f040c7c388ba9e1f0b7c6274eb1917a15c431286189fa33f4445e4eb38e2e1c4c7474eb581a223cc06b4ec1982a0ae460b50eba1d63b0475a8eb31e322aa47588f0f1e1a3b4c7658ecd1d7e2a2453b8a8b14723b3c76a8a3b14f2140c5064ed59426289c76a8a3914ee02ec50d4ed5946a288c5198a4914b63b545374f0d9e1a290c7888ed114ad3c3e7888ed11e1e296c5388ed315153b0675e8ad2a1d72b9c57290eb15aa3b0456b50eb9e322a947908f291d8f3af45684f199e323b1c7628a7121d63c3c52e4ec7950e3b145358a63150a29e44838a769d8b43ac52c8a571d9e43b67858a3ea1d73c2c7868a449e173c2c87590ed1d8a3b1c8748deea1db37c450850eba1ae2882874c9df20ae2782873cb951d4a2e5a872cbcf1d462f42871cbdd21c62f741398bdea1c723043518bdea1c3326419c8c96a1bf437c4628cf7104633d286fccf5079633da826d04d1a42428468f504da09a231a783cd3d1d5a34fa86ecd451d5e351a787cf0d14923c3c86b8ecd14493c3678690dd1be23c1a86ed0d71445) (ReplayFast.packedGroup 6 0x22cc11753239e523cca977cebf0af24bba990cafb0bae2bf298fcb2116514c7645e856d237239342e2531b8812100298cc4931d1d4c5e5a586391699418e631906318c94c567138e2123354c4e7198e2b23354c46080917ca61f46d47219102a61b40cc7169074a617199c8d752c584020834962530984e209ac746530782e205cc746530584023e72981c16502ce3a32980d2ff11760f24462867310464ab297fc48310524af297ece431ca23faa97dcafb0ba62bf297ccc8b2492323297bcbb10cea2eca97ace3323694b161c992c4a5e719cc3f352f18aa645c2977ce050b894b8631192e0a5db19b43608e6f20654bae74990c10cda4ba64ab86be9fbb17242e385bf1d723f72973c55f100e4532945c8bd0c4a4a2a972d1711d1d4b8e10580cca5c318a446952df98b631c2709ce131c0e171a96ec05323154b6e6388c82a53b09bc94e52d9917e082c96bc1351f294b561ed83baa5a709048ce4fbd840e3ef2968c96521314b3e66292cd99a6338a965c32f22014b2687090e91faa47d479490011e654b1e2b09160a58b0e4446852c38c4e3a4a960c5930b2a3a3a95fcb29167d4af635d89750d794aee24a8fa0a57341cc725915aa56f22fc7ca891322854ad63338e8ea56711dc78652b1917a15b431291b8a55f394472291b8a55b1ae470686c0a02f230c7a98f510996405a955cf511d2619b48d052a9825a4a9e1e4905ca54b230c339888520e94a8e24288210d714a863ca8485253f13343208510a53b04d41f183b2a5370f541df83baa53322f42bc84dd1126440a84ac41321294a5e04f820701994a567088e0d0a2549a6462926324d14a4e46188852245411e18a852f208d4a4604680911d194a3e87f83b6a51b45bc487916ca51715c48dc5289a1fe0eda943d0ff07b6469a942c13902763bba941c8c708463fd2920cf610c664902859c4c321663fa2850c87b118e42840b0909ea50305bc0b69246a4ff134c297852ca4fb20d475f527b88f63c3293cc1291d1949de834926308fe471293ac32d010e0c32939c47d1e194946161808d24a149c646184c5110a48e2929d13924a549be46288850ce646b291cc8c30ce648e2936c4c90a5e1452935ce931ec219e48cb5269918a456c8b2866f0abe3a4a933c7b70f723a3a804d00912da46d2932c66723ad49763db925ca4c720144038e92a4c3059c0b29246a38322ec0a9802f2381497e45e916911ee428a92ec66b23ad496e1da8919077544ce1a59132a4b3090c8ce525786ba0d6c7465255813e494e196830ca4a301ac02b9086a49f22ec0fd80f7227949363da8f3b078e2312925c02b026e4622924c7971185491e13b82791d1949163c588c2a4871ef43df8e8ea4833ecc3168f60a47f1ef472fc67d235d396672c8e5f0fe548f66398c571876310a91dc22b2473230c3c59074a46f074c0cc4ef5878e0d0c77a5235997e333a6f8ccb3191e37c2919cc6918f548c661f8c58a45f30fc629522d983630c2915d0e3180948a65f78c04a1cb2fbc60550e7a1ce43928f0cb5116cd47a65a88b6c9e57477c59d4f27964a2cea796cb2516813c4e7898b16a3db2b6c5794ebd9d7a2bb28f7cadb15d947ce8f891f318f947c68f591f118d547ae8f591ef18a947ae8f591ed188147ae88591eb1865442e772910b18393b968718ee5180d438e8718f2d1e4e3cac5dc50e3a1c62fc2796d1e71e5a47a45bf51e7a3ca479c5b451e5a3c647945a951e3a3be478c59e51dfa3be478459351df9e26477c58c4f139e363c4c5814f1b9d7a3c6c5774ebd9e463af456e52279ac2357c74a803b1efe009a886c5d302ae4432811cddd1bb2408a814ce9709a240a2912c7af0e61488e44c8818a09b085c0224f0787ce0af286fc43104613c2e21e80f09e433c8478550d79e42299c86b90df14fd3c8e7908f231e0e29a280fd01f209947de80f91f6a1c343848fb522199ae33a290fccd919cd487666b8ce6a43732e466552199972332290bcc871d7548566308c76a427317c63b521198c231d2907cc5f18e9483661c8c4ca417304461352099826309a903cc131851481678a8bfa9dc32dcc770520396ea3b82900cb4916b947fe5a38b5ca3fb2d245af4f19963e2cc2875d0eb161d3c5e8758b0c9e17299c7914f219e423c2c5204f21947a2952799cd371e653ca669b8d3aa3f747ec57b4ec7a3f62bd2875d1fb21d62be2792cf2515bd47ee8fd8ec71e523c8478b8f19154d47ee7928ae2a3f33c945704f339a723cca7eacd2d1fa9413668e904ca3ef346c82651299a3244a28facd172251407e679901ea1c333c480f50e999de43a2781cced1e053aee64a8eba9e0b324c7825011992240448708c9ca023404465451f398ce47c662891ef987a47b661791eb9832442e6018ee5a1c62fb278acbbf1e293c765de8f1c9e3f2eec78f50e5976e3c9a871cf2b21c643945da8ee5178943968728bd2a1c7438c5f04ee1970a3b82798cb831e613cbe5c08f2ea1cf2df47964f2ba3d23cac8738b7b22162e2a873d0e7173147a65b291e7969e479659c91e39646478658a91df95fe3c4e5758f1b9d7a2b62791ca7d21ad3af686f8ebd1e463c6c54f8a7b1e253af675e8acaa1bf2994783ca3d14a13c264e88f08a1bb273c7844f339e6643747838d42a1bb43746a54f339e66437c7838d40a1bf43746a4501fa03e))) (q (q (ReplayFast.packedGroup 6 0x51fe3d4947d8f1a1e22a3dd1b512d246daa3cc20701a5519627d84c10bc65192a3bc12702563a32a3ac2730d462302a39c8bb090a19148ae5471917a2cd488b8b3f16a94ebe45d8485275d51be0519246a59f43a49f592cea6e722049b9546da6e6230a837c1c120dd51ae462855d20e551a62e4856d0b893f267e488bc9eef22f426d85ef1eed519e39087251d1d519639284db1d89518e09d8d5f04d200aca285341878a4d02884cb5b22122cd459f54618d764d847098e92a8bf1ed4a2ed2630ff5516e4608ed31262410aa2cc88b211d515e45e8207038a106c036916ca8ab026c8c4545386ae4962a28ce8d21024622a27c493289b1654786c4791e19512e76893171d2544be2ca912ea8931e3c2428512a88f0254a22502599b6337485c9024a2ef22ec0fb91769f130bcc7c4544580d2462aa0dc3a51d22204ca0d5443a7d63312a20c06d286d50fe2648e92a87b033447c80cea8773b8c8e35439898619ac747543785ce24c41725429a8522312a1acee3048a50ce3fe896b0fed50c603682e6a85f0f248c8542d918a21ec3da9428a857410c7c590ff1dc61fcaa14d1ad12ce456aa13c77324c6509674e82f11d21508e79a9156a84300dc06a541f8eda3a4a81bc8c30f1640daa0ec0fb0335506e74e8e92a833230c335887b2065505e34091ae9f431e847d05169917a45a4478916ea82b07ec0cd541381f6464277cc8351df13efe6f791b89d4b037c7524e5d8f6a222c4384dfd9bfa39747df54119182441c60f540f8d824ab47378e92a81b22348a7540b81b6018c0695409917e024c9ac54078c924cf2a02c8c702ea3d12a01c7951185500657d8afd02ae056474853ff866a4ff603682e0a12714bc84953fba27a36648bb4d9b8336366c0cf53f981be038446853f7845a460a9facd8d1b1206629f9c8bb020200b49f8c12b22793f36463888d1f9937c67508e92a6eb230c4409374a42f4fa483091aea593230c9b8919ea3b7476c96452f9a5f2485a9cbd39725f237c2781d1db1e05404697c9010a3f343748fc50e7a5ee439a871d0dd25ee3c248718c0a9e3f4bdc78f51e5a1ba3c248f28b6c9e3b4bdc78e5205a5ee4812763d0dd1d8d3c9686e8f24a3f743748fd4ee5a1ba4bdc7848ee4a4573c2486e92f724553cae86e8f091e55478e86e8f0923c547ae78492f721ba47aa885cf0921ba4bdc8858c309d7b3c2486e8ebca3cf437478491e6a7df3c2486e91e516cd3c4e86e8f091e253c6e86e8f091e353c8e86e8f091e453c8686e8f091e41477e86e8f0923be2d0278ccf171e3143868ed90e0a03f476c80f51f7a3b647da874d1db21d1486e9cb921aa4334e5c90c4f05a5f23c1275dd2f919123aea9f6d39719694fae9cb8cb6a7d319d446153e788520f64198821521d94f96085918e9afb44f46be9172a7c722fc1e38265204e0ed405180a522654f864618e8f279a199c83a53df827204ec74653dd91760f4489e8031006a3eba9edd03f16b14f1e45d90c508fe17349e353d986520c0a9ebce9324c619e43fc53d5866a034c068806900763a329e9c8bb03ee04b489e53d18cfe4c2a9e7d19f12ea466a9e6c71b0e3a3a3a9e5c88d268f21ec9a353c9917646c49e3c96721314f161f1813707654dce3c69372a787230424a8835234d4f066f7864b22d94efe5a581d316994ef613082671d19470e45f81f123854eee45e888d0af246e29dcca790a6e29da9dbc7b524c645929dad2431d1e19ac3f353b3917e04d41028ec8a76319c474953af8c8245729d6c8bf040e02148a153ab879e04b49d4c3b512920eda9d3c2a7055223429d2c7a10f114e8e33a8eb720e94e8602d9074a73f01640e181a2a73b44646048beb17e543ae60f8c2122322fac9145395a36625c488150618d3a1a847474e7d9cfa41829cdc265062a3f0e7e183069e2f437478b939b15d24e649ca90eaa7373b1c8755399a6622b529cbccaf23ba32c286eca9b1f0e2a72784cf09090e437297bd2f711854e5679291faa5574aac461539389fe13647625391810a04ac9bc538f825a4e361ed83bca71714042489272a71344d456b5387917600a41e4810122794e1646184cb27071dcc8545381864a0c329bfc50109223c329bec6630cee46ba733ce670ff54dee27f85011d1d4bb697688c2a6f300ec0149188a6ef14cc29a88d2a6eb230c33a9373899a41d29b8c95d20654dbe7378e69233d3fa626c8fe8a6db1a0c3ff536b917e04d49b4c20b1fe14d9e4119362a6cb22ec41085611f4d4d8e1e588c4a6c31aec73486b8a6bf08fc8ce4e0d9c223834287535d8b9215bc2df4e439c8616fa96ec05f25b9399e73387f2a6b710542018400a6b322fc0fb812d1f394d5e096935587920ed29a9c26f26a30ca4880534f8b9215b42e3534d9b423a429a5c5c90ada3bc2975cf6125d54d267b08e930cde1b02945d28b11794d1e3da9152a517223494552e9a5d21b0297fc6f125fd4d161588e90a68722ec2e4855b1dce255c8d85341877e234296bc8bf040a4b5a99fc5c91d254cf62e585c0a677338c6728fdf199a334286bc665235d3b465a5863516993c867908ed121ad4ce65f98c08a66f2bec2ec8afca66b156c999c6411df54cc657d815515f94cbe63182f518c94cb6216824505c22504176532b8ade1fec72785c4a6533304668532780da0332992c8c30cea) (ReplayFast.packedGroup 6 0x22f43259298ab3322fc0f788bf02d23b32acbd3e926e5540e1879502a7e322ec01493f09be30bc43b68df0a3e3415c06a4f9380de01b47c988bc9e13124c93d53fd885a4ff293dc4fd24f54bde7978b5516d5437645f816929e14dce9b988c2ab27230c2669592a02347ec80890dd25ee3c248f88c809e5f47ec7975397a3f64e5a873d1fb21cd3cc68fd8f30a40747ec9014ee1a3f63b82772d1fb1dc948ae8fd922aa21747ec8855593ab26230aacac8c31d6e564e4409074ab2321cc9bb547f89f251faac7c4f90f1e1e226f8cdf11d21563611a919cab1722fc1028f94ab1322fc0b481f129e1561e0369478ab0b39447495583a6ce0f249b09581890a22eaabfc795090a1442abec8c711021c3c8a9557b84de0f8c8104f73918e1c547b952e3807a4b8aabcc16f059201a48e75577918a03fc1cb917caaeb4454627531f96b2442488b931eaae7108c2bb88bc9b8f37246e3917c9f7f3e7480e8fbeaae33d848608483257938b671687350e66503aab7c409083e0b040b48400a95b123ca564f579eae10843fa556da6ce0f1c855556b879e04b41da556995f6177c57e5567a07e2d52ab2c5070a0a4f22ab1d33f1dad55863558493234d557e39b873520e555763f989890fe948d666f8ce120ca32f491a555b99b6337440a941aaab3305460b8ec12689555e2e385c520ae43fc8aa55559bde3dda8afd1b112ae457a955cde71bd64aaaaa9c48f0b9a1702a1fd43f1185365e45e820722da365c86d55519d6e1442aa7cd9d2309553675c905caa9752442878ec32856450aa1fd43f1ea5552624894fcaa0b230c3ad9504aa8f081c86d52e59bb237742c985570ae64b926c6cd8d22d955160309492aa8707140df88d09da723048ab88eb1da555062f485eb1d1d54fe60a907d182d54f62ad86252a7717248c655399bde3dc2a9bd4f912aa49b2a9ac06d065a0b82a99c66d0ece46828fdcb7928562dda90dd21b23f654c457851fba3f62c22a98cafb15fa2474574552f985a0b14615541b99b6506c66e52e5a4864b92a96c8c50ac219cc8a6d14d131241caa95c09f117d54a640388c324c613247a9552783de027c0969140aa4b383c7495523a1fe0eca71ece1b1c7a3a3a9f2c15d06b24f928bcc8bb224e07ec8bc5245a48a1b02a90d0ff07b61feaa8fc30d06320c44468551d918e1ed478f551b846e4672959c6a725654b561aa92d4a6f304c49bc5165918a46b44bb91649f333e644635519918200f419791549d8b130c7625517865a35e2a8ac8bf012607dc80ec8bf203a3e727decfbd117d544e45f81ef2606409aa88c6671d6646baa87c49529f95436a4a950b98da31bc88a8c4f245d542645f81f12102409aa83c8bb0b9215748af4e579cae230ca0c887b1cca50fc83a55058ce24b22a81c31311a1540645f81f10126409aa7fc63f1ffd53f63258ebea9f7024c9cd54f9899214bc28b53b1918a21ec93193b7285a15749d854f786ae0d64a5b54ef8e2a53baa7ac8bf013e4daaa79cb4b039e2d32a78c8bf204e23fc76454ef90f63c7aa76c8c70812520a8fec78b1185480690091fd16962d345a18b3712562cd2a75d07f237953a6462887d20e5539e3c587150f1138a62898e290a2153960f8816903d140f641a903c9e3f231c8a3897322954fae60a8707182d443e777832d2136443a97cd2f927d53aee75d93eaa4333aec90c4f2f9e5e3c7a763cec71611486e8fd8b0aa7d74fac90d4f15a7d6331a8f9d01118d232029cbd39725ee3c2486e91f29e3b3c7497b8f1517f9538e78e8bf8a7db3c745fb5011a0224fb2782cc851e0952de05194b6a85707f432288baa06f230c3c586670d4a503c81b4f8d9f1a50aa9dac87b276949ae93588c0a9633794a5852579ace495aa06c8c702d65032a70c8bf03e24c0c8a14e7d9c9e39f29dbd3b711894e2e2ca938aa6f3020c9bc53d18d3a4f429a3d347118d4f2e9e588c6a47f1c9c91f52658e264992925c26924954dbe87f83ba9e873d0c462512f88fa44baa0dc3a728354f3e9e788c2a6e305cc05182c320cd39be73488c31cde4dc49b750bd868e0afc12190bca4bb1c4c92e51eda3f247b2a6fc4c309b63e4aa6ec06101a53cf679e88bca72b37bc10393951179536e2bd85792146536610388bca9af222c8a554d581aa23fc06754d3813e0c22a68c8812291533e1ab83591d1953361ea83df26bd532e463907f228953267e293caa98f422c1db54c5a0fe4672a61c87b118d5306463870f11164d1aa5fc88b1ec952f67a794bb878e0ed2a5ccc831e0952c6a5888c4a6bf07cc0f588d0a4af495c9af54b7814a3a32a5ac88122a552ce38788c6a963498c2af91aca95f399c74954ad8b9a170a79ec2071e7952ae01d80d4a953383c70185c6a94f15a497854a586a20d4c74654a3865e0c32a50c0a32315527e103809f065e034aa4ec09501363a32951c6732545526e06988e901a94cc697c9218a91b5234a4388d09e373c6c789904126622ba2a4cc0d311d6035aa4bcc6d292b4fb463f9010a51b4a3445e54939ae635ac45e820720e1524628a89550a2d4cfe2e6933ea91f29e40738a76a5b74b6c7825487982a521c60b548d982e305415a948ba20e2302a44cc151276305aa43c6f3056e2302919d233272d521638c88c2a0a31a9c8285483918e451449f91bea90323043d484952325)) (q (ReplayFast.packedGroup 6 0x595645d85cd08fe4262b18c96d2c614e265749388aca7382428a5651ab8e409c0f788bea0e3426c838564f8f361e34182564d8f1a14429c4cebd2711592e7a884c920ed59263cd878d060d397e3358e5eac131334b045647814a4c0a9d9c8bf02b64eca991d01f22524c8a8c0cc6305e231929c4d04127124602875cc0111822fd460490eaac63379c6f59630ac8b41643c45643a61a3d82a12cc6318ca4cbca1290629fd3130c7f456418ce641d2b1fc66b0cfe46bab1ed5fd2c775414a1f538389924e0ab1cc42f0846423ab1bc5d30bae3a4a91fc66b247d58d65a595df169958ce2458e8eac63498c3fe8e490cf215c4749518f81ee463ab17c2c11fe958b619693269c873a7c7494e4d9c9a390ab15ceef06054f66162871527b158a679b93131d25589e3ca93e0ac4b524428b84872279588e915922cac431d4c7e4561f9c06143ab0ec4fd08f61442b0dc7512bb55866335946cac2f204c74956158dee3a4a982c8bf03da4c12991cfd520024c8ab09ce0b0b7d438e79f90c8a46b33346689234a3eb47d480051db87be4e9a808d09510f6464278dc2c126a538de196908c9dfb415c77e5181a30238dc78d552faa5e460471b9010a72f54bc71b9181272d413e82791daa45b54bc91651fba30238dc8fd90e2a3cb38dc8c091e4a41b54bc9065013aa5e404a915ce37230248aa795ce3723023caa8f1ce372302478a8f5d52f230238dc8fd91ea9d7b38dc75e51e79c6e46048f353ef9c6e46049f74f139c6e46047894f219c6e3c82820d1812081477e8c08e3723bd3c668c08f189e2f460478b8b1f16653f568278fd4a003413c8005611aa5e30d2b07d181163958368c08b1aac1754bc61b54a180be0154a5056098f2a4a92b03ce0d232939a67068f511d2639a48d056058d061ff2b01c8c72376249c8a25601860a240418555ff865e027c18155fd8ade201cace52c38c4a4b0aafdc02d244d57e607c918eabef00b404e9226abeb04042049190a9bb080c07194dcabe744e4181510b865a4032772d1812a5e38dc772922d2bc6442aaf8d03f166957be5ab8b211e4d53a62ac94e8a3d347a479755ed8af616f2af5c3d1227957a619990ecabcf22f4086925eabcb19ccad554d1918e1c54a6855e397fe5224600504fa09e349c44a8d28a09f413c45e5109968a4422af0cf6120fa23041ed826f048a0ca48ab55df83a6073c74854ed82d253b2aedc8c30e161e348cd51819622571c58953db917a2cdc5a193daab8f05ac45f554da3ba5532ad3c8c70582108cad955b5982a1bfc60b4e1f9c3e56d446355b3918e56cc8de4e1f9186387cad395c71cda51d413788c1106a19e47338e3b23023a3aae3c8bf2b8e0cb4aed82c5013e0c0a8c0d3cd235d569ead388bea30b46144869180ab4f571caed82c5065a569c04f90faabbb15ec92f55db9cda56dc96455a7ab8e0b1419695a728ea22fc04f8302ab4f230cae08e6d0f2a569a8cfd0570926516a70bc42322c9387eadb8e6d1c3e385c8cf55d98efe1dd481955d7a886334aaeac6a90d563a3aae3d5c72b6a231aae3d5b71cda571cad555d3a6ee18fca2455d1917e081cae7d49d228549e60989278ab9b478487355cb84ba4e9c46883d522ad513e27e86ab289d572689993df0769571e38a88c2ab8b23144029428ab870ba447b82eaab83398c7389432ab7f22fc103809f256d56f6103812d03ee02140f455b79cca39cca1951fda6ce0eda780c8c1066a00f478054679d1e519c8d75225859e0c0a780c8c107c609748aa51d981f64762851d06f21453c8e7918e3794723b0c51d556796562cfcab34e6d9cc239b4a195477892a1eb4374554780da551aadcd3ed18194c4646283c926214ffe0438308ab6b56d46f58de727fe50cc93188c50846058c8b253ffab6a19ec33c88c11dc6108c16093feab473a3403582e0a2cb0d24160931aab67251c84f55b59bda22f42bc8e67106a43fcada94330cf6399433b8e611cc656cc8b288bd0af2399c41a88c121fe56d4a1995b3118e0974ad183c706920eeaad1c8bd0af2399c41a88c104ba43fcada94331cc250a445d95a3117d45968b288c72b72231c4609477118e1024a1491ad22b622ec7c38e371e024d9c2b3922523fa3a3c8178e1f279d51dea41834906c20d7ca1491ad22b622ec7c38e371e024d9c2b3922523fa3a3c45f8e9728ee56da8b2c5e7118e17d48b295bb869253b2adcc169117d56de89d83b6a3fb375c74a948504de47f2ad8cf3503964e9a8fec8c7076e04a479f872f25914ee646190a91306467aad9ce651cc22304ad988c30e2a56aaad9c26f065222fc7328e61013e56ca791cf231e424ee4531548588f61a9c3c786beab6b22f42bc8e67106a230487f8de71bd6498c7398e6d1ce22314ada948523fa1c5446151fd9cda39cc8fe9032ab6b09bc45f902102760ca4ada83c7077644cc051830706060c5cad855b5865222fc1379021025a22ec09d88c32b66028c89983bb090a1e549b386b6ab67230c18383030f2e56c61629032ab5f0d249545485918a39b473988bf290a56ae461878b206552164638349290a1024ad555ad9d2e3a3aad5c16b22894e2e353938aab5313743ab55a788f61afaad2c3c706920eeaad1c12d079e0edaa1cc8c3259250e483b55a19bde3fc2acfd42b29e156763fc897d0ff5566e1888306a533) (ReplayFast.packedGroup 6 0x41cc725940eae0b1324b82574989921d7c3a35747980223045fa972918122fac88c96c6a863108ca1857459d1e499c2ac9072ae1f22fc096959911fe5c3a941d09510f6520aa0bc66b282d5cee0f7973a9feb3fd49418e57117a15e4aae5743a12a21ec8a257418af2399a799c2650146029483f956aac0b222cb024fd59faa3ccab96c5792e5958c6b1896e2ae7f15bc3fa573d842201b41969070ae77527489f5739898641d2a38d4712d395cde4a59144ae6b096ca5157339e4247ba753cc232c1d5cc616097309eb33d547ac50b7a16e3a9ab98c41f23795cbe5f59728ae5b224c341955cadb7415c2df4f2d96422ca479696daae5731746385729a1ca5b1cb089107180248a2b93cb2123c65734af893ee9d4f150475355ab8f1656ac4af91a0ab6356c40e493a6ae4b37a46f1943ea21b443457d572395f658dc57e520d86524032a88c6a51bc2544278ec8bf02d25402a99c8c30f2254ca972cde10bda4b92a31cd631ac2518a901d2031e393b867708f1ca40b480c9024f299dc248127eacfd51e51582eb05920cae43582c624560fac16311a763cec72c1d486e90d960e9e632dc4798560d960e583272bc895085e22f2ae5d5cb118139a673488c2aaaf3bc4aab4e5b9cb6395aa75d4eb118d5906b2088c2a95f52bc463563f8f6e58fab44d68911755a2eb4588c29cbf1c3472f55ef9d863ef2adec1752b793c263538f089c2f058470b556f868a55ba807c3cf26ce0f248078fd6ab070f1cac15561aac22302a58cde9296153bea7788c6a42f377c6f09216a7271c5c9c95609ac12230aacfd5c72b3d49ee353927aaaf30204abc54a78b26529ab7bd6f72bdd5a16b4288c29c7b37ec71e55fb825657eab8fc4931d7d4e963c593a4a397015c8e550d3a12a102489188c4a557143c95590d2ae3b10248a24f2f98863cba873c23323395a6602e96989e5f345479753efa7de439ab8dc3a1073e3a42b5dd6bb19b55856b0a96faaacf2d548f452db98ba4b6ab7bd6f72acd3cbe62e8c7129723aecad39706adf73d4493196fb1d2547968f28f2eae33027c8a05717a0ae0332acec8bd112615c4ace8e51236d5c567a8867b0ead5c4e74d971189f613f4747570f917e07bc0b48ec8ae1b056cadf570b8de2123c37457099c324e527e4cdef1f915c1e66688c51976419496657058ebe4682b81d0411e595c0612d9090adff5bfc45f5323a1d23c0c99156ff82ea56fab7ec74b0e9e5572b7dc67b0ce246a28bad17311ca45d2996c329265958466109610adf30b0480056f7add22d52823d0471d2552067b09480adeb29e40748a76ad930cd4b6455fb813657eab79c66d0dd61afab78ca772d2b03acb4a56ef92c23ac2b76ce0f1c0616fab75cea12ab15ba688b8b36a3c3478487350cd99b6337480c83a7074a4332b73d0d524555b9640286790ff956ce46381752b655b8e6f68de71bd64f5a9ffc32d27fd5b8678a8cd2acff0ca412d967ea3c35abc8f05411901a4ddab29d6530a213c4645f90811e215226b08948928215b7e45f80931e21524ea49910eadbb3024b6356dbabde40fc5aa56bd865a5af2b6ccc6318ca5b5e17782f311a157ae45d80312bd553b6a7688c6ac5f231c20f962eadab3a8474856d396de3cc2b68c32d013e3bbc87d4df185ea37c2b67cb052c1949669de9258ab473bbcad156cda606463ab65c40508015b2616496bca21b443457e5393898a4e4a92bcf3f24ae3a32b63cc1f2c215b161088ef6ad87231c4468fc5214947c603791f0a3a713448e956c1a3de4102b5fcd871b2250da9c9c5e32725461e1529186ad7b01a4170516b923e45aa892c8bd02ba042489256bbad223372b5cc32d227243eab5bd13928895ad68208b2aad67426c83756b18fae1f5483a56afa0823c9a9f5cc15182e4fac38188d2ad5b318c632932f1be14006196809f21f544a68949000ad572fd46044df18ee637c28b7c4c90ee641daaf6d5ed22dd5aa662b96a7983e584462156a5982a0ac460b50eba1d65842b20c87b2c815a8e977932aad43498c3fc569fac6a3a8ca2555ef965657ba9f9c8bb03de4fcaaf7cb3528e22cfcaf7569d96d63cbab4dd04116562cfab4cc05523155a5e0368d969ee7231caa08f72ad2b03b44685693847a4672a57c415080a427a8f3d1e721cd4cae99594aea09f025c03480cca59b4874a2192cd209d5a461d283a71d214da645f809f26d15a3e77182e0ad1b120435d568b8ce621ec98656898b9215748b156879ce640cab42cc4518ae30eca85568380c6526a925c0390106492a871d0e31d195a062628f36acff0b0418a8093061950f6036943ca45b02140f89140a567122c9595413918a1024a09522ba4563b94916967da2322faaafad5f5118959ee18c91a4acf35234b3bd2292459398633394169ccb39947309032aceb17842f18e8eace719c43f3559b864a566ab38d2ed1d2536967ca8da5204d59be4b485c0acbb19ecb2e4dc99b924612b36c8bf2b8e1794a6c8f94acd7383c2875669ac9e24f4b24566780c23a42a06c16902b6503445e503d892a40f2b32c207013e3e52aa3d5471179598e7118ed8acc311fc29891c4a1af19dc86b565f85820c5493a51718ae645c28c2d185118939067768e93091a3902b2ec8130fe9596e04f910aa5b322fc04f92d89e8b0b047a256598ce642a2b2bc09f1f79)))) (q (q (q (ReplayFast.packedGroup 6 0x55c2738ce631ce21fda970d2e10df63b7a98fc35f219136166c78d8505cd4f6e59493db168a4c7ac17c57b0af2436ab96c8352e594dee747937b24e560b682b84951dd560ae7618302a7fb3bbc9fe56f780b25f4e20797d2a3bf3c8c8fc8af12d9e2cac8ef96f7208160a624288210b71609e7108e27279d60963cb9764b0470f0c1db56bd865a3bbc88051af87ae0eda72fce5f235e3b8c77796bcadd3478cb74568381b65a0a9f7cb3727dd60863d684d50ead45d68ba88bab03f47741a49152a82b015ca0a581d8c5e4902c0dc34307ba0ee2c0ccbeb2f25605e264980ea2cf23048b389391f1549c6461871724e16056461918b1d6e1e3483b5401a80244d445d51e980de14a406655f1911a395c45e806d21354e1e45d81fb270d562e45f94b7260e562a8f2c88d09a61882796c18f02fa53c29d6c8bf03e2056c9d650419e4647e457896cf23de41047968b2123c64794af891e8a13b35ac6b68d6f2139604e9ef922cb023120c9e4552daa5a2312970d2e10dfa3b7ac07c795090a143ac06c0ff072e45fac05c3351dd54e9634f93a4b01304d41db5807a0a2563ac02c4c32afd5f2638197c8acf70f140ff967aa82b0404a0a57df918e3d8cbef534585724d12aa7d54f2321600e07f81cf033146260419188a46f016491b55f39eaa57cac00c8c50ce25712bffd09329215e5615f9794ad4b0a94b5257fda026483abfdc16125195fe60e3918cafef130ca4857f5918a155c3dc9072afe722f40b08417038a45b29e2cd651ad24f12be6c2a505565f327a1cf431d254f161b093c4a6f34de474657f18aae4142760c8c50aba201c85555b1a5c21802be6d7cd2b615a9611c9156af875f0cbb25747ad8e5d1cb528ec12fdf58d4ae654178f6e505abf6d33f21315fae2e691629c7f38fc8b157e99102405abf3c67310f65e7ca07847d248651aabf2d57f090a51242648e4721324d84a9252a38f2a4a8abf1d36707755f8677186832a3154b644288c5104254b2af4c42b2bd15f7e44590a4a3b305748ec57ddadae4682bedc795090a3f5abbac8c710f65dd2becc8c51042155c3df8f9eafaf417c0ce8eb72afd5f5609a83bca8b3231c3879458a1df1a9c87750df9b3a0662992c7951b824c9486f831cafa75f340cc57d1a0a2503abe7d36707755ece09b97b2af9b07440e68e90af9733ac87457c98e0e234a707c47f238a383c9e457c7a4ee41a42649490a1bf437c18f52cb84de4b2aaefd5df20bd39467228e51236540be839902f20e95f1620e88d0af87260c38b8eb320a243babe0c41d2bd15efe4429744af7b03fc74854e5810a5392bddc8c501fe417c6d1917caf7320941dd57b78ad64bc2a1ec33528794f161f193c52f660ecabdac2ab28b557ce19795f2af6704cc74657b186520c32a72c13504165392bd7c34907754d4638a82c526a14f463e193d0a28f45244c69146ade32d54798571b94f229dc074971aa4b34964746571ba91e5c6cb7857ad8ffa25b43fc57ab890214c428957a19e465e82804d0091179408e81193ccaf5322fc0fb96df0126571c7df576d84f25db2bb1c8bb2ec622fc0919368af4f308cb0557a5ab9a445cb934f2bae4e3cac88b95ccabeb19ccafa57a391760f24bc757a1a3da5b3abc7c8bb03de5e3abcfc6730d715e7633986c2af371ed4bc8579986924a9aba9d75311815d8ebb1970f11755e5e45e857925de51be881946f23715e561359692a4c3135c8db5763aec6231c93088baaf2723045ff91072ced5e4645e888d0af23f2c9dd92ef28df3894a375261917e07bc0969260af1f04048b95261917e027ca7892611de55e3698b93bf2219597e132965eaf17491cb2d5789aab23a7ca9f578780ae5d82bc2c8bb079204049e957839bde54ac95b57819e9e55aabbed77d287d5dfe7779444aef7230460091192db94fd66f78ff0a2a31e8c448864d22a135deb4c8e8caefb19b4964546f8ff6399c9578e92aec722f445d88bf025a5d8ca3783c9118a4f2c04f9650a8df22ec45f812d28de027cb28546fa8de22ec45f812d2ec643fcbbe88c52eee07bc080913d1afa45cc04f88c5020222fc0f7812d117a231c44685791fe2544c7df8def04f235dc7e58f3b00de38943fd8e6722a658dc7289095110216fc7499183091a123cb4888c127ea5deabbec8bd117622fc09693cb013e5942bbdc33501a95de645d88bf03ee04b49c39512aeef09dc1a583b4aa134c0ca84546f87b6230445d9763118e51bc3ca93670792403c462847b090221ec33996412d16130c921926322b551be45d88bf025a2524a3783b4a31f22fc0f7930329e151be13c8277117622fc09689492606544ca37838b231d5dd69218f1eab271e54ac9567b882259eabb9c06301a95db613b976caee30c449c0576f8bae16faba9cf612ea541368268322ae935d24931576785825d9abb6c8bf1d9e5b7abb4c36106be5da2b01cd152c061024b8356f1ade229e295dc8c10f5a4aeab74d1e92dd24792bb5cee30d0654d2bb4c8bf296e5662bb3c32d28615d96986940f20655d8eb8788baaec309dcb5b9246aebf31b4782575dad0a3c12768ced121a95d6e04394a2aeb322fc0969514aeaf538c606575598de3c12b75d6eb2a7d5d4e2478f38aea30d8483f974f9e7e5112871d07f21c55d3645f812d1e39463e094918eae974d9c1e783c922b6) (ReplayFast.packedGroup 6 0x122c2e15871891a17347a5573f902a5cfaa13c4d70ebe1d5a721d13b07654cde99b8e43280146960fc91a4a7f73a3c33e9466ab1f1ea434f958e9f3b37bc7ce4d8184ee0afcc15577fa6ce41726cac8bd11265e5aaf8d2e51d1d5afe03495169be737cc885555d9be6231a72ec33722613b2e1eb83e111a14836137920c9be70d5413b82791d9e5cc2afcce8d226657e282ac2c52796230abcfc78b2f3d4c2e830930aa76f4edc749516ba2d6436a7d1d5c71f454a1e6f7820b24f937de14a8df6a0e722fc04291d50b2a22ea6fbc293019940be8ee87b525522312784cf09106a40bc3c388bf0f421aac341888b1d2a37dc09e91a704de41cc94390210766415446288070ffa1ffc1c18357070e15c49819546a0e720d46fb87230f421aac839902f0f0e1a0c37486eb0de237cc4458e931d961d5c26b8e231c4222f428b97591cb94a1e34191a711164a1c897856f11763be4aae91dd254e231272ed12f11753b2e3af88c2a05f1c8c3d090730d5613f43c450738f16230a7d1c3f5229d5cde4639737213d5e763ca848510425e72a76c8c7069253b28c5ce57083e55cc7245239aec60ee2811ce57083e55727ccce5711263e6445e5525a38a38a4a9255f5a7d257d28c1c42d2b4536ee1ac83b29b6b36d46dd9182a1671c74859562f918e0d54b174eeb9dc61a0cae150ed865643b2be2c4152f896136c268eeaa7133c8c9c4539f82b607c49cf546b918a55dc497980cae3b5c7446352dd9c66389c8d956b99dde5ae272fd03f262e22f2948c36106be4a4472f910b25ba397ca35902306c20d7c9488349118a19cc43d83ef07ea0fc41f991dd0f161a9434f878311820cbcaec9239261a3adc8c59379117654b44108fa320e640bc74e8ecb10e23974b5f888d2be2365272fd02325ba0d841af9291069223141fa83f123ba51d413c826f248e230474b8e5f1d1e5f648ea88baa047408c74a907f06c20d7c94883f52efd408e74a805720fd4b761b0835f25220fd496e8e9520fe015cbbf52dd86c20d7c94892dd248e3bca96ec70f07e60fd41b0835f25224b741a493cd2fb21c549a988c1118a19cc1aa83f11de60ec41d5832d0612492492888bd20465d8475b80b31b0202dc85693fb284e0b9aa35c3f307ea0d841af929106924774a3591d5117551ae462867310f62084a359825065a0c32c37d06120a24d4c46052b7a0ae125410380cc9f433e844604e5f8cd6397a763cec715f6486c7928ad715aa246c57e51df91861e5c18e5041918a0f2c4155825862a6092be1d7c311855f96bf288baafdb1ab433686af2fd9580eb0188c6ae7b5cf445e537ba0a24deab74d6e920815df646187952ef9383e70788baa4b33bbc92c5745ae8a2312b9dc15b2e756116c2288be9e273c4c8ef58399e2660e2ba3d74711815d4e6f29752aeff357cbbf581d8d3e51d418155f1911657c2745ce8b30395a96b5288c0b017602c460580db01a23129d2c70b27494b9e97388c4ae0b5c144615731ae62231aac9d59311855c966f597249cc31c3473055e5abca230aa3dd47b11794c7e163931ea3d337bc8f451d9869a47629e8c71b27a1472e0af91caaa23376ca8854d7a9ae231a6b7cd6f1ad65002a3cc57b029a170a927c031249d589628a942b2c495aceb5981bcab5756ac4615173a2e622fc137827904ee0c04a3a947911821ea49e1867f040e4adaa3cc26f118220d4180827904ee22fc98392d705f20bf4a3a908900da081cbb098452b7e574494b94791d6e04f445d942b20ae02ac861878f090a552c288853d0a861df493552b7a60e3e5495b914327be22eca158e9726e260f40c8818d0306230c27c97d6a2e709e413b88bf05fa0c04a0283b1308935f68be8d7d22e535ee8ab8d7b22a961b60369516b0d7498c749867b286561a61d98915077549a646287b510fa49a2c33c09f117d61969f488c320ea05a4ba15861b0c2231ac31c3c7077561867e28fcca0f34fa483c88c2a2b3207c43b9158b0bf15748c6585d878e57228a3d147118d3c163da94d6aa17542c782559190ee5642c2dc55d1dad5b062cd859d0a214e269c496c0a4ef18fc93b5859a7be0ecac2bd147118d45663219158b0ab1bf47545853869652f2c28c27b22ad613ea159142a76750ac9d953b78aba4eda9a6d33f22c535f66be934cb09b09bc4605519918209bca8c584ba60e44faa8cc3e32a31612613795feb08f4fa49745845840e4c1c7ca568d9d2641f4b465615ac2a2302851d0a31179456e1e3834924b55316a628e8cab67231c16095b29dd723041948eea9f4751ac7d1915ab087155c7b558419ad2358c79f842305c1365e6f18de520f94d8e41293629b634d9c1da5535813e0cb416088bd040e54d4bb3806d1af236c46cb8e90b07f3ae41da548191821a7ca404f1186be0d841fa8f10ad832ba445d8ad5226a5b02829c8bb08fe458c8ae864320a5569687f95a49da33cac76895ccb07b4e2c7fd8e8ea8ef20d4a3b5169918e17944468f649b2b22f48378e9120be36548b4583b906a55727bec8c51d2208b47be5839a3be5a72bf3c8c30f16231443d88212bca5a2cbf3583798de5252c1ac683118160ce714933ea3af594c7d54f8f9ec63a3c7c791d6a6f344ec9bc537391861c549b9577381b65dca8c5c069231542164628101210960c634f94e6af9b5f340d04edf8d3e)) (q (ReplayFast.packedGroup 6 0x964b494e5d841a397282ac2c120a956eeadd88c6aea7378cba94f6b85865ada7f4c71d1fd13e8e8ee8fa2a82f1c34a0b518b826a4932c70c7b522d15d169009744b16707dcc594ee18bea17cc7d35745ae8a3b82846c265211937ee79091f89d9f0afc93a4f83917a2cdc81f98929d3322f459a91173125413682691dea79b22fc9e6809f2b314f3645f809f117e4f3474c8f83118222ec42a885f10c61c54162832d06120c0cbec834904f209dc9238ecf26b6164c6fd88bf0e2a0b14196830304f209dc76792d89bf737ec1d684091c2e4594c7088bd231637bc7fd8f6b2a1e610c7c396bf1b06636ac70d56f1c2e63826fdc79b1b4a3e548138def2856373c6fd8dd322c937ee6fd8485062255bc70b91651ede55cc7dd4dfb86924d0446883b921fe0f4c70b9796b1c320d4bcb56cb882a5b2a9e6c8bf279a22ec23e871d1f0623048308e950e2a1c6c16298e1014e37ec6fa8d8131ca638a6c0d0b120020cb4b2d8d811d9e4b64bd292a3118a0cb43ca80a7118204e49ef976100d23adc70b88bd106a4a1ca4d90c3309e35f428757a59f2a595c6f7927d1179478e8f197a4b1cb04e438a82c5065a55e4c5558e3a79a638405381f102d2409ac70c8bb1f0644bc4604f838e2a54ac90655258f2a54928afd15f117539161a18e451f0562c61e798b09edf20d47b758df906a52b2722ce452c0945d62ba8ef8ac3f3804b0f4f6f9ede15d42e28e0526554fbe41a95531dda3a4aa09c35328255e96bd293eea01f4fa4a625179a2f2403c8ba58dd9b46417ac6dd69122f963667108e2b236956069b383c92b023f5a6bec5430a7a4baa8cbd1971af9526eb01949b1bde49f2afcd2792bf15b1601e96c4a32f36dc8c84fb391823ecc82c9196acb32214b2c58d7a1323e1c9b39190b1ab4d9c1e386c0b1a722fc042936aa4d3231443e87b524d23a4c4bb94b0aa370d0c13b82272a3563468ee90f89c5312147145489aef65224b6352b9a5725d92c67c8c1055e455a6bbceef1aed63367618f94a2e33a3c2aa9170a3a3231c2f291d1279560ee2bc983aa4530d542005611ad8e5844af19228b1970c54bad5317a62e4efcaad55699ade55a4b4f50f1917a192c2b990f09fd317bc7f455a9912656a2935c8c11ec23d9c41a848f24d55ade6b38d652d6d4a9e89992a6b1933d8c46358c79f8a453ac62c8c510423b02c61d55312d252b2c60d42b228562fe13293aa9dd343fc82b86db1dd137e675b80570a2937fe6ff8df91e95580e19680d29eeb15cc7ba52c7a6ce0f1c1e788c51176190496357078c6a071c45e509184de42427adcceb118e058468a8f5b2e0e0d24b0150db870e436aafac3c92be962f660088c1240e482cb3e93ecb177200487b582387aa608a774c8c106523ba2c5cd303239d62de19682bf060562d6bb183bc9f0b048c7c25079845241e446257ab918208f4bd558b3825a4072c58d279076d49fe325927eb15f3b3c8ea51c785d2471c0378e5722055eae13691549e4f2ba489a98a8ae8b4f6cb69522da45a2cd2c19d8332131433e1e983d911a157d61a495f49c9f378c2408e4f0d6e381c2df5609918a230cb0492830ce61c4c8679744a3cf2b548f35389a7123c9a6c3c8bd00ca361c8b6526d918a1e54339926d2f564ae47494f419ad2358c463835b1e8153a6a7488c4b15b37b46f49636a41322ec23c93c8aac3230434188352ac1481e90392092bc63032a3bc68328ed490646087a90cfe57548d3504ba7d21adaa87c8352a1d610619a806d047a61028f7cf2323dd3a2e37786ed1d16412c920540f9c66503ac55d247220151f6385947cadab523cb7a96d521a962a657896ceafef1e3427d97f6ad2f5a5c45e55dd9f6a3afcaee58a784c64672c52d1dd06aa50caaf9d849059657cac51d0ff30f962861628723309157b694695ecb13f3adc83d589d91161c3c438589b825a027cb284ffda1263ff28a6d14d118962660ad81f12285625e1969586acaf595c45f503391861c2c819538d84ba4e32c4ac5cd2331624e5a18b589b235bd4b4f553d8ada54f2b6ec8c117fe441cb6e4d879b0e36441735745918a49c4ba25891a3ba0ed299bd569266d479e590903f23cd623e93187feb11b22f42119546af5b498cbd6500ba016231ac45c8070ade3faa811c8c7280a46f445e857920453d167a288c6a6ff1a9c9bf588989864142c43d13511755516aa288bca2bb457445d56e58f6a5b92c42c3db04de0ecac41c8bb090a45827accf59118d60a62ae9828b10343fc8ab55eb91760404af54f818f2a3e0290bc7c30cfe485a9d7c8210ac24eba9c6c3c727194576242915ca1cf089c873558d844e5632c3fd5d50f42469ac3eceb907654d169a29166a2e34b048b85085918a08a484253ffadd65b1aa52d4a51d1a3cfcb49c2292d25493e92788bab0eb35cc6ba88c104ba3cd411d83db1da5402e20f900aa6a746e47129102af5f0994bd7557b826a55ea857cf8702023e9a7f9ce93267e381c2e14e4f9c9e1adc7f990aeb0f3027c77951d1858a1c548e888210ce61c54c3c879b058a4d4c18a88c11fae11f47fd93cca3a34a8432084cd1d864744c3a58798c821c541629879099a4ffcc3ac32d30e961ee9819500b0f31c5416282652c0161de9508641099a258cc075875a54655fca3a982aaf5f0f1cbd75365917612149b258738b9a) (ReplayFast.packedGroup 6 0x56349f48485077643fc1ed954b1d6e13242619121065209bc9428303294a230cb3493d902b604b475c942b03ae07ac7f2848506525b5cae1888b0eb61d7499f9099103a209caee84f91ff24ddaaeec15b30da3bdc036906f20ae536c2e14fe5a592425443c8fe5312e61b477b8dc120de415c46895dd033a49eca2b860b1f0e3d347475121a28644840d381a92a8636f4176554b82b642b41039143309e552c0f58faf2dae625c03690492d2940ee9ef8e9726e23adc81d942b03ae07ac0c1818d03223ff46db8f891ec613f48684f8980d6540c20d982f22da2234a9083a31f126054c6d4db791861214b20957f1f5e46448be905b1b6e4c927fec26f077540ee0ad81392ba13f96242938b1d1e3d8c7f285752076399c7fe5377a6ee5122824c41b05d948ee91d9794b1f3081c1a5834d296e63e49b893df1fe163e6461826f06960d34a5b98f91f861e2c75b9049308a50ac0f884851f5d61161a5834d296e09bcc7c94a502b644fab62d5b7212563e60ad820701720d2c1a694b720921e6c75b984f090a3eba824c20706960d34a5b9049260e0ca41378eef061a625c8999371015a613c6e0879b00da4a5c82b830331f25b14ad988c327b20d241a191dd2e32611475c83af2286081caf493711b123adc03688c32b660ca40c681910306536c8ae8833106a615472b841b26be633c7488ea12b6e383429e9816b0ab01b4461832922da2234c2a85430a7a56dc99f8e931e963a843058e91268e36d28aed371030656ccaee85c322ba395c733933f0a7a605a8aed16d111a182cba090a5267e1e1c29e8df89c1b3a4c99f847f1c1a150c8cc55b7ab6e39b48d04db5847236d41765855911a52443c384fd0f0a429478f96c30c161814306887910ea435c7a58fe1267e1da48d15049865201b401d9296a077221c444848509f23ff4a2485330a6a40ec7f09049103a6152beac26f07c65f52b8cc09f2e3162668f19676a53b12149c59406ae330f2445d83c7078a0efc9b395b3065209bcb8c989700da081c94b9057253a3ae41d49285294a57a4181879b1b82230c9ec815b1c2e550cc4c8485309e457493d90af1eda22ec2ff8ee1253e1e1cc2b4f6dafca3db427d878522863d8c7c0935f318e515a7b6d4492fae103cb4a57e58f0e1e0cbf2529d840e3fc2b8cc15b065209bcb8c8303250a081c7ca5719ae321e2c461571991860f2445d9719090a4a747b698f702b64b5c1e488bb2e3213e4a9b83c7090a056c9b395b304de4e2c7b18d8b253a40c47b68fa71f2a37bca038e350aea400c72058f789863ebaa03d0511f023a3ab8cc1f1253a5c62ad9c8c7084656ca94ec945253a0f2445d832904de0ea494294a5280a0c0c3cd940731ee0f2445d832904de4a1418181391ace01ac0b993711d6e473c46184f92afe50acae858f7a7be08f4bca958d118635ec9f4837106da4f64c7b815b20de07c482f95950349501e1e488bb065209bc9428303294a1e6c4a294051d72125441a869f280e430c92883c70d3e20d49b3894504de5e5446193e927b26354bb286ef0dda21e443a8ff7305949469ef93711d6e49441e488bb09f2560cbff582d9ff2234a6c5c945253a09bc1ed8fed30fa362c13794a50f360ca421695b3305a0f2445d8945106a430c8c1979527d256028c1c32904de4a14181869f027604e412293df230601ac445900528ee1a0c99698212bc1362e94283db048a10b44a2832904de35ec8ab8d8b065209bc181842d2b660f6c12283c911762514a8d979511864fa41b5837106da4f641c798f7020e3a44032939f265a56aa6c5d3df00d64dc41768d8b1b72420c7488107071d63e619a8207293a35e2c7bc4f902b663dac31c34307b60974c3158f7918661dc83781a128565f5aa98d341077558369239356b017415cc055647917e3b24b238ff0ad9f23141a19184ac2f5aec0729024ae7f1fd4b9f96169e473c8cb67960d2a6247baaf6c8bf013e082c7ca53c1a78257b2b39ce9324c659cac7ad5cd28025abac63c88d318d63ceb8192f72d3a63c681f95729f0b3c948fc8ad5149e07ec7c258cf918208e4c6752f390424bca754c82f10363aa2c77cedf25d636b4c6158ed807a16f2c75c41f048a5b22c74d3e921dd639e3da962e9afb5b4cc5e549ba25a4cfa8d5d1ab0eca1d8c74953658c824d926f9c09f1be6231abd2d44f1175638e8f796aeb1cb19cc3c586c09b030b2c9ef96569d8b13ec7625573966a5abaa9dc55d2a753dbe6d8838123f9374e242878f0d75461e1169186b1b745f4497917e9b0722f459b903f167e5bc2b13d62711853c8679096cf2c1a54c4b9958439bf62bc4b068f2715ae5ccabd0c8bb15aa44d4bd057459e325d12b07cc252c1d5c866129720ac173094b05520798465c82a71d4e3240d543ea718c0ea7db4fb490356e9a7da303a798cb571e615a765ab969c9d8f3b1c5964d779d8e2cba78bcec71e2d486e90d8b2cb0cb486c59751eda4363c5a791cf2323d947e679191f89e433c848f64dada6ce43fc1dd4dab9b5636b4c3251c7ab86471a89cd1391aed529694297b0afdb5fb445d4e45a3ba39128b8d67522e149066f09240a7f757549fd530b9bc24c2a7bfcf7f29493c4e78996e8a2eb1f148ba5581878e5602b2cd65911853dd62c98f74b197096cc654f859f0a22fa782cf05118d6266c4c88bead27))) (q (q (ReplayFast.packedGroup 6 0x5f6a874c8bf317e5cb29f2d4f11fe252749f2810b030206f28c1cbff23062302714d75f321d57c6a2795f09f3722eca27848510421a7c3c78fa70aba3e6c27d8e28b217330cc85933b21d24c8c80f92351faa55bc8fa51b1a5ca46c2ca5c5ef1f8a652633f99469d9b22fc0f78eccb28f3d8cca2c8351fa5646665e88c51982642c99d90e923ea64647ea4e3f8b9238fc2e159438af220d424a864b1f696506a37848f1f6964fec1f98c2a36340a47474e4b917615bc2e487f51c9646c2bb7c48f2edd6426908949726626422c9ecb212b9a36448f1578d966a2cfc45e92f72f1a63ca7f2d1f91fc9487ea5c8ebb1e2a5b848708ce3243e3f52c9dc7b5327322042f2888d22b9436e1c190dab2632ffc5f595b92faa64c2c9bd1f51fa964d6b99947f14c564cea4497d4b2632fccc10923d322164bebaf9219321d3b561af83611da964b638599289dab22fc8408ed4a70354fcb3b51af878246bac94c89332514ef69de9380a7334e64791591dabae4194c8e592b862a4ef418652cfaeae2fccc108c0926625b1c90e923d259d64a634187a1284d481e8839206b24f441cbd359259b2e0aea930d2611d25648e91791f2b23b4874c8e5921a4225cacc885755a42648bc90c9755321d4e669cc98a8b23f64047ea590d98ae6354b5352cda41e4b7c99892ccb23b6414671991d1fa964266608f1532124cec870990ca59f6414a5c92cf1fa964768749900a59f4b3cc80591ba3ea3f52c8cd01f322f4884a218fdf19996456a4b90e919824ceac89ccc13211482e5ff88c1220e482ac88d3312972643e90e95d721c2338cc86cfd5243f43a48fa552fa3d631bca9751f398da47ca78acf15243d642e78a8cd4a887510c90f5909a8863352900cc5d18e5484e62d9212a3ff316c6394f199e3247fa8f6d1ed24013c5e78b9200b20f3c6490050e19a2643828fbcd1323ed47d668991f4b20b345487059039a2a47dac80cd1523e963fe3cd877706115f963bb97e4ad434774b5056cd9ac25b32ba7cd5f2e9d43b621590eca2630f648984e419c82230ab20d64111855996b3288bea483377c920538d86864e32762c7171d8945ae8b588bca827504c46258dbb1b62312c68ceb931a14a2675c92889f033e0482f58fda0264842beacbeb2fa963ee92194e8b0ff61fc4604db9a8ea1a7cb005195918246544c08f38a4674d9c1dc547784ee62daa3fc71528fd44c621391309e0740a47b05129878e4d9c76f549580c6039c06950ed842643b2b42cccd189e5a1491794951982334499d90e9203e3f548948f0319be48d466d8cdd28ee48ca8f2d2c323c93b7e3c58edeaa37207482c5337a66e5732beacbf32db948f6627923d2faa316ac10cc4f2426316c61d8ee0afab481cbea97209c0329e42a18a76ab6b2cd445e90eb2d8e56d47958de91c014cb6a4a8cdb19ba31b4a3bc815074e5092802ca7914ee5bd42a196aca9a70cb4a69562397fe23048839622a0bf2ffc460975720bd560616082c51e3d52265fa8c092911460e8839622ae0f2d34b838b4ab05b35d46b99558b1ab378c6f2953ea4a337ac6f6953eab2b35ac6b69558a0bf441c753530ba6163a3a8e7cad523c55776aee94949c03523cb754e079c0e380435b52cda97234549664e6b9cd656a2720c4c50e224f3aabec8c7111655f2801c8810e1e1d1a8bdc39d22f538d69a98e929b17584462158f79ae2556ac63c81d213142ee96190ba9eb3231c1aa8f58a17742ec7494db5ad8e5c82bf4c8c30e1e5fa2bdfc8c50ce65efaadad6c721d656d46da4f81aeae4e72770cbf3207538167028e0121313db6b5a9702a2c338147009160a15f3a84aac4db5a1aa3caa81dd50f20755fee45e806d08465fea9aac34926a9633e03180e5064e033a934cde51bd237b4934527991763a3493c9386b0ab231484196cea2bb42949e68870ad430d241aa96a11189521ea439676ac1f04ec45f51e1917a2cdc81f91e0a73b3a9c9ce960e9b1340fc97b5845964263ca6c6c8bd00c23632992d4892e5d604645d88212a0e4cfcc088e929f1304ec45f521597ea30048758c0918865c8462e9215243231c46398db7a22a313c62b52a79aca358409492a6afd35fa44614ffd9d322c849ed56e997e65ba2c76d05731d95a560d681af01994126171893f05d136366c694989c47143c711947a9f5f14f4263850ea08b1e6c1834d87917a05d4a9a8207065a361a714ce29208943965fa90e49b7b37bc8a1537791821f0c33f8ddf11864f349854fd3911a3f4a86fc88d3075368e6d190dead3302540b39698a14710ac72e5667917a599c85156418f2a59028e0c8bb024a0f3c8e055dd989e5a12a45c26f07b60eeaaacd5592915570ebd397d52c153f967918f2715ad448606491549b9f44d4b9996aeb0872ba4c215337a66e5aba81dcea72c1e5f56af18c08a60f01b46bc53d980763bdac7cd0ff07755cee096973aae335c64a9388baae73230c38e9738ae335c64c7c905d013e4f62aa5d05721854f6609d98f9118656cc13793d92cd2552c9ba979527be4c1c9b882070326450aaa5d54b07aa5f5481d826f294a056c6e782072285552e137971931f20eeabeac42b04120f7c876503b865209bc9428303294a230c9d696692b664f640ad971931f240ec194826f250a529446193ad2cd2056cb8c98f92faa56cc74d823d2f2a) (ReplayFast.packedGroup 6 0x3f6c7f88def25f9642ec85933b19a24c8c66f8cdb21725c6cb6c9396a5e3298c9784d91ad5a433471456cfb2ae231445f83432d9e04b49ab827904ee0c04a894ebd9d7a4bdc7008d909f430f2445f812d2eee463c13c9356ad9f23141a188c332ae293c8fc8b2124363f945b1974527b65b4c9058c3b202622fc5ff88c116522ba445d8ad5226a47bcc79905f2d9e3e84ca188c09f4347845fa8c09264a310c7d083c704ca4ea41dd8835117a056c460944f118a42f49ef8e9700d6230424a9241239240f47474fa1918233ac24a88c50f1a1c5465e98190d3e1214ac792312ade3f1c45088a32402429c7d092112ebe313c90c9922aba7613cabf503d9bde40f2c91d9233231429e27c90a72ba64412b59c207013e61b2b67d6cf117a655c03688bf1182027c19692b71f425aca7d8d4b9197a4844a4b921932315b3e45d88c132ae230c3c68715117e5b3c7d8500594c6293c96f91ff18ae310c8029488ad9f23141e38343013e42f41968265275260fc1dd8835027604e494293df31860f4c1ec930322724954034944706260c3c75b96cf27d24e8c8d0909528d63df4b5f8def040251a4a8196d71ea2106417356cf813e2314b679855258a5afa7d8c8bf013e23145318ceb1182230ccab869f0f1a22ec24296f318762c845278fe5165244d45b18ae915aa47bcc7997d518862fac5f9910717fe47e490d93db2da65d5c65e97452416404c45f956f3252313cc10923d18ae4864b598b352d5e3b44c0c975d245e64648f9918129a63a7470096352a5d4aee261964ca00b40148f154d3a896310c62b88c1220e2fac8f78bff16425abcc9e98192eba48bc9789918ad670cb445f815b040e4224216806d2cca61b409d928527fa0e34b5952f1a3e654bc932d6f52d5964a6460944f0e2a1e84a6f992911821a7c2bc8f6324ca49ac9608e8f1f8a4bc2afcd0d523c5655e46288bf1182655c09683c92eee5e3c46283c9117e04b4bbb834327520ee413c95132606028c1c595f8b2af22fc04f8c3b149e47e4590921b1fca4f6c5b196d316522ba456a91ef117644d4c79905f17fe5d5c6758c79118a5d14905901311862304cab8ccd29a6650c45e91e117ea30249928c431c2e4aec99654d3917e534c46088bb1f6222fc4628579106a5e4c09d813932a15e4e13288bf29763fc41a68def1f6a654471b9057051651527d8c8c132ae20d46668c3b149e47e4590921b1fca4f6c5b196d316522ba456a91ef117644d4c79905f19d622fc63c8cbd118a5d14905901311862facbea8c4328ee0cb47d88eb902764a149ef98c32606511cb4c8eb72f26081c70b93072d5a4f02bc9c8bb118220d4c618c3b1886298c6668a4f23f22c8490d8fe527b62d8cb698b2915d22b548f7913531e6417c65e88c52e8a482c80988bf11862cd4b57993d2f2648c490094b92bae5a1474b93d1090a1e542bc88350e1e45d47cb9319092644bcc27905b21864aaab42d8212d0a4cc49104fb18af222344608835199a22fc7f88def040e3ed4247849332963ec4a3793531ec6406426184db1c3264c47dc957ea9a722f40ad9089040e59948a1813b03e665441038eef312e61b4b16904d29a55e3e45f81ef025a591c6f783c9106a549cc4d918f117a09e444685791e7651bc247976f1f6a5e3a996ccbd118a313c91e921318ae52e49989911265a6462826cdc1209a3bf29e0d6bb3241655e45f8a4f23f22c8490d8fe527b62d8cb698c3b2e8a482c8098ceb16522ba456a91ef117644d4c799957118a0d0c46093c1092a5b74ca188c0adbb22f48f0815b2dba0f1c13293a9077660fc09d83d307b2550a9e0c8bf32ae4f0461d8a4f19d6230cca78a6323f22c8490d8fe527b62d8cb698b2915d22b548f788bb226a63cc82f88bf18f232f446297452416404c4608beb2faa310c8438b211fca2ca45748ad523de22ec89a98f32faa310c5f58bf314c647e490d93db2da62ffcbab8c79197a2314ba2920b202623046f78207166a5abc841896f32aa4f442bc9952b2ab313cc10923d2ade315c99894b9323215e4c1b85bf245e123ccaa508395d22b548f788bb226a2c841038b352d5e37bc7f28b2931e65f546218a63118a47e490d93db2da6417c65e97452416404c46098c328d2418cc9e92112e56606499894b92462525cab79918a10f3fc475c98c3210e2cd4b57993d303248c490094b921064454b9594b9197a48449988a63118a47bc59096af327a606491894972ade6462841cc4f304255bc917933121054f0645e8207210d550e21690bd1f866174189830f00d6550c9e056dd97ea5b746218bff2eae31e465e88c517d6606495d9231189e608491e956f245e4cc4a5c9082b2af20d44605083b06e6462843c8bf1fe204e409d88c50686056c8a19477065a01b4c36928527be44e48438303210606440c683ad22f96556c9e9818b2a73ddc9605951a8ee5ae2ca7c8bf118a0d0c1329001250a52ea98cc5791bde4a1c7bb9318aefb3d44bbe57498f1a1c543da887b2c0a1f44ba4594d9142228c4694f91b29261827edc8bf02b6599297ec69f0f2a1214b7988bd289e652c2bc888d27a220d47da93bb26a6123c97593ef25fa4b047ed84fb09863e44abf53e5917e081c0ad93e4a46b3b446f3993ca47f164ca0355d59976643a874d4df21d222ec97295f12baa48fa80fc6731042)) (q (ReplayFast.packedGroup 6 0x623a87dc8350af23ed2806c265117e61e404f90df065a223433f900d21f64d1c94285ef32963fc49608493250d547645d99572c7a230c460901f04ca22fcc3c951d1142228c87491c8ad1f22fc10393e71b094726196944f106a1ed4446857924ba57c47e284c32fee3e4c9e59055239241a420f968f0ffd58f646188c132ae22ec80f88bf013e22f4103908927ce5b44cab88bf013e22eca8e88bd02b6081cc2796651d724f1c461878d0f0e1dec3c1963d2a6e401ab1ed51d0f061dec461878d32ae22fc04f88bb117a056c103984f2cca3ae49e388c1203e0994c3c887b2c7a22fc45e815b013e081c8a181eb2cca3ae49f3908911823614196806d30da3bbcb01962d256e0c348388dc11dfa20d486191a71cae010cb728eeb1e163a4c6c7853d01dd401e4608495106a430c80393c2ac7b58ec41a87b50ade58f2c1bcc4f304260da8e4c5792e9341a4724551daa3a230c45f99572e9204b40f7989b2e1e53c40b38165248e61e49e5551d917623044619957203e099445f974910f661e4a8e88bf1182230ccab9749239222ec898820d0402407c43d87b504ca53bcac0816906aa107c9149255080a101c18790daaa3b596ca8e5131a03e099445f809f2cd20cb4c3c887b27ce3fc48988139250a654492a944f06260c3c8b58f1f2eea477474b84c327be41e492c516b917e3fc409c93e704ca05a41aa841f21fa450c20281eb21b7422c867d0cf07754726ba488c332ae21ec45f88c121be1ed4446867f22ba17bcac091c9203e57c480051c9b13622ea6ddc1391b75361645f809f21123612ba4d749117e549c45e53e7917e04ec0528ff0ae93230446199571176407cba488bf117a056c04f90892cca04ecca857499182230ccab9749117622fc80f88bd02b6027c10390892cca450cc278eb9027607ac9e388bd27ce081c3c6871504ca056c43d88350f6a01b42168f3d2392436cc17916b038a0eecb1e838d21160c949fe563d8d06222ca9487feae935d2445e9527117d5d26ba499570f6a230445e88bf02b6230c43d88bb300258f4a3c958eac7b22fc45d901f04ca22f40ad809f040e4224c3c9665309e3ae409d93c732a21ed441a88bd10f61e34036963d117a081c0ad96b3065a58e49429070a8f3230424a8835117a1c543c684f92c7254dc99f9547917a22fcb3295471d7251e2ba4c8bd117e549c46088c332ae22f445f815b2e92563ac1bd22f306e487aac7c8bb203e22fc04f90892cca04ecca857499182230ccab97490e2a563aba4c8bb203e099445f8835117a056c04f8207211261e4b32984f1d7204ec9e39951117a081c04f815b00da5d24b1c969729253616103815b085a0cb4ac396b300da3bbc6c2909b20de06f4083910ea9bb0cb4b5998972d765374b0b4ebd9d7a5e32c88d3312972575c910991121c2336c66e8fd5074e20548fa942532295c36b8688beb2af2314cab96cf11820f2445f812d2eee5e3a992cbf518124c94621932cb2af230441a88c332ae1e3445f88bb3252125427c9241328654dc45e815b2902430c9ae8eb9258237bc76484c3285655faa40c8c1106a52027edcc432462480465e88c5189e6084917975d2eaa4864aad9919265e47ca826d3e92e7164a661d8ae9149e2b548f78b63117644d4590992923c23f9459498f317ea2ffc60493251886655cb6788c3118222f403688bf040e056c81f8b3714c647e490d93db2da6417cbab8835199a32f446297452416404c04f96652286613c75c81eb03e64134132832d2d66385cc4b928524aa4adc18790c319d63f6c46088350f1a1c548ba868330fe465426197f70a7a39a27edcc4f247a41c47ed8c570856380481291832ea9413609d809f040e45ccb59962d312e4a148269254b2532314c9483c71182655cb6788bb289e15e4ca5888d117e027c13299411d724a1492a8313061e3e5c2048169069245949bb97af26b63b446e2918522fa08a47c393df1e9a56b27cbc8bb11825b3c41a88bf111a15e4cab944f32962314c9483c7013e0994ca08eb93186230c675832d1876293c8fc8b2124363f949ed8b632da62ca489a8ae915aa47bcc79905f2e8a482c8098f97189e484c65e8bff200a48645319757199a534c59a96b300da5ab486692b7321e3afc861975f0c1e315c7628c43328e522433c95f8a9a7298c8f78bff16425abcc9e948917ea3f6a768c41d117e05a4be2935f2c4708048a14f97a9be3e5a7edcc4314c632f44628b21189e48f49098c5724323f6c66e90cd20325bd472f9623102a336ab11d0632c465d7cc914fdba42648645319755321e5d7cb5690632dea5c1c8c15941906a22fc7f88f3b1bde081cca05929949e47e4590921b1fca2d8cba293db2da6482c61d90131186655c45d96cf32522ca489a8ae915aa47bcc798beb304232f45ff97572faa2fcc91e92191886313c62b88c10d3e1e3424296f319d6441c5318835199a231445f809f1fb605a470b9165166a4bf420e96af1bde3b448a18ff1303207ac0f98eb9245e5d74c6195d7289648849788cc132153f6e45f809f149e47e4590921b1fca2d8cba293db2da6482c61d90131186655c45d96cf32522ca489a8ae915aa47bcc798beb304232f45ff97572faa2fcc91e92191886313c62b88c10d3e1e3424296f319d6298c41a8ccd118a3f6c75c98c329a62cd4b598d909fb7) (ReplayFast.packedGroup 6 0x599404f93e71d724a148a1984f24aa598480c8fe7117a01b48ee913320ce060c6fc916d0a42147c72b8f4b0b925b127f3d4dd2e5e5124621923d0a42147c62b92191e96643c2e4925fa0c65d7aa6ec26f078e0c3ca6683baa93f22f481f8b63149e2c8459b90f331c6573456a806d040e056ca2b8d87066a33ac7f28b29167e4bdc62788c3118a09bc70b96b32cca027c9f3962d293e3ae409c92852286613c82b925520e207ac0f98dc11cae10aca6e9341299a0eec8ee913320ce3adc0c195b729b6497c7f388c52682234472b8a4f23f22c8490d8fe527b65b4c61d8bf52076543c6c383352e8a538c8098ccd226a230c65e8ae9274e45ec41a8c012ef64854ae590051886643c1688c5718c65d7a8bdc5c30ff617448bd4fe7a3be603c190853d1fce38347508efe9cf323144618e29117e39e4ac28ceb1cf215e44468d8704de31e452791f91642486c7f293db118a230c71488bf16c65b4cba28c4f199a44d461d8b2915d2298cc24809f2cb64a147f890311bde081c7da8b35167e4aa456a98e3246a5a745fa94e32a1e570c81d932524263004c8886d52e5e4934ca2501d8c9615e4446826f07924a9c09681ef205e40c4bbb8fb5296e1234b28901d28dd56167f4864b0af222346c3826f2122612404f879b250a3fc48188fb5091a149424885272a6e3d8c76c97412b0a1fea954c26f30924a148188fb521221e6c04f947730f24a9c81792a9313662343fd981f2f2e51bc2d385a32c3e1ce47274e799b0e22fc45e815b1b276124afdd2852cc9631e7f098c711a5410693e86d5328d38a67148d87117623141a183db04de61a289ec34307b609bcc344e2991765c3c7148579111a22ec4628d87254e0f2408088c3117e4aa4817812d03de5cec1a5913d293a59447ce90a520821e348138f651142463c0b3887504ea57ec6c990312a425d8c733946f255e4fa41b28e78a08322ec096902f118a4aa4848826f30f21e6c8109031303e5484bb18e6728de21d443c92af27d20d941428e799c9e39e48208817244620b2714c8bb21e622f2b9dd2a725520d2cb9d56c59d6e5b146fc588db11a57dcb5c4d73997a35cc4624d6f9ade5bd49154d739ae64604b5d8e28b11b04c409496b8a1e722fc0ad820721e53d660f993a6a40f37a486a50f18bda43c2b17cb212cee60b4aca95592c6a58ba9cecea7273a60b4aca963525ed638e57498e2a913293c8f7970d15a942be5908a4f2d8e5d1c928938921aa523c857562fa91e3b92c93d6c714f229dc71ad48f0a7a5baa774d34f1dd251a2a8ecb351ba139467288e92abd343547724dd1b21e5d54baf98f52ced3636a1288c2b1eb2c849979181284a63d291acb21149e47bcb579234ac2f22f4b5d96171b1a3744af45425ae0e53cca125911999a313c65e99111189361e6c3951d118238d4c93962f2e59592eb258e92b24f2ffc52791f91642486c7f293db16c65b4c5948ae92a3a231cb878ad523de22ec89a98f32eae5d1490588c1324e230c71a901f1b0e44548f09489240e484467591151182231c45e8f590e1622fc1038169311a108c036857b2dfa402c7a082c927c95bf646388bf02d220d4b7e82c1013e4f9cc0a94eaa7cb4f7c9f24f59917e081c463816918f2027c9f38c3b21123d647974d879b0e230ca8e8e351e6232ec6278a4f23f22c8490d8fe516c65d149ed96d32416231c45f816917fe23045948ae90582417ca8e970f118d417e45d8ad5226a407c8f798f32eae649cb1788350af2650c531832d013e4fd461d905f2426401490c8ceb323a3d148ee9631289664f446384232baa01b4835593d966a5abcc9e4f45918220d45908fe516522ba48f798f3118e0b045ff8f451fea2cd433c96af289664f6c9e948918865d7462b918324ca5d7a9f2c06d27c96476666991c9b0f313c5ff8a4f23f22c8490d8fe527b62d8cb698b29166e2cfc45e903f25ee5d5cba2920b1182649ca8e88bf118e108c61d905f2426230c71a8f31197605a45748f45058247746c3883521421254c4788bb15aa44d480f91ef23c252245fa923d1886486462b8f5b2ebe318c63298010ee64cfcaa3588f918e22f445f81692ed23d12798d4ed117d38d6a8e88c7117e05a4add88c49d7b2c845278fe516522cd459f8ae91d794c7698e8e34a7ef5a449fb5281918e56ec9409354b1e35bc4c788f30b16f59a4b1d58e391762b5489a98e2ac7b1e54b459810b22348f46218c57322164cec998c42b2af30ec82f55d580da4adc30986111f693cce67588bf27c63cccaea551daa3a230ccab963d117e04b40f7989b2e1e53c40b38165248e61e49e5551dac7a22fc09688bd02b65992c97cc57325d58f645d88c12c7a650c46088c332ae22ec80f963d2a3a62dc45d88c3311e655c460901f04ca22fcb1e951d013e59a480653f5891e15e4c6f90fb1d724fd2c5bc8c1091e22fc04f9001250a3fc46f790faa01b21ec45d901f04ca22fcc3c963b0aba15b48068265117e61e404f887b316e400494282d705aa3fc49f28def1eee4d2c96087bd0cd650649d4907526ce0f1caaf588f9182230ccab88bf1176407cb1e951d201a027cb479001250a3fc46f7988f091e43eac47c8c11186655c45f88bb203e58f4a8e809f20024a147f882651bde442cb34987925ca21ec41a87b5111a15e49e58fb5092650e47e292dd0cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8661d8a4f23f22c8490d8fe51b0e23144618e29117e2d8cba293db2da6568c5f593ed2026121404f8a6304de33aca4f85791cf21e346669135197a2ca45748fa11d9a2b548f798f317e66084a87954b118a570c1a6834b23ba2c845278fe51652361c4618e29117e2d8c89a8ae9013e3e847668ad523de63cc8fc921b27b65b4cad18beb17e6543c61d974527da404cc108ee114c60ca41378ceb293e223473c878d0e2a3ae4b0783af27be503489c80691ed6300475b8c092b6e44ac7f3972f2d8e481c8f14fe7918a5aec04f8c4f199a30ec4618cbd188648f47f3994118ae486410398d52a39570e6c388c31c5222fc04f8fa11d9a568c242826f293e39e43c695c31d7216542c9896f29e236c4a159407310613ec2f790b51c2a5b02ae1d5a317d62c845278fe51652361c4618e29117e2d8c89a8ae9013e3e847668ad523de63cc5f9848514c60ca4675949f1cf250346008c092b865cbcb6395b523c6625c71a8a78ab872c845278fe5165244d45748ad523de63cc8fc921b27b65b4c5f9950f18765d149f6901330423b845318579189e333465e8d87188648f462b92192b86027c13782072d66625c77b984f3282415cb2a8de51bc6379c2e685431b5a3fcc8cc55c3966a48d4ae199411ada5654b7a962f2eba3f6cc8c8e5f2a5d552eb3294f120423e546d28b35285607cc1ef83d51bde48d47dd96d925fa5cbc600992f2b864062903d2072dd544ae6b6803722565352ae1cee1199a570aa06c4850af222343c68d87106a513c9fa994b0d3e5bcca068f6309f640a485a92eb27de552c8f4540d8f1a121434f96f3106a42943f987870d921b5435d90c30b8616a4a924fa19c52568c24288bf013e298c6c3832904de527c2bc888d118639e43c68715118a44d461d95c702b6248459a8fa11642293c7f28b29117e056c59a8b3f02ce571c61d91f92436361c46288c31c522d8cba293db2da6568c5f593ed2026121404f8a63065209bc675949f1cf21e346278ccd226a32f45748eb9025a583c0ed93df15aa638c899823d2f2a47bc91a969d27d22fd4b978ee13042543c621923d18ae4864a068edd289e5f6c7b197cf09f642d470a8f931bed3b766008edb2b866502a06c15b166a571c5f5809f065209bc2bc888d11861c546668c3b197a2314a068f650f06228c45088750d7e1ae46d687f32f2e1b243238c011db63b749f590cd1ba13e8681090311f3a4bf47da93531802415c7d091dd1f465484733979728de3e343c18787255e5bb4b4685a123893e866278a4f23f22c8490d8fe516c65d149ed96d317d64fb48098d8716522cfcadc939d2426027c7f88201118a09bc81083d507be33ac6668cbd15d23e8482e8ad531c60f1491a969d2db22fd4b978fdb325e63dcb1755c39bc66354b3b8fdab283333461d88c3197a231486696ad325d568e6c3826f118a22fcad1834902d20b0492a935b29b9568e46283c7117e027c5318d87065209bc675949f0af2223452791f91642486c7f293db1c522d8cb699745189e333489a8c3b197a2ca457495a3166a2cfcca08ecd15aa638c91a969d17ea538ca8795c32076484c93e8c4f149e47e4590921b1fca4f6c6c388c31c5222fc5b196d32e8a2ca4ad18b35167e027c61d8e79293e650476698e32d3a538c5748a63226a2b5491a8bf52a1e570c81d921304de22343c687151d7204e4942906724aa3a5c7b5969906260c3c75b8dd523ba56dc812977b289e41047c88def0f0e574a812cc4f149e47e4590921b1fca4f6c6c388c5118638a445f8b632da65d145948b3f013e3b34c71969d29c62ba4a4f8a63226a2b5491a8bf52a1e570c61d903b242633ac73c878d199a32f4621923d18ae40947b58eb71d2e359c461878d199a513c82099470daa37bcc2793d52d7e35ca812cc011fce08041069025325e5d546318c65284a35bc9158e011be13756137928524aa0c3c189906700d23a5c75c88c5078e027c6758ccd197a0eec1ef83d529ba375481296d9325e5deca278df7328e1b54943527da7c649341db90311f2a36940f983df07aa1fcc6f796d91f6a415c36a8f8d21d60a9c812992e9fcf3dac75b8d670652613c9ea96bf209e415c6b9592f989e310c91e992ea9bb09bc1e383bb07aa0f7c04f94dd2c46540aca0c8c5078e027c6c3832904de15e444695c702ce05948339777249a6504746803b244e0a0c7c65067918a583c94293df22665a4aad1c8bf013e298c6c3832904de33aca4f888d118639e43c68715149e47e4590921b1fca4f6c4628e2916c65b4cba28c4f199a44d461d8b2915d2056c10396b32cca5224879989721123bdc9f39143309e3ae494298f315aa415c92a94e32026568c8ee834b075e44cc89c8e9720ce3adcadb8fe70af2223438a8835289e4fd493e99451f22392477590c30b863a4c326860f0c12228473e91a29fcf3004b528f812eae3a449098ea121aa478c5fa90eb1ae5568e1e3832904de0eecb4994dd051a106cad151a38a7a468a6b9c8c52d76313c61d88c3197a310c91e8c57243235cc7488ea1321e3834baf8de32d59527e4618e790e2a38a445f8c4f1876293c8fc8b2124363f949ed8b632da65d145948b37167e22f481f92f729c6404c89a8ae9291247845fa903b2426543c4628e171b0e09bc461878d293e13e4a9b8ceb02b6333465e9457040e) (ReplayFast.packedGroup 6 0x527c44588c5209e37bcb31932b1186527c88a8d790af23be46008c3b149e47e4590921b1fca4f6c7148b632da62ca481d8b35167e22fc04f88c51b0e097482796631d9a638cb4e8f8115d2298c89a8ad5246a43ac621972b2e8a62f48098cbd2eae48544458ccd19d604e4b078def065e4264600825d14c644d465e88c515d23bbc83392552d325aecc87975f246209fc7c69057017e171c53b85cd2d3e48aa995d031204e3f4c6ca92ef265650ac3408fbaacc737bcae381db20623652827cd87293e35e445f809f1c52549446194df0e1e4f9c7f8904f02ce419a827c09f309e04e419788c31dde419ca23904f1d6e415cabf503b918638a4a4f95251af222fc103815b29be1c3c04f90892cca4f9c0ad8207013e613c75c8d87013e081c0ad88c31dde58b4833944520ae3adcabfd57f24f61e1c3c28e6130c135e645f88c5078e361c12e88c3293e44546668e29226a30ec65e8b21149e3f9459491f924364f6c8f68ae9117a2cdc6c1903f167e480c6bc91dd205e0eec6758ad531c6559ca71901316c657345fa950f2076598c0368293052a4a5a6bcca4f23f22c8490d8fe527b647b45948d8324062cdc59f88bd207e22fc461949f222a33347149135187632f44628d8715d233acb9d8ad531c6559ca71901316c657345fa950f2076598c45e8d87117e056ca4f88351df25814036857b29b622f40e081c3040e056c46283c7065e027c8a18d79030a06049fb9666acc743ac90a8c432e562d8c45e820702b632f44628a4f013e4224b3293e7228607ac0f99663013e0cbc60088bd040e056c81f8b3704ba298c918922b00da625ca2b8eef20ce29e492a944501da09fc0c194cd22da0b6c8ab5663aebe643cc4b96b32c2d549645f88c5078e361c12e98492a4a4a1479d5525aa4a15e46c388bf21221e6c04f984904ba527c4458e29118a4a148188ff11fa637bc10386811eee4b04b518d952b3e3eee7e284791f7538be7ce8d94aa4b22fc6c388bd02b6364a84cc25d006e0aac7c6523f890a165491f580589f66012723c4851c8e4264b2a84850f1a3a4ca928e2f302e598cc6650af9802302485757178af2173497785c31bde5c5aa4fd49f111a230c73c878d1b0e231471488bf04de568c7f4901d09f254dc8538349269e4e2c7b18e6d1d72164c7db929ca14f361c46288c31c5222fca4f95a3203a39e47f4888d0e2a429c71495a3118639e43c684f92a6e527c3258d8704de15e44468715118a22fc04f94fd249a3942853d38b1ec62c845278fe516522d8c89a8ae915aa47bcc798beb17e6313c61d91f924365d149ed96d3328662f48098c011f02484cbab88c30f1a13e4a9b864b1b0e09bc6758579118a027c728994318023024461878d09f254dc3258d8704de15e46668c3b197a231475c960f250a61c4b519019105e20cca308dad104e44cc853969927fe64ba736c4850c9615e43c698712d4636b494e902b1d2639b4ae086b6a69f0d243258579111a0f1cad2983f2a923d8cb515461a716121432585790f1a4a746f0902b30c21e0ca304e51a04240c47f895211cce3ed4103848d0a4e3942a7ec8c5078e13e43258d8704de230c3c68eb920ce059c7b58eb72922147ca7e934f21fe424c1dd91dd2b6d568e6c3832904de527c2bc8e79118a230c71488bf013e568c7d083491c2e05a4160916524aa4d6c97e8cbd2b462fac52791f91642486c7f293db1b0e23144618e29117e2d8cb698c3b2e8a4fb48098b29226a2ba47d0970f15aa47bcc799821293e298c70b8b35246a2fd4a87972f247a48646278c4318ae05a41a4809f065209bc6758579111a39e438a8eb92c1e04e4c0e8c0125e237bc6bf87c5109a21849a98fcb00de5afc24285790b9a4bbca548f4b1b5a5fdc2459406ad7f5afc6b580372256535487f80e90b8a5fdc99f8f630cda39bca424d7f917e4bc41008def1b0e230c7148e79293e027cad18fa1118a0d24b878e1702d23ae4b078139303a300465e8beb149e47e4590921b1fca4f6c5b196d318765d149f69013165244d45748ad523de63ccc108a63166a48d45fa950f2e5e48f490c8c4f1886315c8b2841d05824d6c194826f19d615e4446878d0e2a35fc2bc85cd25de3d2caab90ff20ae0b641dd8f8d29aa370c9a04d7fad7e00dc7c682b31afe5354a98806f21fe3b647e596a3109e4c4a97ed4f1204240c47ca94cd1bde36fc6e092fd1f6a415ca6a82d922cd5afe6668c3b118632f44628b21149e4334b4f96ad243a5d7caeb8ce32646337c6688cc123e648bcb17967724563a8492890d4a5e3361c4618e291cf2527c45f809f2b463e8446283492e1e385c0b48eb92c1e04e4c0e8c01197a2fac52791f91642486c7f293db16c65b4c61d974527da404c594913515d22b548f798f33042298c59a923517ea543cb97923d2432459420e82c126b610241378ceb0af222343c68c4f199a450cc2792f1013e0ca413796bf1db608f49ef52f183d607cca4692f12caa3de4c6793671b5a3e1c71c87c3109a61cc8c8904d1d1d633e46285cd2caa3de49b38dad2f9e3e1c3fd85c3299a45f482b98cf2d214bc6b4f8c3b1886315c53188c3197a23145909677245e5d7497895d719824884c85581d85821214194826f111a1e3441a944f303a4bf46f7984f1bee1b24ca38e4b1e0537de35d92e92f9e4fa46fb806921c5)) (q (ReplayFast.packedGroup 6 0x1c3c16382cd30b24f7c87f96571f2a36c47dc8def1f9e3ddc7da977d25823812a3ed84908020c34a6f8f632582414427e8f09256649eca3e8c012032415cbab8f812d2a2cd491a921521d64874621972b264623141e382871b925372991cbeb2c5e48c4baf95d719c64c8c66f8cd1198247cc9178f0f0ea63f2406650fd917e027c45f97972a4a527c7148d8702d222f4103984f205e213446283490812230c387826f065e595c75c8139027657cc87e98051ec613f4959927b2efa415c2e4929722be06ac7c397d6af2f22fc04f8d8704de22fc6c388c31c52527c4459525118a0d240b497972e1e360c45e857929be4b4c7db81392c1e3be4204832f1eaa43f41868e6721fe0eec1e283bf06924d6c16d8ed11b7e3b4a733c8c51c52527ca9288bf2f2e361c461888b069205a4b878d83117a15e4a6f92d31f6e583c09c840921fa3ae445e857911161fcc7718e671eaa0cbc461878d118a0d2420487550e960b7cb8b959d27d24c7ca6291392e9e3adcaed888b117a15e43fd8e6711861c3c40a9691287e545c4279098abb7576c8bf884f031a36f46ca559d91861e34387970520663a4c427959ca13337bc6ca52d3918a527ca9288bf1b0622f42bc8ef90692222c6c3825d2b4a52ec3fd87f32c1e3b8c96988c504ba0d24a5d8139078e05a4204832f1eaa43f484c830d2d325374b488dc71b96461cbde4fb7a9e2548c7db942b1cce48fc72352d386920974ad2985d0fe60b1c11492d29b07549470b88c4af2f05a41a4888b11861c3c6c39091309209bc04f879b058e0b349ef95232cae3e5445e8def0af23f4c7bb868125825a8cbcb884f2e495496a4f88c3222a333471491351876361c5908a4f1fca2ca48fc921b27b647b4574952517d648146c187c319d622fc8178ad523de5c0cc7893ed20264aa4b9494df16c63d8c96098f309fa3c24959927b17e63b8482b950f2b6a027c1978207264d56d65f98c011812298c61d88c3197a23145908a4f166a56d491a8c43242a58bcb9592312ebe643cc8c9019219a47cc72f959523d55ca695485791876293c8fc8b2124363f949ed91ed2a4a2fac9028e29226a2ba46c18d8714c622fc8178ad523de2ca4b8198f127da404c675949f1116230c88a8ccd197a31e404f8b6331e62fcc770950f2e52361c0ad8d92ae532cd491a972918865cacc4c99211f62300466d8cdd246220d49fa965d102a512caf451ebadea47aa954ccbd1876293c8fc8b2124363f949ed91ed2a4a2fac9028e29226a2ba46c18d87117e40bc56a91ef16525c0cc7893ed2026230ca4f9115117a40fc59b98e32ace3b849088bf325522d8c8f0972918865cac90c820702b633ac666809f27ce613c8a19089300a3d8c7848c0128ad35e627d8f62a553361c45f88bd02b6364a6c1ce291b064aa45b188c3293e537c2bc8ef9117e54945f58a63226a30ec4628d871642293c7f28b2915d209bc6bc8c4329122cd4b318b3f324e42ba6bccc3b149e47e4590921b1fca4f6c8f6952517d648147148d8325522d8cb6993ed2026230ca4f911515d22ca46c391350af23be460095b91af248441378ceb29be22fc5318ccd197a2314b959219262e54947148d832552230ca4f8d87117e027c462815b040e549cc27966527ce3ae4103809f065e09bca6f8579090a1e54445870f264e415cabf927b1d6e13249b893df22663a6cbca96c31f8a3a3c9f487832fca529c35f8dad1d794c5e59a966315aa48d4b1792312ebe643cc8c8cdb19ba47cc40a8813074e4354bc4931723d5626665e88c5149e47bcb81939d2e5664847d88cdb19ba48c440a8813074e4354bc49898b24f638cb4e548996c630045f58a63149e549ca448ad531e62fcc8758c09324e478ab17cb21149e59dcb1792511d4253ccb735663813e0f2409681ef3136598c8188e2e9d7b57047f952a999d62ba45908a4f1fca2ca46c38c3b1c5244d4a4f8d830af23be46009525117e47e490d93db16c65b4c5f595b91af2612453192a918863af40ad92852cc93af659a8b3f1d7a42ba954cc3b149e47e4590921b1fca4f6c8f6952517d6481446288c31c52527c44588bf1b06361c04f8b632da64fb4809984918f215e477c8c0114c644546669135197a2ba4b9599211f62336c66e928524620e9c40a88131fe25e2486a8def040e59dc95491ce9d7b5a7475e98e2a15f2fcc8574d7996c63e049ce98f3167e522459a4d83997a30ec52791f91642486c7f293db23da54945f592051652360c9f690131186527c88a88bd207e2cdc59f8d87118a22fc7148d792e76638cab38ee124222fcc6758b632b9a5cbc621972b2432081c0ad8ccd013e4f9c844984f228660148ba8c0128af07cc0f5809f04de22f4103815b197a2314a2b8eef2d66625c92a96171b82643ca66975f214659e491851758e1e45d4a278683261535e645f88bd02b6364c6c35525a93e54944618d7929be40ec7b18e29117e361c12e88c5078e55342bc91dd077643fcc3984fd1e7604e4b07878d0e1e0cbcaa88def03b61714c7694691dde419c92a8f6b00d2537475b94d51d563d4ca48854510f2211c8a88fe0aaa3027c23c84fd11861e3483381671ed6613caa8503b9c52527c6c3825d118a0f1c6bc88c32a4a537c81d9663a5824a24827c6811fa540ee45f809f207638a4a928d790af2230c3c68d8704ba) (ReplayFast.packedGroup 6 0x5bac96c88bf05825c3c45d809f065a4cbc46196f3890a190445e888d0bca1e54b798e2327ea3a4ac4ed42b268557ce45e84d70c4e51eaad3c8c30f2a5fa2b77c8bd0bca2234b77928aa92b230c266923eb0cf619ca7688beb0cf2314b75970f26c94a96b7588c3254a619c45d94952542190445f8795099a595cad388812be658743c28d79313a3984aa055a7b0ce230cb7592a52b4e54b445d5495add6619c95288c3117661dc9508ec326ca231445f8207099a1904c078335292a108cad9953532725da2c33d6ff254b230cb7592a511764a84c3388bd2ed264e66bc9938aed34a84761920ca54b22fc45e96eb30ce230cc9d95af1189400e3369002b0cf619cadd88c4b0cf619c46196eb254a4a8445d88bf2b5e04b4b7597692efe5822952c795099a1e0495258678582619a8f2c5790c964792709d06511893f462958fd0a1bb0f541df83baa5af3b0c96b4e23917a131c3138e22b0cf09bcaff88bea6cb4d9445d4fc189823f02966cafd264216eca3753afa75e22ea9c1d383118548fe46193cd2c8160a62e49828a27f07bc04f913eadd75c3cb754e499cae3922a9bd0ff2bf95baeb75953706aa5cc2a9bc8bb2f2e230c80f88c1254654dc45d979711864a8c91f9065203e5bac5b18ccd17d6293c8fc8b211c52486c56a8f2327b64814b6993ed1876404c6758b29166a2cfcadd8cbb11823004adc939d259a31e4c338c4f242622f43ca8821090a19cc35b94f531c65fc42bc969d2e8e4374c278bf3188648f475c8def18ae4864b448e1324be647291fc8bb2f2e230c80f88c1254654dc45d97971186407c4608b63187630045f58a4f23f22c8490d8ad51e464f6cb6995b916522cd459f939d117a224c88a87951042121433986b71c5248149f69013254622fcb7594f5013e638c2bc9747188648fc63c877f2fe25c1486e984f1d7204ec09c8def2d123d5470992631d2658ec7f798a52e85518672b98a4aa6f22fcbcb809f2cae081caf9984f2fe148fe67592112e5652e475d991d2b7632eabf8c8bb10421214c0297f11f4d4e3659094f531c55bae45f96eb2f2e22ec461938d254651d4b2d5555a58255548af5885917e52747de538d91865f64c4456eba9ea5bac70b88bca59f50aca7856eb9b0e22ecb759796abe709bcaf956eb85825bac9729888add7612445f5889918641ecc4492a2a1bb50ac86e5411a1262044a0850ed87c243b2a43c34b297563d6b6c98f5290d363645f820527cd4dae45f949d26d55046a089092b21332f4c8488c4a65f51d434f8302af2f53d4bcb4f5983d63d62966cc4f17d6300446092cd18c631949978d8d0ee65bac97b92ceae8f3004b4e93392e8d5986b308e929deb315caca96a6a27b026c9ec4e29a43647b299ed0570b8d549699f85c0b0c343fc7694fe99fd261826eecddd0bda3f32ab7d3df22764082827d04f1d1d457e75c8ff09af313f46bc58d7b1ae457abcbc8c52f2e53b445f4d81859a3602bcbd797118a55bca9255f3827204ecaf9556faade22fa82cd0590db2191c99e5797af2e2314a9283431b0e0f6c71488c304de44f477a87952f9e4e347f498850e2a13e491f953728c16216bcb938d0c9638a445f8d8704de54941ed88c506863bd4be7848511861e54194988530fa36ec9428ee930560c0ca9b94b72bc2412cbca538d9c52361c46297972a4a44f477a826f07b60d0cbe788c330fa0eec9c6871531e6223ca6f942711861c54197826f07b623141a197cf090a1e54122984d22ae415c93d94071bc217b47b1986122a61e0c45188a12fca21d435d863f2f91509e24287950d3e1e84a2786bb280e1b248159427225163ce5908a4f1fca2ca45748d87118a5e5ca92913d15aa47bc7149135271a2d8cc7991f924364f6cb8198f11dea2fac5f9950f117e027c1a1826f07b60eec1df83c530fa6214675832f14c630ec8f6920327da404cbe788c3197a313cb479821048a4a1459a97b1246a5cbc621923d18ae4864b17848511861e545f58ad5226a30ec6c38b2115d2293c34f93610d764bfca2586cf0d9a38fc83190d52ebe3b94c91562f9802455c6bd962f1b7e5d7491791df32320c848f98f0723026494b56538d9b0e2314a928343310a22fc94298489deb361c4628ef52a4940761a1901d27195e5e45e8d87118a5c6445f55259b0e09bc71495252f2e1f143e191dd11862314a4f8fe91ec64b04aa490ff1b5a0eec1e3929d2b09527e7149525117e527c44588c30e1e22f40ad8e5930ce512280ec13904de0ca494283032d2652da72cc8bd117e361c0ad8d92af2f22fc04f8e292a4a22fc6c3826f118a230ca4f888b2f2e15e47f48e590c961e54387901d2b0a13e4a9b96a3206204ec9c587a529fa39b41a5913326063daca248eb721e24a64b138849300d396675c92c1206239647305585aa4a38a446188bf2b0a2312bcbd797013e22fabcbc8bd118638a4a4f870f1116549445f815b2f2e51263ca84f92a6e1e941039665309e3ae4a2496610a42147c28e8f4b0b925c5499f5797917a361c45f815b1b25549645f809f2a4a5e5c426949f11861c3c3ca972521fa15e452791f91642486c7f293db23da38a489a8ae9117e361c8178ad523de2ca4b8198f1240633ac43087c50f8621640b488c506921024531888b222a333461d8cbd04de0cbc5b198f329c6404ca3e84851186))) (q (q (ReplayFast.packedGroup 6 0x22fc0b281672612056c45e97972b8e4154aff4d93918e364c8a7586987b60d0cc34577d91861c3c43d977c9c5338a4bb097a12f2e22fcb7588c11b0e3e6c09a92ceadd75d8445d97a12f2e38a4b7588c729f222f49729888a9f322fc04f94f9269a5e84bcb9761117638a4865878f10421214b7588c7040e60cc036986d27b23614c27915f1d4619bc9b0906f27921adc3c194db0f6a173c2e58e710df645647fb54f99c525d84bd097972dd6231c27c878f1176208424288c3311221eca7c87bf0aae164c81597eb2ce54d36b7588c72f425e5cbb0934d1c5160ce45f82070f1e22ec41084852cca027c75c984f228660cca3984fd09f6406a865c8210cd2432a9a6c7230f1e22ec410848511866224b45911d0aae164c3ad934c9b27262c8a44e29af425d8471488bb2f2e407c4614e299c5222f445f8d93118145663cc91589c535d8445d97a12f2e38a480f88c29c5322fc04f8e292f425d84bcb88bb10421214b7588c711820cbca7a98a1309209bcb208fad11861324261911d0ce64a8c3ad86b7267e22ec97288c104de027c4108485250a0b4c96795a11f4e37fc2ae95e120fa6184827511d918621ec88e4e2998f22d8c5f58a4f23f25e845908e291e52486cbb08ad51e464f6cb6993ed16525e5c45d8821090a22fcb7588c7189e027ca7a8ae91b0e230c61d913523de61246c9940310f619cc80f90132e0661141629285166a1adc9868c0119d62fccc1094f11f2a4b3c6d298e32b7207cc1068fa72e8e157491e8c432bc2315c6669065243e60dcc7a94969b2f14c46cb9894aec322fc0f7812d29e161de1228d7aac570ca4b15504f9ec6413abd0d7a130ee01b4bb0958311821a7c3c788bf2dd6231cc8c88bb0c8212147e08835289e3fec7478f8f065a027c33f92b72b0e5d4c79c8faf0d663ea2c8cd5bf2f4161debd095bf117661dc4615583af425d8445f96eb118e560c45d9919264e261cc6692a111854c9eb7597612b0622ec99388c709fa35e4b0e5327a542230ac66c78f117619042428fc11ff641440368335040e3b0c27e8d79319a4c9ca4c8e8f1d72415c7d7937d2686383426688c2b23322ecc3b88c2ac3b5874463521fa9723aec90f90653231560eac188bf025a0f249539777296e3b32b0ec8c326e6199c7b957a1add6231cbb097a1117a1e3c45d8641090a3f042f288c326e61334440866d0cce58749f092c122e238e49a190c521755e8645f809f1d9951164638715110240bc8a95761917e5d8404f9665040e51148a1576191865d8445d88bd2f425bac463888f0bca19049d787c3279e3ac49a184db25814f3e45e96eb275e5d8445d93cf117e5e84460809f25b215e446387c50f2a179444795f32de6418426d93951f2a3ae4c6f90031d254f3eb7588c7117a5e8444788bf3142612446184cd11024f3c2bc88bf013e4a143a893951f295e8645f97a1013e59948449477288a5742bd0cc4f16c62fac52791f92ec25e84c3291ed1e524d9465e88bb226a12143208ad519d64ebc63c95832dd6231c45e8b351d321794b6993ed28e25d84b7588c7117a179445d8641117e4ebc8ee95832af609bca01809f3092230c1629285099a2204c0791471e6e0ecc7ca885121fe37bc95892c30af25bb2a38c8c117fe441cadc97a725b22ba48f796b528e22fccbea9957304248f499894b93232650c4c695dd1186298cc0c87951e56388ca4796f51c02556cb56990918ae30ec6215761917e4ebc8ee9583025a0f249ab977704f2463aa22c09f28ee4a149ef819328894ebe45f93af2cca081c04f832d02724a148a1830303265d829d7d3af1182595c45d8641117e5bac46388bd0bca3dd404f92d91186223444093d12542454c70e8dfd25824d0cb795657917e027c76653afab0622fcb8c96eb118e22f444685e5117e230c440915304de61e2730c6410ac23d1ac70c8c710fa6382ac1c8c526ca22fc04f8ecca3cb37ac2f291e4abcf0814af3526b8f061dec93556ebadd6385cac156ebab065bac73088c5275e3ae4b2b4e619cc25bfc42d96eb292a230cafa9592a92b5bacb7f94951189560eb7588bd2b06189473096ff10ba5c3c45d86410ab63bec4615583917e560ca3a982711821a7cb2d5827b04e560ca3a8e61069222fc9ab88bb090a5bac32088bd2dfe21647ba9403241a3f048285583ab062304b8788bb090a5bac32088bd1cc25bfc429885d117e4ddc96c809f065a0b04c7f8e231f8e3d8435d88351d062304320885d10b6212c8da8e93267e630c24791990b3e4b048c9854109823a1cad85583add65c3c45d84850c82609c45e8e612dfe214c42e885b109622fca01920d26ca15e471195831d72635ca0191b4b1af4cfcc6b55839cc2228c45096eb0c820d2445e885310ba41749b395831ba63a4c9709295254a46e2c6bc8bb090a19041a493750812635a952cdef319946d646184cd1e6d483604f920cb04f2314b75970f26c94b0e45e8e932586609c8da5003899a3d4480156ffab765c3cb75936511893986b758e612dfe22ec32096571d724d0c95296ff2dd6398445f96571d723604c339365118a0d2445d84850c82230441a88c3099a1e549e68881301e4f3c79b937520ea38c499f97ed1d26635cba983ed2ed55bfeb7f8e61b0ce5bac45e85e51cc24a2c6f7952b2f063e548a18eb931393986c3392a51182) (ReplayFast.packedGroup 6 0x21ec9e687b530022234b8788bf0af24b6446083351c5209743c696a52f6a48fc1af836106aa0fc4a4e91fd02764f7cba8969900d25b2475b8e9105ce6054771943520ea3a84964876b0ee23f4c3e787cb1066414a8fec8bf293a5c3c46291fd259e62147f88ec1278e37bc74984c925ba41da91fc8c5117e4b6446083351c5209741dd90f930a24f7ca238eb7247d40a606380c11fe1396e97288bf0f1a53c496793c71d26396c26490292e224342c28ce291182097411e985121913eae09c878d27be5274a238069302a3adc83a866b2e225244a548faaac635c3c45d57b5918200dcbda519f9c522304164825d2ae6494c13f919f24f54aee3c6944f24ce130c79b90750f92616a96cd2d9257543468688e8ea57722fc1609573118a61b4b8795f11176513c41a85790f1a38a480592bb1d7204ec09c98df2c6247743dc926725063fd47598e97098641d47718f4f201d58c68058ccd18762ba4527970f15aa47bc7f29399117644d4b5a8f1716c65b4c901986d3286298cab9944f106a231492e90651976313c71496312f5a512c6f484c920c64354c1c94e32ffa39345908d872e4e446419a950f1d4e4b7c90c921d320a3f54c8092132bae5d7c62b96a71e262cd4339842321424ee4a1852bbaae62314c36970f2be252bc80588bb289e4974a7892cf2576531cc029266a98f07ac41a88c51c5258c4bd68de9298e2214b3a54c79b0e097492a809f061e3fc4a66820d298d393644286412ceb1584b3a90baaf5b20d4b188579267e51749eb92632f5a1574a9e918d1b0e181c36a8e4ca57720d423f98c327ea4b0476192baabe322eca27857924ba1e34714888d0f6a21ec9e695f11f8a58a474b97f72e7245746c393e91146228498f8dbb2e91640eb53921918ae4874baf9902a24b22ec71482652ad561b646182c1117a61b421191252ff645cc0df806d04225fcc71491bd213e0d7c0c482651c5243b49298f6b2a065ecc8d75173aae622f48b993cd118a21ec3da878d2ff606fc03682112fe6108c8928e2905825d9cb9e90ed1d3a4704c00916f06be494c45f9503026a46ba8b7c8c524b645bc9b193b6b0db230cc3697a1117a610445e806d084622fc103916d280a0b249ef94f1310a06141b09482a80b22fc2119405213e0d840c295d0af43361c45e806d084622fc103916d2f42062c04d809520fe520ac36d86d118a22f4ab9842300da432c3da887b30024f343c688bf058222f40368423040e45b40e3982f066a51048388e9d22de4b24931933f30bd432e43d88bd1182361ca2788bf099a19042b090cb040e3d1c8b6586d917a43cc45d52c9a2de4b247495833abae484a865d3772a814d368328cbc9e2f4e6478b58899d8e3c5ab4ecd771e2d4e669cc8d76b207575cc8155739c525be445f4d899eda3624ab9969ca9f360b4aca9634ae7b22f40b084232e79587eb0f8e0b0b853e6e6f2961f1c19581eb0f9606add7230c44295fd1ea549862b7918c9f2b22fc0bc80951f295976b2e9260aac323043d09560a27b081c89e53e189fa40e2b90cbff11825aacb905709918a1e34be390aaac1743946c5569386a20b1cb4957ff89f25ffa884d1092aea582a950c8c30f1a133438b919b1e6e190426685e323ae156c3128600a3af1e3427d91d72fed64ce5ff9932ab2738a43c687972e0142ce27a85eb216559ae7ef8ccd2651647e86189591dd9640e9099903323d507e6f7938eae43441c6da51fba20e5a9ac2dc8bb267e616c74952c9a592230ab30c641266a59828f1cb35245563c67b698f0a2df45bc46152c98ce21db49644f139e26478c5fa91faa3cb378c8f24d9788fe365aa50c2c302ce52826eec8c71bb23772ca4cddb1bbe6522b66cd69024e5b329ccd1f927323f92be5cce52f9547de67191f6b207338cc81521399c65f2aa87cbf52a1d64166759904a1c333ac87057a7af4e484ab05d60b2425404e8099212a41f5e9c9075211af4e4842884d60b24215ad6b5a9108ac235844b905183a3ba0ed299ecdef029e4cf2799cf33204d48ae9159182a0b31b5c82c58c7b18e22eab1ed63d11855e86bd088bea27f056c89f53bd861e4ef2af3d5e7117954de1ed95369f33222c7cc57bbaf765e5a786c4fd1e1948963859224a707122ca264fc1910a58a6461878d1176133432085612c3259d430086252c5211fc9e38fc12581592eb2588c2ac33230c44287132c314ee6461878d27724e0ca0f50b78eb21e7c3c990b69c17382cb3553fb90ae17ac2f495410cd64fea99ac5e50c4a4cd29c7d84f278d53de12d88bf079e3b34a7b938ea02f22ec32088810e1e1e549a190172b2659526cbc48d1b2d564e71486b52b254c26b3785c2a07311e494f549b8b96173ca4d4dbb84ba0f6c19a93df1b760edca4e8e8d0076489c1409038af4322f40ad916d030e450a714ce29117e05a445f8e2902b65e84461930911764a8476184cd118e22043ca8e29117a3fec2bc888d2ec251dc45f93031d2a4f9cb8493e0af4322fc714815b117e230c45e97a1118a231c4469309110238a4ae3816502ce491cb069879303d5e8645e88c31c52571c9e588c7117e05940b3924730f15d864638d7922d157fe197809f23d152fe46387b5297d4c267149309118e05a445f5309af2e230c98487151c52571c45f816902b64f2c45e5309a61253d46c353099c52)) (q (ReplayFast.packedGroup 6 0x81c32090012ae6231c44084cd1c52099404f908522be04d49429255065a027ca279573118e1c543c688351c5222f40ad96b300da081cc4b9071256e395c86191d71c1a3d8c29e91cd0f0e452a842c09f1c5209944638881249a45a4a6c8ff0a543230c463888122d24a847b153f39c520f1c45d93f3025a07bca78918f02fe4212800d573118e22047148265013e61e48009285249a59b48a98e57111a22f40ad914100da081c0c3916ca4b7638492d849531c2230c41a9573118e38a4266888127c61e3438a947f09f23fe492082651e6e466c45097a30c823feca2797ff2922526c74795412dde4cd42ad856f28223b14859815b1e8e16fc03795e7251a462c72453e39c5263841e388c3106a55cc463826527c63feca5b888d3286479409a981b23166522a5bc8bd02b638a4afd9000a4b7361c09a8e29078e0994a43925b076e0d340a894b71fe1521ea438e28af4738a41e388bb025a07bc08097a327ba58942fe85f90a5e424ca08963724c14f8e71498e1078e22ec9f9812d03de5ddc98193e2b1c3231473094f51b0d39864619573118e21ec3da84cd1cc26384b0c88bd02b601b410390f31176513c7094e61899a55cc463887b1c520994c9b809f30f2400445d928523a259b445e8e61268e056c03682071fbd384eaa08e611eca3f7e72b916cb26f231c71482652a4e626cc3c93cb11793c56c898f14a5b34384a5c92d91fa94f863c693e0a3ef484c8fb99369e2b5b8478a8ccd1fbe384aca4d9492e8242c4b304f698c9a3da2c29ce291ad2614a7fcc8891ff13c5678a991aa44338a413283cf118e04b4c3c918322a55b86b70922121c23f548fa92132f964d3499452d9b06647d2a3fc8c711021c54a3f98570d561aa4aa0591ba1c2484cc8d5573918655cc0b488beaae755cc71492d9224a2304b49825d078e0d2420495bb279a22fcacb8e29224a230412e92d906920f1cadd95732ad63f6445e88bf31f215e4446983f279a1e3494187b526ae0eecc3195212e821f443e987cd1dae4c3499f5597af2e565ca5d91912826583c9ef81971e7e511a7ecc8bf069210247ec82c91c520f1cb4993df20b955ae45f88bb1c5209741a4956aa24b38a496c91252c62456a892d12525b255cc46190bba17605a445f50bb8f1a38a41e383491c2e22f42bc90bb08fe637c9fa8eb91d86417494f8d86a177385c45e95bb2e1e38a41e3834908124f343c690bb2be222fa85dd797099a190499a93751102179479b91911f0e42ea892d2d90692449445f5569a5ee55a46c452d9a5b205a445f52d9a5b2230ab18c2651c514b6671492d911820974b188f01047a4f149b55631858258c496c88bf30da15e446083351c520974ab9878d118a48fca5790351d72164c2ca94f11d6607cc0f5925321fe0f541ef94cd23b650e48ee835f06c252748af8def1f6a415c7c68e57213e06448cf5439917e53c40f581f311820cd4714825d2506408ca1c8ee32dae3e2c81482e8a4a73ae471488c104ba494cc3e5035a47e52bc96c88bf187661b42bc88c11c52231481a90ff07aa0f7c8de91dd2906408c77196a5027261440ec935f0322511c9de5851917e4b64c368c3b247e52bc81a90ff237a4774a418407118a408c7719851013e588ac28c8c121fe0cd4714825d23b661447c551bda5b2230481a83df07aa43fca5788bf30da15e419a8e2904ba46f41af8361075e5274a788ff11eb24d7c6f798ed1f1a395c84f8191288e4ef28ded2d9118240d41ef83d521fe52bc45f986d0af223147149483237a408c2038e571dc65a9409c900b03b206448cf935ea017230487f88bf0af20cd4714825d30a23e348ed8201013e450a8cfd4472779614645f8579118263b46f7809f22855a9645f88c1066a38a412e94f11eb23e2cc768def013e3fc281ac8bf25b2230419a8e2904ba231481a81392d4a47741dd985127be3a5c8cf9266ad4b22fc81a8139027638a496c88c104ba5ed419a96a520163334a5796312e1e55cc3c688c52a060d7c83f949d2d32511c7488eb71d424e64a1581d703224f1cbe0909f1eb2395c7699435100a498cbff93d50a7a605a9ccc8bf293a38a496c88c104ba5ed419a96a52c6a58c489a8a4f1fca2ba49cc970f15aa47bcb5a8f1716c65b4c90198bd30da15e488c8c01118a419465d8c4f2ba2450c59a8201041a5a6c97b8f8120263cac71488c1274e101c7564f2ba8b64cf405f80c90b9a29dc53196ad1e56640aa81c8bf206a04e471492d91182097419a94af290646f420e83bb078261449ef949d288e06448a182012a05640e96f96ab320540d671492d9295e53c487c9253917e07ac71488c104ba0d7c1b0949d1fe208341db83c12a07540c929523f917e58c496c88c1066a38a412e95730f1a61b446287b510f64f34972923f1d721654a789035287207cc0f58e5d21fe0f541ef8fd32dae3b8ca1d82e9082a3d648148f8a9cbb3ae471488c104ba61f41db835f06c20fc41e0949d1cba5b5c8af943700d2031c83f945b0502515291fc8c510f658c43da980130da4b94446970f0af24b644609573247e43fc1ed95211fa6201c7718e5b075e1ed4a90880707b643fc9e6887b2ae61e34b658fab1d3643249f49739261a3a3cc39945e9f5722fc09c813b066a55cca4e8e8d1f5601a46f798152092450c17794cca47f55cc462986d2c62) (ReplayFast.packedGroup 6 0x230c3c695730e162214b928e2904ba5c3c45d9505267e13347a985612a5215bc8c685f11f8222f4a3690772c321904af78e2904ba230c266957326ce1f2496a96eaabdf3b9caf792c10e923b127cdd3fb1c523e5412e970f11761904461878d099a3e6c705847f117a4b1c2bc8fc1118a0d24ad2983f2c3d3f0646188bb27c255cc3858fc09f2b38a4132957311821a0c46193fb0f1a20d43d084cd2e1e22ec32096071f2a22f4c9685792d42519471495611d724b04a5d9619118955869fd88c12e1e22ec461878d106a55cc34187a1099a1904b0395611f324aec85d88c49f2b38a413293fb2ae62304b8788bb11861e3441a86830f42133432096072bde4fecab9956111825c3c45d88c30f1a20d434187a1099a1904b038f99257642ec46255ef840e05a4ab988c30e161e3475c949d22be57bca788f95118a026c94f8195110a58ec403907f0b4a5c942b78f57276246fa95dc8bb106a55cc461870b0f1a2214b1d88072e4a15bc95d936c9f3355cc461870b0f1a13347cc88c52c322214a8290772c7615844039725267e1d342b7918d0be23b149338e8f25825eda9fdd3fb118638a4132966d118a521c09c813b2da159b646193fb118e55cc71494c10bca22f404f966d211204ecb6853fbadf238a289fc12d227d510ebaf9442aafb201ca9e5221918e220491054879c5252eca43957c9e0b4194aeb557d918e55cc714924d2cda55f2784d573118e3c2438788811e0a4feca5f5221aae6231c445989b24413e6e103878d117619042668de51bc6379c7cd96532ffe3b0caf78f5f29323ae409d8067218a3a342aa97129f3f0d24a5d5573a9ea55cc46388c31f3e22fc86394452f2e21ec3da888d203a3d94ae39937117647dc7148ec91182618c45088a30e2a1e342bc83c7066a097404f87872f8e22fc04f9573118e230c7cf90c7288a5e5c43d87b5111a40747b295c7326e22ec8fb8e291d922304c318e1f1142228c38a878d0af20f1c12e942b259e613c75c92851bde0834b5892552d464cfc18990ff26de4cf41b483672f9a516abe3d7c7286a54843fd97b5212e0eec1db928922664a147078069302a37c417458578fa61f348b1501d918655cc4638f9f288a5e5c43d87b50af222348fb8ec911820cd4714825d211a612480e9857013e626cc3c879b250a22ecacf90312b421fec7da87d30f9a1f448b0930d28bd5116ab988c71186223476488c111021794c2b878d288a5d8481c88bab0af38a476488c104ba55cc4639849250a61e49269152a18f55cc463888d1d9223048639573118e38a476488c104ba22042f2987930ad431ebcb90c7211e0b14c244f9f917e22f48fb8ec92e3223028fbc8c32ae6231c46287b523ee1c547cf94ef2796571cc9b88bb2ae6231c46287b5118621ecc0088a111461c543c687830f0e6314339968b2f3a3a4ca16870129fe4a52c9bc8bf03de04b4a784f9f917e22f4ab991f71f3e231c46287b5118621ecc00815b040e1c5404f9937309e457cb1e4f739186231c38a878d118a21ec3da84cd2c3219047b98ffb0ac24f848cd88a311423a3cb8897092a825fdc40d8f65266639d472a8ff69f3f22f4a9388baa3ef22fc8fb85792ae6231c44688c3118a21ec3da8ec911820cd4714825d211a612404f9879250a4154c4d959f11765684c0088211f3e09fc144963d0b323e3494496daa3ef22fc45e8ec91182612404f8207250a3fc26c6d1dd077547668ec88bf026a36327b9c8c3118e1ed4b0c93e11ee5510e90c95d7abae510c8fb4ec9917e3b2487983e31c5249441e3825d301143ce46192512ae6231c87990010f1a4fcc4638715326e5e94a6453f3af2e2204bb0903927e540067148ec904ba55cc46390013092027cc3c9797250a4154c9b963f2b4243ec45d50f3906a230c7649573118e22f40ad820721e622ecafd878d0e2a4dccab988c7117a230c87988bb1d92056cafd944f0e2a1e34103883524a238a412e887b24ba618cb1c88a311425274b58988b0f6a22ec41a973927ad58e64618ec9117a056cafd9573118e1c54b1c96972a8a60bc89e910ea6e74dccbcb8eb9099a220479b919b323e421281cd0392541647ec8f97feb117430c36a988aad6322ec4618deb09924c34b5890770fb2526c76b5739918621ec45d84c32e725ac479b87d92ac5527671483c71d7260fc8af9487a90e0d34a4e510f840e01b404f9089221d60be9288e291d9255cc46390f302b657ecc3187b5106a081c03687152c7260bcb718495208d57eeafd9848a7af3a3c2ba94ad27ad4946a7a92512ae623144619937117638a4764825d118e027cc3c93cb2c7e43ec6f795a127ce04e4b68944f299158fe24986d32c7e3f12928d4f5117a230c9288835040e01b40ad9573118a64dc45d88c710f63b2419a8e2904ba027cc3c96652c5a59a495b984f22be4a1414893c721864b241745251892a20d4ab988c7118a1ed443d9937117660047649047840e056c45d8e29013e599484493e7309e457c94296d121864f1cb9a84f9208d60b6c16925129f24cda6c6cd8d290e562a9b9ce29118a0f1cbcb88bd02b6231c9b993e91e595326463925d29914b6690e92d89d933b24461925b20021e34ab988c71102133438a8f372336638473093f3289e4a848424ec9a9ea361a796cff11e5a3b2404a809b032a44cc8c85085917a)))) (q (q (q (ReplayFast.packedGroup 6 0x5e9e63c97a726624ce496c93f518014acec54826f11864d44b7085e5111a4d1c46294a50af222ec04983291102454cb8c8fed0f864774aaa97e8a94b5b8444685e53152230c440826f26a2454c8ee9347118a452445d8db70af2024c75c813b02725294bb2962b0f361e0c3c3923b20323d8cc7792b324e63a4c82b866d25da3994c2695ab1b5a39ce7398feaaa231fbc3f4951122e15bbeb70957d118a62a4b8c96eea3cb62a4461826f2dc236dc9a891e52d023c6cb3f929127255a06b708db723ca62a4461888104de4d4444685e50c960ca42bc8093268e454c46291dd2d025b846db91e53152230c1379351012604ec09c94a52c560c549c95681a0623ed489b848d09223a4cb408f62afd3230c4408db711763fecb708579315209bc04991372fd24b44413881d1b5a3f8cc3992ef209e193487b8e40b0d362a4197826f07b6024cc34902106863ae4be792d12fd244dc46158a9b15204b4934976d315204b4b70955d0c4a15e444697a8aedb231cbb69354a4d35574c54812d118a201c2af9269118e230c93788850ce647748a6976d1b615576c54812d2aba4a04aae972d315204b41e4977704f2463ab96d6e1111a1794c54955d079204b404993552306230c77994b4aabb62a4aae974d118d55764608db7118a5b84aae972d106a15e4c54812d012607dc7ce85e5111a21f43da90df20aa3b8c19691c71ef64cbc461952d0ce664ecc7f938528ba3d84bb79301222245da7bdd8a9025a5b84a7d965f1ef5557646298a9025a024c0fb8f9d317e5574c5498bf118a639c6db88c1106a5b842bc812d012607dc7ce85e5111a21f482a832d265e230cc6f92932a5a19ccc9d947704f263fcc2591b926a642fc860911126ce4f4c8bb8f872ede3d0aaaec8c706aa56f4aae97311be63dbcae392aca5272314c6f809325260c1a956d2ad11814a4e46288c3315262fc09688c101264ea477993672525637ec5498bf118619cc460869f20f61e2c2658f610a161afac54d8a91e3a22ec46098a92cbe0b04049832d265e3ae446187952a5a53b446196e11b6e15e445d98df106a024c2f2888d279a406497590c31f7a3bb4758905723d148b6916969ab1535b8446385e51b6e2ba456a8f25117644d4c54969d17fe230488b809316c63a64b699203241622342bc994314c65434bab8f6918f2655c7b48093027604e4196928528ee62ac03498b8b2af655c9cd8beb118630ec883933923a24424b538cbd307a4cc4c8688bb1182231c9fa95a6b21b313c62b990d29723c54a4b93f520c53da6b7088bb0af2231c44685e501263da48b488c329a260f4935516991765b847b488c70af222342f280930c4e07c47df4f7b918e09949268f7b22d13da646388c11b6e5b847b488350af222342f28eb931be3f8c46188810e2a53447b288a10eee1e0c80c976525d654f440688111f655d9618a826524a940664618881111a179431393ad262a51eaa86cb6325ee543480c58ef8f161a7cc774e999e4a62a474c5293a492230c339888125265d9426286a131f64182b70d3ad117948ee09d8e97098a4f7c899923aa94b09bca525255a50a495296fd90d1bca4b7aa86d3ad1669488661d8ea72442230a900cc3b118648c490094b925f25434b705221a2125a9cbd39221222a4b6a77ac2c70452629aac4d5892af24f7a8ffc03b28c5373e45d8ad51b9d3ece3f58fb2a5bf313c61d88c325be47fc77a96ac9d3335dc9d68e98b1d763ac92b590d98763b8499c8c3b11864b7c8ff990d20c54b4645d84830b9a4b44bf557d1afa22312973d7331b11465e46283c90202465c98857ebafd622eabccd79925ce5dfc8ee94b0abcb230c3c5968b0ce62214af287bf29d14ab634f88c30ce61e2c45e92ad31ca4d2485f84cb2cb2389c804566fab8e4752919d2331b625d8e6d49762b0e71734c39848b2cdd390e1ed8e42afa349c4bf357eb89065faaaf2c8c324e257943c586732fa163061ed82451da53ef610381751f7a630475c9342b25b1e8434f878b325a1a0c41a970b25d54e4e44093930f864af486b936720b94af63c586a50cce5d9286bd3930c961a9486b98711d2543067b090c1257a123cb094fe38c8e3f8abd3cc4f1b6a5e9c91094b923fe30ecb54505d9d724172c1ec62503e23efa9c9d39330794066c218ae911762b5489a97332d35556eaad901928165dcc2e68def2db54b8645e8dd303e24b847df5221a662575a6dbc13526d1510e8ff9442afcf230c38a97d920a25f9ab95d72b1b6e480296ccccd2032418c96c4f95917a192c9dd52d9a5be4b629fdd3fb1f2a230cab988c7244222ec7b98e292e4a09749f092a1117a081ca4e9016ae4b230c3c695730e16231c4409725099a3cdc91088bb27c24a8445e815b1c523dcc1e3933f0c824dd444588c10d061e8441a8f0900da581c7a9856f0ab639148c2973f102a5fe479e4f95aae6230c9fd870b0f1a133471481691f2a0974b8788bb27c23e6c7cc918d118a10241e383492b4a618ca5d983f02723f6445e85792cba54f477688151bde46148be8229031e573ab2ec8bd11863d4c7a885f70bf64684b2e93e923093f669fd8f951f3646347ec88c4a31b38a412e970f11761904ab988c30e161e3426688852a0a41dc2b097252a523d4c99f856f231a18f47e090ff2b4a20cc41790f7103e3b9cc688ec09f83) (ReplayFast.packedGroup 6 0x22eac38c50b0a1a4f22a0fc8bb22be507cc38531b85824c6c7aa96f91c513d5698d8f552f2e55cc461941702d2027ca7a970f1176597caf69655309e25546f78207117a15e4b4485cd2952458cb198f4aad1357b4b2f931b2e1e5e5c45d965512aa5a24ab988c30e165b8c7148265013e593c0b49460ac675fdc2ab9632acab57b4b2f931b2e1e55cc461870b2dc638a4132809f2c9e05a4bcb96552a0e51869319460abdb597c98d970f117638a404f95ed2e6a0c3cb7182651186593c7aa97972ae6505c0b48eb90b26457c9608da51f723e7cb329711041a3a5c26188bd2ca61444b6094df24c6121c85592272a9a532c202908aacbf4c6cb8788bb10425e5aa30d46110f658eaaf6d31b02d24fec6c381352bd94c6e98d88c5058205a404f965f2e9a64fc4109813118619cc9e6910b11820cbc96591372f3e597c98d88c52e9a2084160910b11824b2c46186733026027c197913721de1a948a290950efe5d6c86997f509863a3abcfd79f224e453484a974306be472c45e95390af255e4a6593df20da51528a2c2c111864f340b4914506be5622885d813013e442c461931b118a597c339974d0f161a7c97494e5212a45364628821229a5fd42ae97c2a9cb230c9e694e5327e4c6c46282c102d2027cb9b9145213e0d7c72b8835239622f4a9c8ebf0d8e60ea9e6d31b118a5d34410867310f64f34acc8de909061ac498693b09bd337a4b2f82c1013e566498d88c50ce6604cba6882129ca64fc0b481f11b72230419795d9226e173470398dd1e95576643d8673065e4b2c89b95d91f4a41ea6dccdb924923f5a6f4cde92636231443d974d104237b46f293b6ab334f3498d88c510f6597cc09974d10420b04acc87b52571566641095992c01604e13b9588a397472cc09574dae9a22eac9fceb91e3955c69758de72ae23a4c9b38dad327d4c6e1608169013e0d24b3d931b1ee2080470b826f2eb60c4486e97c49c2f5d3445d809f1c2e22f4160816906925c74a72953911824ddcbc58fc5092643eabc5ce17117a5394ba688bb1e3a3ae404f953911824d2c09c82c102d20d24b8e888d2cbe55e4a23978b118663bc2bc9352ab331214bcf4d9d918a367407f98daa8a302bca284f5585823d5445f81692bda22fc9fd81691eaa4b3cbcb8d873092230c04f95992fe13d5645f93fb027204ec09a8f551b0e6124b7188bf027204ec7aa93fb026a361cc24877f0f0a230cac9832f025a22ec75c97972ae638a4a3a942327f6361c19788bf013e528c45d81692f2e38a46f393c70b9a613c6f7820727de3d2c45e90571c064bbca4890ff1d6e410cb5b827d20fe63e2a11d2632846222c3da887b2a0a58ecc2d8ea12a6e4d9cbdc92d520fe6294afe9698a84722fc9fd8169027204ec7aa81351b0e61243bf88c32b265e5cab9926328465182b71cde32dc5508e0968eb91bda616c41088baa8c3230cb1d964b212a5d0c33d9461213d5a6677196992845367e09c81652a01390ea678e429b3336646cf541da606507474652e79e422ba489a92e6b1e361ec45f4edb91820cd476d940b1d214ae63cd92b91185367e6cf8198a8a709dca295643ac864ba295cc8c50ce64ae2a23c27904ee4c0c9238eef00ae511a6fdcb211bf6486cc2193db15d222ec56a91352e6663c28d4d24f1e9d63766f791429b3b3674c6e5797a7f65e5ab71c8c32ae61c2c3c693fb2f2e37ae6f48deb2c9557f6ab988c327f65e5c41a95fd1ea21a0c3c6944f2c9641dc40296e30ce246a426185750d8a519a9fdc8bf29ea4feac35d86b2ae559ae6f78207277557eeafd88bea427484cb3597caaa9f08a4aa7567dad5659f2af1cf812bc63a9ab3ecdb52cfa58426e7cae91b9d59fe3ad91a8a5bf4ce462792de9d4b080475251e5ad56582cb3e96a6a1834d4c86058a9b152230c8f2812d2cfe5b84ad788c5110a19ccbcc56e1a3ca62a4461826f2dc2231c2f2888d205e4d44a5a567facfe231c8f295bd315209bc9c88f1b2b5e231493888c30ce62214a96809305825ec418883192dc204b40fb8f9d30460ca42bc91d526b24c14c578ed52b8e0834be2951f1d3608f491991bb2f7e373435391c7244a6092b3fd1e5025a62a4461826f2dc21794446902f26a222048a98f1b2cfe56bc46295e51e225dfa8f2d6e111764794abe88c529da22ecb7091e52afa23142ad953d0b921894c5488c30af209bc04985e5111a4d4444081f1303e5bbc75c8fbeaddf5bbc8188dad027604e48b1962b08fa48eca8856ef91764794b7796e1111a1794c548db728d2430c6f79057287a57fc75851e5a3ca22ec46194ed2a5947968f28f1d1b6e5b84c5488c323ca597c3ca826f26a222ecb2d901925225f441608ffb110215e475c813b027248ecc3792d123ca62a4461965f252209bcb2d88bb2fa20ca4c3497e8a5a34b4413795e1308e63aa968d2d11b5a39947498ff330e64ad49744e65918622043368e651ce656aa968d2d12ce14796c5488bb23ca230c13793512dc217944469347118a529404983291102454c926913717d636dc5748ad51e4a3c9c6bb913514c65cccb5a969d222e48b4b78920327da3fb46669031197a30ec2bc950d20325ba4770953f2ab64acc62790132f4e62a4b70888d0bca230c440826f26a2454ca52924d11764d1c462857901265c648ee8db12292228c3c188a125c1)) (q (ReplayFast.packedGroup 6 0x386ec5f88bb1b0e386ca6b88bf2b8e540409c9285288e49d2a6bc3152fcd3d8e4638f6329ad361e6c393ad1179361e6c3888d118e4c6c45f4d878f0e1e046c3914f1af2231a918d2312a1560b699c982c9b0f4c6c45f542181ba5082c5fd8bf117e361c096950102ca059c923931b118e5d6445e888d01265944a048def2f0253d42bc9183117e361c096931b118e5d6445e888d012659449a388c2a30723141e4977720625de48c1937928de4fd44605781917e4c6c4638715118562fe45f931b118e62fc38a88c2b17f22fc6c3812d2a0205940b392472636231cbac88bd111a024cb2894091bde62fc9d49367079223146c987770f065e04c788e95118641ec88e968b0ce621ec716974b261e3854921587791820f6cc3b5835b06a5f826c3d4f51b0d53c698d88be9b0f4fec6c38e2904ca5e5cab988bf03de04b498d88c70e4653c4afb8f1d1c7a4c0a782ccbb118a3334782513580ae3daa779c70f2ae6024c779870f30f255ca808d011226a22ecb6f910d29423d3c6cf92469e9f40447a79723058a0cb48805723a26a22ecb6f910d1e9e5284461812d2e464c6c463901101262bec9cf8f87027e040407b88c5248e21ecc488fc30f2e5a1a9cfd13511765b7c8869011012659bc09680592636231c0f898a9273e3e74c4390950332074c9dd58879e9e4c6c4639011315244d445d96df221a4e7c45e888d2942621c46180932cde04b497d932122a64774b6692472c1a3f0c6d888c50f2e447c891850b1f495b3689a88bb025a40440f8809331525b7c886939f117a3e7498d88c7111a59bc02c81652d9a068c2bd81d323715b7e89a88bb025a4044b6f816702ca491c0ad9011012644d445d966f025a50044629081212a230c33998d8a8033a7ca00913511764044461812d270e0f24a0a815b02ca059c98192472266089cc5a5415a02244d445d812d2dbd420674f9081118a44d445d901103e262a40969387232e0d2c8999303282942064618673210240440499135117604b4b378d9f2152404489a88bb025a542492350a9aa4e63664618f4f2636231c808809303e222f44468f9d31b23f0c3cb90a91c4e4bd2840d31b118e21ec4614f4f9e9e4c6c4634f4f91863d3c89a88bb025a42048089387079244cc1da83b9012662ccbb197789e9f4c6c46287b5118a21ec8088093226a22ec80898b32cde22f44468f64b10f40440f898871e9e231489a95ea9e9f4044c438f4f1ac235a4c3d4f4fb10e42047a798ad310e49e480894fb2636231c84091351176493c1e7966f31664d64bc098b12756624445e8def21fe22342bc92cd2f3542068088d652a11621e0969886a49f22ec0969011079e493c93c808b210246a4a8a583587c660d2c56d8d320215416461887b2a094046808957326422bf457d98ad2efa5e5a808d31b118d49e646192792ae65e5c98d9458a4f344d445d9279025a5402c3ccd9f288d49e689a88c302d205940b388c724f2491cc3c527982d2231c0ad88bd111a61c48ee816702ca571c45d8f1d2292231408083c924f240446d49356ad0f2314338968723593fe64198ff89e3b05a446395c702b63c746c95871918e571c0ad90a51e3b223445e50778e46231aae2c8c50f6a571283fc88d1f8a452283aceb9204d60b6590982c9c7b230c3c6870b1c7a37ac742970f11763a6c83a88c30f1a1c2c71e8e852e1e22ec6b18d6720fe41dc75c8f1ca0ef41dcc3885c92c765ee49415075918e21eca82933f20f622ecc3884c325815ee60b488bea0ef37ac46188bb20ee1d6c7a8985b2f7254dc3e487c720e938f671e88bf2636231aa6fc7a5091a13742964e3d9d0a5c3c45088a31c7a3a6c46194df117611fc6f38de30f1a1c2c99f92e525823a3cc3893c9091641dc31f850921ee4664c698e7730e538f69d688bc9d0b230c385970f11763a6c6b38e292dc61e3474288c7111621ec3da9505267e38f4c29834b078e3ae41dd97392a6e58ec23f98572a4215d4b888e8f09161e0ca264e3dae1e22ec461870b1d0a231c43d95052dc61ed444594c11c7a6044b878e85118e230ca6095c7117e22ec74d942b27625244761971122864b94a6c5491ae1e22ec31f88c32dc63a14a6088c711161ed4385887b2a0a22844518e3d267e1e3474d94910986231c46188bb2fb2122c3c18f0cafb35f647475491918641dca4890f720d2384475453b1ae1e22ec46196e31d0a231c41093b09c7b571c6b48d631d36359c75c8e3d2582390c76097f7098661ac70492cf2c993a1674288bf02d2358c6b3907f11861e34b718e290e165c3c45d8d691d363cfc11e90e31efe4a0c9f48dab2a0a40cc261933f0e964b04ab290231142228ca169277058e1ed4461887b1ac6359c83f878d1c523bd4c5393e9285262ec8194e85a7f65c3c6b18d6720fe22fc45d882f314636b4742816911861e34b71870b1ad23d549e385cd2856190c31f8ed721ee3e1c83b8eb70336425481993e921c53d56461985b25065412b87c8bf2a2b5e0498d88c6af0335a46b388bf26ae2314bc088bf025a5454b8757819c5255ccbc0835f118622fc0f7888b025a261c9a395c729e15c3e45e88bf111a4d5c46288c3130e0214b87966f268d4d5e1a59356aa13357c6b39508a57b230c41092bcac2b4fec6c356fbadf60ab4b0a582dad4e60b48f24ec1918a20847605179a2f2) (ReplayFast.packedGroup 6 0x3f36a788fcc9eef53c47bb5347a9e24d1a9ddd4f1277542b6a7890aca0f753c483d88c6a11f53c484750a5a9e24292816d4f120593f2ea788fca9f8b53c47e25275a9e249d2c64d4f13191511ea789446b1d353c4c7450c9a9e24322bb2d4f12ec937d6a788df49c3753c470d4f89a9e23e228e1d4f123853b0ea788ec2a98753c4a615153a9e2454a8a7d4f1229d535ea7894d69b0f53c46c35149a9e2452283bd4f12ae6230cab69077117a40fc5b18e2911820974bcb94b32a0a530c0ad8ec32b7e57347c188bb2c9220848ec93b325ae49b2b24d4f120ee230c5b188bd207e56fcae68f83117655ccab68e2911820974bcb94b32986056c04f832f2cca081cb248eb9309e507cc14963a9f074fecbac8f832e1a22f481f96f12ae6230cab68c0118762d8c97b8f8123ca5cacbab8b21320e480cc5e8e291182446488a921102b6542c84681ef025a53dca5c8ccd25f23ccaadfd077117a056c59b93fb149e56fc9c65077a0ee537c46088bf28126122904d4f1199a4802a04c8bf28124824a7890772812192c16288bf29be38a413295732f2e24f482a8fc305a64a1446195052b8e3e2470d879b204e37aca158ddb28323d44a789797100e157441093b5118d3d467a894f50af2365c246933f310216faa15d4f1117e50ac7e25209917648247665021a9e238a41db902121f209f4782838522ad537eab9956d118541de714826520ee55ccab688c2a207571c0ad9102a0ef53c446097972ae622fc3d284f920ee13747618f5d1c52192c2bc94df1ff2498ca1a915503de22ecad4943522aa55cc45f867b0d0246c493f942aab5356a4a1987ff30c620bcc0594f12f2e55cc45f81ef11763fe432587a509f241dc26e8ddb092249fc296942b2b2239acae2580bb01614cc29a95911eca452c8d98605329a54ec8d5580bb01614b2a1ad4f12f2e3b0cab98f5d0af223049319521286a44828aad4f12f2e55cc45f92091d863d742bc88c124c654848a1943522a946cea78957320ee3d7481691b31d0265347b15209aae6571c0ad9298a8575e5ca1581ef11764cfc2ca9208a2ab030c0629154a36353c4ab986812f2e3f14a6088c2a4ff53c4ab987a509f249fc2488fc523624a62931d7972ae613e4a6f96e324c546c6a789797117e46c489f88baae1b4fec5908a4f2e1a4fec5908a4f1b662b5479188bf20223db48f794f515d15c3645d8ad71e464afcb868b349b674fec5908db3149e47e4b7d4db3a57e5c3459a56fba9ea3c9a91ccda92471365e6cb96faa213442446154df8a62537ac16c26d2e1d64de7938f25326e2b526c4d5b916423db46c4939d25bd52ae04194aab1836304460572bae56230aab4cb21257e55a4c164daf9b5e36cc8b34fd59faa22eac89ccbd118a644cc8b921323e955d65908d89305944860659120abbf35d46b691032366571caef5013a02655d4c7e5065997652e490c8ccd118a32ec832921ca11b62fc63c56a38af25a8aab3d2f72ace2d8480896aeaadb5e5ca7894c128b222fcae3956d026a5854846925d117e55b409d8139306638a4a2796d0a4bb497474b8f8927be22f474295faa4bb5e5c45f956d027604e4714925d278e5e5ca7888bf2ada04d441a961530665304ae394b31eba530c761868325ca38ec45e87ff100e498c7a884c92bf6586c3ab525d9d1e3a6c92e96b8a11b4f1c714979729e222fcab681352c2a20d4c198eb92966530c19c87a10db2423486187972c754f1ea788f5d2f2e3b0c45f956d026a1a0cc198eb9025a4f1c3219459106a554c7448de50c7e3ffca1994c12b8e37bca56857b318643d2ab6d8332f2e53c4a6095c72ada22fc9b49665013e4fd445e556d917e027cbcb94f1296655b4a618e2904ca62daab6ce292f2e53c476198330aba201cab68de3251e4ea4b024de384ca38a2c19d79729e25304ae399371175487690e983323e93a16bcb826d1d0937966f28de3216d54266b29509117d61c60b49870a3eb47d4a7890e0a08b1e2c82254df8c96537aa0ed8a9283953268e194c89b3b3674bcb4deb9bc637aa752c1f11d49514e15f9452a7e307c49f8567dacfa5c828f2d1e53265486e45f98a91642486c7638f8515d135f69ed97451af94e9698d93a4a8130bdc17f82fb1c6e22fa7eacad525cd47d68fa8fd4aca322fc9ef9500b15362a49fd5759a7f62c8452791f92435542e8329796a3eb53c48fa55c5ab8a231a779cef3118d5416a8288c6b29b6534463507fa0fe231a6bcc88d118d3fe67fc88c6a23b44744635555aaaa231aca5d94b118d46c68d888c6b13f627c46358a1b142231a90bd217118d3e8e7d188c6ab2356444635831b062231a9e8d3d1118d5816b0288c6ad175a2c46352e5a5ca231aa73d4e7118d5066a0c88c69eef3ddc46353bba776231a856d0ad118d40b681688c69f973f2c4634fc59f8a231a93ac7c3118d511e43a88c6b1d3211c46350c990f2231abb2c857118d37d642488c69c3717b44634f898bde231a8e1c715118d3b0e3da88c6a9af228c4634d879142231a735c67b1cd5465ebcb88bb03f6465a98dd3ad117a22fc98d88c71b0e571ca8094d7275a22f445f8ec31b0e571c0f891431bde470ca808f891d72386c3bc98bf117637d487d8ebf118209bc94291352eca4f7c89990c91b5a63a2a6bcfc51d364f7c02b8f6a9c37386c463931b117d))) (q (q (ReplayFast.packedGroup 6 0x5d7c90c991323e648bcc0c86cb1ba55c3ebcb88bf010a51dc9c398f12f2d544ebcb9387117e0214c5f812d2a265e5c45f808528ed63b6bcb88bf010a22ec09698bf28ee544a75fc06f0af23afcc76852701a95de6bcb88bf11765de409683c92e1e0d2c91c5707917a2d2c5a697071cbe444c31d8edf104e546a9f3d79701ba22fc04288bd11820cd401b9421202a01bc7e55647a05a3f329c3d3872c8e02fc9f35647a70e5e5c45f813b04f202c48c44ddfaf2e22fc0f888bd1f3a43eabbad4c31de622f4bba8ddf20fd4e1e461832d2722358c4605525af2e22fc04288bd00de035406c84d909a6125410592c12a49358ebcb88bd1abe358cb2888bf0276021477981f11af24d1c462938729ea591cca18def1f9647c487d5391af2e0cb445e8d5f1ac6594413c88bf02763bcc0f88d79272222ec9a394f52c8e23146f790310af23f2c7da806f0a4e52aa9bcd79703e2059409c9026aca35e5cae39650b05b5e5cc1693789ad344cc746913b21cd3596bcb8d651ad20594b284dd7af2e02141068ff0a29f571c8134d9394c6373a9ddd5c727753bce45f8ef3118550be2bb93d11d1d470e8e1942f11861e2c1969797117a35e48e191491b2623146ed93e9229e47746eb93e9117e425493d91970f1e43bc9b1957311820f6c13783ba9baf15e484a8dd91bae414491b8e7b2f2e11f445f80851bb2375c8288e9f2d06502cbb9878f1bde59ac82b933d25d243bc2de8e531cfe16ac2d4933f104e631a73dce95117e62a40f892e921de39ec9b188271d6a038406f80dd1b5e3a84bdd80ff260645f46d483a11b460e6cb4888c31b1a63e475b80ad0fea42b48d28e6327f23b2c7f98eaf1fc644b275ad797238622f46bc8d93229e47748a490951bb2375c82888c51bb648dc23e88bf010a3ad441388bd0af235e46f7820b2cd63f2c9a98e7f00de535482b933d0b7a172c2d585a9318e4cfa75aceb520ae4c6c939542f917a35e46c9914f23ba452484a942f11763a54a0e937baf2e4c6cbca912f11815076bcb88bf117a35e48a490951b262314981941d00ae5942a0ed797117e4c0c0f88f6b2839631e41986fb318d48debcb88bf010a2314c5481f11176465c08080db00c648dc196966b01a5376ebcb8ddb1bae376445f849126f64dfc89397849b5f5e5c45f8085118a3a540f895731e9236bc11380bf2606450a93dd797117e0214196977320ae49eaa17c8c5020250baab9d797263644ba8cbc8bb025a465a8e1d1c311854696bcb841123495e5ebcb9573117e53d4b0a989b314222ec9fd915f11865414b7194592982505c3c1878727062084c2d515fa7f622fcc4d88bb013e55cc8af8207117a15e4aaa88c3282f5e5cab994590f06505a9fdd3fb16425d645b18a4f20ee53d47f2974527b65b4c53188bf2c2a626c7ea94e32ae66284197951907b638a4132979718f242444618c3b2a0a55b4600909d30ea3e04b1a96d520264e248f2972b29723aec6f58eb9204137ae45f94f52c2a626cab998a12f2e5414848879b1bd6604445f94f52c2a230cab997972982571cc249285259d5466ab995192ada230a8fdd1fb2a1e578cb955519917e5464bab88c1313622ecab998a12f2e3b0c461950529865164a60878d0f0e1e0ca0b93832c9654a42ae92f2aeaf30049fd8b212eb2293c7f293db16c65b4c83b8a631182626c7ea97571c5244646be98352d5636d4b3e8ae9117655ccc50979718f25c044618c3b2a0a1e6ca6091e51bd65cac99f8f5d118255cc83b98a12f2e5414c4d88bb1c525c043cd8deb267e300453193fb16422d8c7ea98352eb2293c7f293db2da65d5cb3e8c3b23ca5cac46194c1298631e488c8d7d2d5636d45748ad520223334403952921aa11fc81f966530ae41927aed03f2ae63d74bcb8ec328663b4c63c88c111865304ae38b6331362b548088c012bf641dc53193fb1642293c59a922b24114e0eae388bb013e5e5c9c18fc5117a081c8af938eaccb55ccbcb88c32982571c5b1907714c64fec5908a4f1d7259948f19200a07f23041978e2904ca5e5c76195731eba2d349df94f3207e3cd445e85790c063e3482b90650b7e3d2c1e39288b1375e5cc4d9572b06b41dc53193fb2f2e55cc5279835100a201c86a88bf202254645748b632e4e2b54c4dd89b2982230aa8cc8c12ae641dc04f832f2a320b749715835af2e3b0cab98f5d286622fcab990771c520994c1a8ae90cf6230453197971d863d749fd8a4f20223b8ca9b952121aa15e445e8b37227d3b8eab98e2904ca60d433d8ee311820cbc6bd9157054a58d4b6a8b6327113b4eab9867b1dc6230471482652f2e3b0c769513fa27e479a9c4d01115d241dc53193fb1642293cae6972727122b54a938b349da75b5486a82a52a6e3b4a6dacdb5221141de83b88be9ebb53c47ae53d1a9e24f42779d4f11de55416a789504a0ff53c483f4d79a9e235e2c9ad4f1326a231ab35d4f12cd6231a900d4f124014886a789220a99353c4a645443a9e2510aaebd4f12bad5f9ea7897e7118d3e56a788f95118d364ea788d92a23b53c488e4fd1a9e23f444635555a9e255526eed4f11bb9652ea78994ab13f53c4c4f58a1a9e2628290bd4f1242d3e8ea788fa2b06353c4c1857dfa9e25f7abbad4f12ee95166a789458af2353c4bc888c6ad1753c4b4554c1a9e25302a73d4f129cd) (ReplayFast.packedGroup 6 0x3a84779940f23416126bcb88bf30920afc13796bd250a0b0c9c8803b28a1359e02b8d9a9ddf5e5c042832d1dde44d46b3992ab29722f46bc994b0af220d49fa931ca33b5e5c8ce8265062a22fc9c392551d9e4c0a92ad797117e4954a8050fb9de622f46bc93472b8e5e5c87d88bd117e02140f898dd299220d4839971ea9875e5ca618ef3117e07c445e8d79229e454a87dd797117e021409a820b1fe15dd63c19774b297652c24990faa33b5e5cc69919c9b3f367cbcb519d91864674b3d88c1270e407cc764d9f9b3e5af28ced797065a4674b3d88c111864e1c45f8085117a35e446297772fb61e2c34f94d71b0e1dec6b28eef226a3a6c13b834b2b1a3d24ab88def0c964054b01905700de51ec7458f66aae30cb48ce967b1182230c9c398ed117a35e4ab88ded0ada4d2c7ee930f3146415ca925571917a35e4ab8857926a55f6e45f8d652d794676b3d88c1270e63b4bcb88bf117a35948ce567baf2e4e1cc7688bf117a59ecbed8d6523395f6ebcb88bf2fb6059c02b8f6aafb75e5cbed88c329865ddcc7488bf270e63b4042832f04de59ecb458d65117a44cc6b48f49208a4d9cbf18dad307e522c14a90152f214116bcb967b11864e1cc7688bf010a0cbc13790452d16359474691332f2a4fa42428fd6a33b5af489a931b1d3644bc7e257dba70e63b4b3d968b1de622f46bc981f2fb65e5c45f826f2cf635949b397e3307e0a54147919d02ce015c7b5519daf2e22fc9c3826f118663b4042832f208a59ecb458ef3117a3a346b482bf233a3d2499793e9202a4d2cb2157dba70e63b445f967b2d1622f46bc8ef3303e3594bed93e927425e5c45f816700ae3daa9d0d7951d195f6e461938731da5f6cb3d4d699d1a0afc6b4568b9186407c462567ba70e59ecb4598ed117e22f47c48d652fce5af2b45c8c32cf6231477988bd1af24d1ab3dd797117e021419788c304de411477981f1117a35e4b3d88bf270e35941a59134acf759eca6186732d164e84a7095c731ba41d4974908f04de35e4bb2936f29165a8a974d79703e262a41b9836f0335538677988bd1af24d1ab3dd797117e4e1c13788c3118a5ddc6b28085065e4114b3d8eef2d7a44d43c1834b2b1a08f4bca94e125364fa49749797117a3e2445f80851de615e48168fcb1eee3b6c0378e1505d2080410697dca5d35e5c45f8085065e230c1379045270e63b489a834b2f2a4fa4974823d1d3622f46bc8e8f2582376470d857326a6555c2e4933f2bc26324ae04e8faf2e0cbc04296bd226a3a6c960979726363a6c1a5823d2f2a3a3c9f4938b24e64ba482b9772a26b5e5c98191351d195ddebcb88c511864e1cc7688bf010a07c445e97772b8e386c7c490751aca0cb4777986f2d7a44d43c5931b2ca244cc74d8e8f26f64e2c939912f27d2369c82b88c125d25dcebb99344aeef22fc9c3977702725af4bcb88c31de61e2c98d90590f121a9cb239797117e02149c388c5117a35e446190a523ba63b4a8997771d723f841378ef32292511c864931b30625f7c09c8eef29c2313c3c590590f121a9cc548b2115d262245f58ec715aa3c947938ffd240a2d8cb6993ed18762cd495f8c012b724e74809832f197a40445318dcf2e664c24aba8d890b9a172462b921920c65e24baf991323e63f2c7e6922f00de3a5cb3b94211ad25fbab5ed797010a0cb4a3b8eef2d7a62ac9819786ad7b5af4bcb56479de6591c45e54e1af2e22f46f7864b29c2439c11e8edaafbf5e5c461938731da5ddc75c8fe104de0cbc45e8d79214a477446288bf010a5f7c6f7864b29c20afc8738f49202a034c01b80631d215f7ebcb8ef311861e2c98d90590f121a9cbef857911795f7e7bb97dea0b3230c9c398ed2eee3ae47f0826f117a35e485291dd118a4164b109797270e22fc46198ed118a544c45e8d791de64524a2390c9214a4774bbb8eb91fc209bc82c98a916422ba4c448beb1d8e2b547928f271ffa48145b196d327da30ec59a92bf263660c460095b9273a404c1978cbd2022313c7e88a631b9e5cccaba8d8918ae486498485cd0b92418cbc4975f322647cc91796772b9a4efc72f969f283661dc6669442a61322f4bbb8eb926125e5c461938731da5ddc75c8fe1117a35e47799149288e432498d9831065e43fc7a590572f565072984c5790b894166bcb832f117e021445e8def0c96538415f90e71e924054069803700c63a42c18d83120b21b5c36c85cf26113f86bcb931b0f1622f46bc8ef322924324a2388c10d3e60c43ce87a71fc212147e396450c8e15e47785777af2e23149c398f12eee5e5c4618ae9270e63b4a898ad5166a22fcc548b211e4a3c9c95f970f1bae3b1c7fe8b632da654246b29247010a3fc4100988917d648149f693a5180223141df88bd31e20afc460832f2a3e436461d95b9273a35a49b38e9b0f1635e485291dd2cf607c4b6c979527d20dc487795952d4e4a649f396f71d215a9e5f58b63166a22fcc548b2115aa3c9479392bf25ee4ce4b538ae931123b1c7fe92052da64fb48098cbd1de622f462792df2432315cbaf991323e648bcb3b95cd1b9e298ca788fe9118d5656bcb98a903e25654b7b9558a74b5e5c46283bf26ce2d8c98d88bf315259ec65e8beb1642404459a869f274a441cc189935189e5c1cb5795672db25734b748c3b21ca362c8fd920f18ae)) (q (ReplayFast.packedGroup 6 0x44ec76188c521ba104420792752292634c2bc982d117602140f88ddb1d72628c9608dd71f3a40b49fc91f12205376ebcb88bf117a35e47798d67212a571c8a498d302ce0594c1691531d86231445d91dd22764374208840f0af205ec0428ddb2a46359c45f8ef3212a22f46bc95c722a63b0c462816702ca44ec8ee8dd707be4f7c1dd836d2f29548e9fc952304023a947f880d10ba24f7c82b85c331f20db4bca5523af2e3bcc6b39095117a35e4ae3915323ba22fc0b3816522763b0c46290dd0822103cc698579010a07c49fc95232f2e359c45f8ef3212a22f46bc95c722a63b0c462816702ca103c20891dd22764374468808523fd548ea918f9d1d7e440a6edcec3118a40b46ed98c89e4b2cd445f98a9164222ec56a8f251e4e4afc97b88bd2672439460095cd3286364a8ffd79721f74a14bb85379af2e22fc04293792f2e22fc87d88c123fe3bba87dc8c31ace425477988bd1af243ec4628f89117e04e409d8eee9f133e24bcb88bf010a07c40b390269f133e24ae3981f117e0594a5e4f89af2e22fc04281f1204d359e8ce88bf1186359c7c490fb118a44cca7a93df27225e5c46188bf29ea04b4c5481351f1251ac8ce9133232e22f4ca18a631bf62d8c5908ad525ce2ba47638f212e8a538c87d88c5187653cc59a8dcf2b9a543caf190131d4202149fa90631ada35c4b5d8cbd199a2facc96960b189e315ca2154f5a9ea22fc8ce8d9d1f121a7c461878b2266359c45e88350af25e5c8ce8ea1117e02140f888bd1af2359492395011b623e74ae390c09b3b22fc89998a9233a230c7c490fb118a359c6ce8165297944cebcb88bf233a230c7c490fb118a03fc6b38085128a0d2c89993f127be3a54a31924b20ae377a74ad79711863e2487d88c5117e46746b391331d2a0d2c9ef80ff128a4fc4750808503e222f43c5869f27a23f14c6990271fe24fd4b358def25d638947e5546baf2e22fc8ce8d6711860214a3591dd0686533ca6188c4a8d73e24461919d1d423bcc45f88bd1af2465c87d88c528d655dcc06936722524fa490b878b21de3f14a0784bf1c4238aca1791b6a81f22fc8ce88c31f12465c87d946b1de6603490b88bd0f1655dc9b393e921de3f14462869f1d4244a46bc940f2342389ca3d5197af2e35c4c5481f1232e1e2cc4f8d992f2e22ec07e812d22f1530e09d94c29acf5e5cc5481f102ce359a7c4d797117e230c0428ef3117a35e47c497971186467445f8ef3315207c445e8d792b924d1cae3989f1b355726bcb88bf3152467407f8b35164253cc78c95c915d23b1cc498b632da6480cc5e88c11802230c0428ef303e222f46bc8cbd18763774bbc93791b0e298cc2192bf25ee3e048098da32f2e230c59a88bf31522c848ce94f31e3257245748ec731262d8cb699203317a30ec6008d8714c6610c95f92f71f02404c0428ddd26f232f407f88bd118215e477981f11af23adc02b982d2276373cae691e52e564864a9f979723fe0f1cc2e91332a9d54fea9f878b2bbe37bcc6e8f9d2b8e04ec9ef91331c665e5c0379499015a3b3a719d1b71c6646849f49794abbf5e5c77988bf315222f46bc95df262a37d49a94da39b36368cc0195c702ce51ecb35982d2276636c8bf8ad51b9e2fac9f497332b9a1e2cab4972b243254fc7108e2723413e264628ec3268e530c7c4966f027204ec45d8eef2fcd54fe750953f197a35b46b896bb180223045f596772462575c66683db31820d0cc06907d2fc64fa43c192449b0f5e5c45f80851bba4de446197791b0e535cc54919d01fe22f446085792b920cd47798d790c9640b4aef84d30a4e3ed487f882f271663249dd8eb700ae44ecab790311d3608f475c8fc52aae3e548a9933f0b9639fca9988d2a7775e5c45f81f13152366cc0193ba9bbb5e5c45f98a9233a03fc45e857911863bcc6bc8ddd22fa192c81695df0a4614ac82894e6a2fb5e5c45f98a9233a03fc45e88c10af20cd40428ef303e235e48be8fa3069a0d2c6cd98dd00ae577c899913b27be01bc01d9189015203528bed79716c622fcc54919d29e62cd459095c914c6610c95f92f701fe230c6b88ef303e222f48cb917d2236368c6d095c730e249d47e6979714c622fcc548b2103e22cd46e783c9025a02d40a54fcdab9a3f34bcb88bf03e262a48ce911b2b8e0e5c66688c3166a2c84a798f192b922ba4763989316c65b4c90198bd187630047c09013197a35b46b896bb11823a8477988bd23ca5cac90c95d724624c6cc6591d317d64e027e6cfcd25823a548e19391260545f6bcb88bf233a35c48cb88c3166a62a459094f31e3257245748ec731262d8cb699203317a30ec6009843257e4bdc7c09013197a35b4b5d80ff117a23042bc8ea1010a3bcc0f88d7931b645f48bf931117d64d9c9f48ad50f1643bcb9995692e56486485295c71f8a366cc6e8eb72bbe46847139036a14b5e5c5b188bf31524674a798b3516422ba476398932da6610c95f92f71f0222f45f58ad52e6655a4b958dcf2b9a1e2c8778cbd1d423bcc6bc90a51f9a49d498d91d32a7e59dc91895d7199a1fc43f695e1233a3a84a9f878b21de53cc35b848320c63a4cb3f96a6a7230f1caa755c9b1a65e5ac65d797078e097445f91ff233a62a40f898cb057e57249818d66a3e347c47da566baf2e059cae38085226604ecb358ff0a81f) (q (ReplayFast.packedGroup 4 0x358a6ebcdd72f2e63c4461832d2b36037c6b1559baf2e22fc6b896bd31e209e4042959b1c6e22f4a3b8d5f2ca2230c196919d1de607c46bc9341076a607c7ce8d63212a02b49dd58f1af2e22fc6b896bd010a51dcc7856bd827204ecb5e4d71af2e46746b88d6d1d4222fc0428ef303e2359c84a93792b8e450c6f7820b04020834c5f908d2a0222ec75c88c30f1641ec462840f20fe3594b2193e90cda652cc2a83ad21f64d026b2d797117e359c8ce8ea126f262fc84688bb20f6231404281f12b8e450c100820d081e54046b288c12f2e09bc197813b010a4a1489a951f06964a6a83fcef3117a1a9c352907ea0f7230c3c58ef320f6447441086731c5a43bcbba58bfb17e22ec9bc8d67212a46747508ef3117a230c3c594f320f644743398821257a38b4877907ea9e75e5c9bc8beb166a22fcc548b21233a53cc78c8b631e520214ae3921b31265b4c9f681f12286082cc5f88bb326e4afc97b96e92a02359410682011ace35c46b688c52d76103c208948d1e4a5e5c65e88c50822103c09d8085244233341a19285226a514c13b836d2ee2433a83fc78320fd571ebcb88bd1af23bcc6b390952b8e45248ee88c1317e22ec98d912f22a64674750926b3192474c46151dd866a5e5c7798d67212a22f46bc95c722a6477445f816702ca) (ReplayFast.packedGroup 2 0xc7893ad2f2d63c6c788d71117e51dc460909111863584c245477af2e22fc6b88085117a51dc19696bd1b3e61e46af91012ca24152b5ec8bf1ae25af44628dd72f2e22fc6b888c3065a2314c7882791c6e62a48ce80ff1aea35b40f897d3015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000040080002000000004000800089000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000040080002000000004000800089000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000040080002000000004000800089000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 84, 87, 91, 107, 122, 157, 175, 186, 205, 231, 234] 0x48000002000040080002000000004000800089000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
