import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc157b2f4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1822844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b3364)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2d44e895)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x110619430)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x105603262)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea5cd252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x14e29451883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xffdf825e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13683c)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x124898)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc2a853)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf1ddc256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x125643274)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x113e2026a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123896)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee5d5254)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12163b272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc6250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13783e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf5de4258)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0xbd5732e4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1be35c4f897)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x111e1c268)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a8a4)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1308b0)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762744c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee1cc33863)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12266)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x126e46274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfedf625e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3945a8a5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xa213c2684b)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x109e0c264)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12b8a6)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x103e00260)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0x129822)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11b62f26e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3345688d)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134838)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13c848)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfadee25c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdedb624c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3545a895)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11161b268)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd159b244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04406)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xeb5cf252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11e635270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1762744d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c124e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd85a9248)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20238440861)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133836)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b236)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x125e44274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744c821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12f82e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12781e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeedd63aa)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1035ff260)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdbdb035e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2b44e88d)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12d8aa)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11d80a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfbdf03de)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c4e89b)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1358ba)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce19431843) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x139842)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11862926c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c440871)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbc5712e0)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xff5f725e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac2d84b)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf0dda256)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0x11b806)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xda19416825)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe95cb252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdcdb2362)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be33c4f88f)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10fe18268)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x87)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc05792f0)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12be50278)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11e80c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5a034)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12681c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3544e895)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x10716f) (leaf 0x110e1a268)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105e04262)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xeadce252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd7da8248)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc2b853)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10ae0e41a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x125643484)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f80e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfcdf23e2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba15426845)) (.fork (leaf 0x15229c52889) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee5d53a8)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe3fa)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1378be)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc4087f)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12d82a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0xbdd742e6)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12964b276)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf025c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb836e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee35c5b897)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x111e1c436)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd259d338)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xecdd2254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x11fe38270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcad8e240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62744d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x117e2826c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1be27c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13b846)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd5da4346)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac2684b)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x109e0c416)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf05d9256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13a844)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x103e003fe)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1298a2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdcdb224a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2bc4f88f)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1348b8)) (leaf 0x1151d9)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13c8c8)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2dc4f897)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x10a16f) (leaf 0x11161b434)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd1d9c244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x106605262)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a824)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x16629c51883) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x130830)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128820)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac5d8ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762726c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd8daa248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1cc32863)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10c611266)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c236)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e891) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfe5f525e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12789e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a453889) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10960b414)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12b826)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5d64234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff3fc)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe7dc838e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba3344e88d)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10e615428)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf75e725a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11d88a)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfc5f13e0)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe05b9370)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ba36c4e89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16228448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123816)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeddd4254)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1398c2)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e440879)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x128649276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c63867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e821) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xff5f73ec)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe35bf24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x115623444)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1a233c2884f)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf15db256)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xb7d68236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x15a29416825)) (.fork (leaf 0x1161a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe9dcc252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x138840)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de33c5788f)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110619268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12c651278)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9c48488c71e353c7e46583a49e3b0f241ce4f1b8d36210c4034f19873a3c5e11b82351ce53916483874b1c8a1d3a78ac22d045639ca789c207041a39da788cd471aad3b0e7618bd89e1f3b0c5eb4f0d9d862f52785cec317a53c267618bd09d5f3abc5784f079d5e2bba782ceaf15d93c0e7578aea9e033abc5744ea39d462b8a77fcea315c13bf67518ade9df73a8c56e4ef99d462b6a753cea715893bde7538ac29deb3a9c5604ef39d4e2afa778cea715793bbe75d8ab49ddb3a945344eeb9d4a299a774cea514c93b9e7528a629dcb3ac45234eab9d5628da771ceab14693ab67568a289d433ab45134eb794323adc7508a0a9dc33adc5034edf91f214f276ec8f701793b6e47d80729db323dc0354ed791f6012a76ac1a90d462422769c6b510613b461198e729d9f15142dd4ecd8b8214c42cd4ecb8a1a143c48b4ec992121a6442188089d8f39f4231873308b53b165f586b717d93b0e5e68e81179d3b06563853915913afe31c863b0c7a18fc73c87230e4a245a75ec06700c535e648281e51af207b26efc9010b3625d42cc4e9d914a20ea74bca3f14823a6623689029d4f2ae473f8aba9d472b5c2a88ad89d3f2b1c49f8ac89d372bcc57a8ea981ca15c44804eaf95ca3a1c5734eb595522a9c49d8a829d773aec54a8aa49d773aec75a8ea514d63acc52e8eaf149a3aac51e8ea91d363a7c7518ea71d323a5c6aa8d5313993a5e74b89da9d333a644f44ea79d4e27ca751cea314013a7e74f8a109d373a6c5104ea99d5228ba75acea51d663ac47558ead14fe2a045378a6914b2296c5288a49146e28a475a8ea11d3a28245058a0513f2377c4fb4eb594323ad450a4ebb9d4a3acc7588a9115262a0c75c8a7b14d2296c5238a3f1266290275cca8314da24dc5374eb79d6e27d473d89f69d6f3a744fc4eb589d223fa752ca5f1d0a2982759ceb11d5e292a758ceb11d663a947508e9d1436287450a8a09141628144fc8ddd13ed3ace7568a2a9d633aac51c4eaf9d5e3ab47548a2c9d5f3aac51d4ead94463a0c5124eab946239f45194ea99d363a9450f4e9b9d3e3a6c5074e9f9d463a7c4ff4ea39d4e3a8c4f84ea79d4e3aa46a98d5113953aa674b89d89d4f3a644f34ea59d363a845064e9b9d3e3a6c4fe4e9f9d463a7c4f74ea39d463a946a88d4f13913a9674b89d69d473a644f24ea19d363a744fd4e9b9d3e3a6c4f64e9f9d3e3a846a78d4d138d3a8674b89d49d3f3a644f14e9d9d3627ac74e8e9f1a9635244e14e9f9d2e274274ece9913bd3a6e74d8e9d1a9a352c4e24e9d9d2e274a74dc9e11d3323ec4ee4e9791ee273a74ac00912e6002a749c00912e2002a748c00912de002a747c00912da002a746c00912ca002a745c00912a2002a744c005124e001a743c005124a001a742c0051246001a741c0051242001a740c001123e000a73fc001123a000a73ec0011236000a73dc0011232000a73cc8fd11f2244a73bc8fb11ee244273ac8f911fa243a739c8f711f62432738c00b11ea0022737c8f1001539b6476800a9cd723ac0054e6991d2002a733c8db0015399646c800a9cc7235c0054e6191aa002a72fc8bb0015397645c800a9cb722dc0054e59916a002a72bc7dd001539563ed800a9ca71f640054e518fae002a727c7d50015393636580069c971b240034e498d8e001a723c6c5000d391636180069c871b040034e418d7e001a71fc6bd000d38f635d80069c771ae40034e398d0e000a71bc685000538d634180029c671a040014e318cfa002a717c565000d38b62b180069c5715840034e298abe001a713c55d000d38962ad80069c4715640034e218aae001a70fc555000d38762a980069c37149c0014e198a4a000a70bc5230005385629080029c27124c0034e118922001a707c48f000d383624680069c17122c0034e098912001a703c487000d381624280069c07120c0034e018902001a6ffc459000537f622b80029bf711540014df988a6001a6fbc451000d37d622780069be711340034df18896001a6f7c449000d37b622380069bd711140034de98886001a6f3c441000d379620780029bc710340014de18816000a6efc4090005377620380029bb7001c20280049bb3001c20180049baf001c20080049bab001c1ff80049ba7001c1fe80049ba3001c1fd80049b9f000c1fc80009b9b000c1fb80009b97000c1fa80009b93000c1f980009b8f000c1f880009b8b000c1f780009b870fac0044dc187d200226dfc3d3001136f61e880089b770f3c0044db9879a00226dbc38d001136d61c580089b670e240044db1858a00226d7c2c3001136b616080089b570afc0044da9857a00226d3c2bb001136960dd80049b4706e40024da1831e00026cfc18d000136760c480089b37061c0044d9981a600126cbc0d10009365606780049b2703340024d91819600126c7c0c90009363605880009b1702bc0004d8980f600126c3c0790009361603b80049b0701840004d8180be00026bfc05d000135f602c80049af7015c0024d7980aa00126bbc053000935d602880049ae7013c0024d71804a00026b7c023000135b60028021000d35ae002801f000d35a6002801d000d359e002801b000d35960028019000d358e00080170005358600080150005357e00080130005357600080110005356e000800f00053566000800d0005) (ReplayFast.packedGroup 6 0x1c3461f50978eda245a84ac1e91209424e48281ed125607a282ecf3520ba39e2796cf2d1215424648481a507660c12847c37501b60cf2846c5730aea39d2845c67b11fd42260b6815c9d6f05b40ae8ead829a052c7394eef8a9e16ca75cc03102013a962c185851ce93ace48482d1068e0c12758ce7b08213aee2bf85791ce93bae48288810dd93bb6481861113321832753c5470c7618c2751c7330e6239d2757c27904ea245274fc79713721e4a842d0851d3e3abc7518ef715aa3a9c7768eeb1d763ac47598ea5156a2adc75c8eef14de2aa425e8a409ddf291c52d8eef14de2aa452884dd11fd3bbe5348a5714ce29f45468a9515413bae7758a771dde3ad45444eed9dde3ad47768a8d15463aec55b4e9f9d362bfa842cb13162242145808e9f1605421677b8ad11dfe3c1c755ce9b15f93bde77b8eab210e2a8c8428eed151d3aae5599087152a2a7a843d08515162a2475c8ee914e542167748eeb14f13ba67749085210e3aac75690831d6d421e74b8a44a10b41cc52a5083942610fc50a5081977e3a2c5e0507f97f23a245fd507b91fe32a43e88caaa0fb41f483d890919f6225467c507d920a41f483d890919f2225c67d507d920233e41b08cfaa0f733e47f68cfaa0f3242c68c90231a2d3b9669b8e931a7141de69f8e951a813bb67758a7d1dda41cc7598a589dd73bac83b8e971dc941de8398a56a0eb14dc3045073949e3ebc5285071954e2aa428d85151cf141be61b8c49189630f461f8c3112be30a2836c9070442066412a506b920a1eb420d86e4a0d3241421287ad1ee1419e73c90659d0a39da831c1af03a20642830cd710115417e2a285b8a0bb1a5c376505ba0460e9a82cc63d0c763cd2828ce81038a414282bc719122d415637c87010866411c73c8711122d414e38086fb1c8210cc73c50478e1e411a828c19b0321413e3078902a09b14dc307504b90aa20ea824cce1064a338a823c7151cf141164418872a087126420c8410a08323fc809903f892e126473a503d910221ca81dc21b20731c344824f459e8a39d270ec9031c4238743054e25920637e473c8e251c56182a81bc5b7205a37e473c5035921220244d7880aa06723fc7038e1109e140c63a48906a05f181c481502d8b66387c2db502b843a085c73b50298cea15242d9502798fe32047de8775120d39b63318e6d1ea93b461178ed0a04b21bc4d28874a0470ed480a8908a0430e8c485501f91fe12d433984eea03b2404071834f0205406e3f387e91ce940662cb8900a02f387471285b4a02b2324481501391fe13cc800901189fe39e2807c34106962452806c29d0f52135a805c31d063e39da804c07d00fe39ca803c2e505c639ca802c343069a2452801c9070e9e26bc3a8500191fe13cc70184ee9fff1d2c4834ffd900a24227fdc8891106223448481a503c93fe628b8519122d3fde4228841107e210c73c85110a26245a7facce1108e338a7f9c7710eee39e27f8c79913261e6a7f7c7ef10d93fb61ae888b12093fae484831f01720c227f4c0d71e7d3e161118f849fcf1ef43e389169fcb147428f89169fc7177c2ee89169fc3152c73a4fdf8b7625ec2dc4fdd9092213c48b4f7b9ef624127edc7ed0fd639d27ecc239046212743cc4fd7965a2d0a7eac4710c653f360158901005a2414014802f11123d747e6856f1f153f36482890111123d747e688fe9fa71d4c4834fd18d6a22b437c4fcf85963e5a7e6c9050f5a241424e86e709a613f479a4fcb864e24527e4c835136620e27e3c4df09d2134a7dcc71f1f713f167008e0909e93f0e6838e8f1a113f064a5815c9ecb05f47b24fbf85a20e9a7decc7f04fa32027ddcce119c6215442b8e789f73140c3ef4fb79cf21a5c3a94fb584460e8a7d9c49d11fd3ec62b788729f5f11fc47f4fad98b631b27d5ce351ce93ea66598e8d19693e7e6918f9e9f4f0b6c1ce4fa592c20e927d1c2d1073d3e863588e35106d3e0e7c18f6d106d3dbe7b78d2c9f3f3dbc6954f7d9efa241a7cec841107e245a7cdc49d0f313e6624e84d29f2f0ecc1d34f9589ea25ec27b4f93829e3e3c4814f8d83563e327c8c54710613e3e31d86369f1b1a844844f8b9202165c71285949f073e0c4804f898a8e18ec3174f6d9eda24027c3c49708b53e161d983a09f0738b471485929f0314cc73c4f7f8bd214a27bec25112aa094a7bdce791e6a1a2c3744f798b8616ea7bbc5c30b8e245a7bacce10642338a7b9c70112fe1bfa7b8c6e512093dbe6938e911a513da67b488fe9edb387470f85929ed71eb47b04f6989de26342784f678946134270ace191c2a18da7b2c14502b53d8e2b788769ec312747afc7c90f2d3d7632e89029eb7383c7138e789eb316cc4d085b49eaf1c1c38489169eab13444c684ce9ea7384473c4f51920216544d085929e9f393473c4f299e52241a7a6c8e510e13d2e1d0890a9e931a443724f47838606f47394f25839a3c927a2c54b0b653d0e73f852d0ae614a27a0ce7f029e15342944f3f82ca25340af4f3d84f609dc73b4f3b9e76245409b81230b693cee093813d0b693ce632b865f122d3cde37d89b30dfd3cd638587051cf13cce45286f89e632414211870b0dd13cbe16583a89e5b0f1c1ce4f278ec23c9a795c23b047a39ca794ce450e9e3c9e3b28e789e4b071c7394f238b7a26742db4f2185a2)) (q (ReplayFast.packedGroup 6 0x45ee770917b16d53b86770908316ad3b867788ee116893bc677c8ef1165d3be674d8ef916353af673e8d5f1e2a3af274dcf011d362c227dcc7b31d1a3ee28e2ce7d00fa019c0a18062a0cf0874389871d042e419a84fc5cf0266427a7bfc5770fca39fc2a5852f1efd470e3e9877aa383239c39451bf8572023a8dec2b900e941e615c806c9dcb0ae4026507d870a0e0a774c38502813bde77b8ee8a0e73bdc54d907320fa2aba780cef71e023b9454e4fc39f8641e28c3cfc3230d46168c29186a377337c67651b999ba33b28dbccdf19d546d666e8ceaa367331466951b1998a33428d7cc9b1dc546b663e8c8ea35731ec64751a998fa32328d3cc7b1919469662d8c6ea347317463651a1987231328cfcc3b1899467661d8c4ea3373bcc6124ec3973a3b0a8cccb9f1d85465e5bb8b88a32b2dd45c4519396ee2e2a8c8cb4b16c1463e5a68b62a10b421459d518da10a2ce2774ca9b1e013bde77b8ee914e93bde5388a869e2334c47884ef59a5e3c4277fcd311a693c1e6978d34a317462c5914eaba3162c82842d18b210a2c92781cf031615462e8c58eab1e0e3bfc77a8ef715a5462e7818b0ea3133c0c5864f119a663c427b7cd251edd41e668a9078a30f344c83c50b39a2242ca7e1ccf71f85461667a8fc29d4333cc750507b99e23a82771cca71dc53a5e6528e969f53328c7d4907b19593ea67d48cb6a30730ac762d09d182d3bce5f48ef29df72f9c77d4efd97ca3bf283fcbe11e094276784909d20fe2f7c7628beea0ff41fc5fe509d980e3022761cbaf1d853c3e5d68f0e9e1b2eac7865081974e3c2a784d1811e1242045d2909d176942068408bc2a3032e3c8bfcb7d22fb2d9c8bdcb5321072d04770cb2b1de32c5c77cce9b16093c0655690729d3741f474d8f011df22b2c5558ef09d373a6c57b507d95323b965388a849dcf2814773507794063b9a788cf1120ee3b9469e5077a0ee3512788cf1120fa3b9469d507da0ee350a7e1cfc31a0a41f467f4fc39f863432750cea11a0641f467e4ea19f86342a771cee320f632c2771cfa919753a5e74b907b195d3a5e7d48cb89de73bcc74b8ec517ed3a5e83f8c049de7301c6084efb9df63bcc7628bf49de741fc6014efb980e303a77ecefd1df63b145f94efba0fe300277ecc0718193c167828efd1d8a2fc277ed07f17fd3c166038c0a9d873b0c782909d17793c168408bca9e1f3c3c782909d17753c168408bc89e1b3c34782909d17713c168408bc69e173c2c782909d176d3c168408bc49e073c0c7828ef5159e3bf2781ce9b15f541ce8398f031df63bcc56650739d362be2773cee720e63a5c7718ea11dc2420a8bcc53b1205415e3e888fea0ab18e431e863f0c7641543558e7908661bec8239056a087423473a843920853c6648583c51e3145de48583c91e31425e63f8c81204e425a825c6ab209545d674086b10d1145ce0719088a2e3241c233876b0e9d417e2e0905ea2df185c3098830a0c73a04831516d9cfe0b3c05b80b29f7f242c1d98fbe9f0b242c11183b31f0a25341d3516b9f0a242a8b4ce7b20853fde73e807100c53fe641f88411ff23fda8b3ce7d00ce089403151659cfe03a406380b29f0f39f47c34f93828a3e4a8b1c87d113221ca74ec1b3036a3a72766cecd120145868458182a2bf242c11c8f1ca2bb2aa42828aa6a2b7134c4c184d8a2b31e544c8879aa2af05744a28160a2ab240c30889850c1d454e48583a7129a0e827e2cfc511fd45461d2890aa29f0e74485514d874e242a8a5c60d120545263058902a28f184448151459d1619fa8a1c24d120d450674086889d1f3a3c45e513f900e2422748ce9111b944f674486cc9d273a4c1f3513b9d0a125289cc751120d44de3a689069db73ebc76d51359d020642899c74f120d44c674687dea25f1bb4482512d8dd62412895c305121144a673f80b2a24f093c483512584a2241a891c255120d448674682c6a23f094c483511d9d0e159a88dce7d00c544660f28904a22f39ec013511583c62412889c30b121144461818908a21f0c24484510d860e2422885ce8f071d44260848900a20f040c48051059d06016a881c0ff120144060828900a1ff041c48050fd9cfe14a287dce8b031543e60f68904a1ef07ac48250f583ce2412879c809121143c64058908a1df166448050ed8b262402875c59b120143a62ca8900a1cf203448450e58dca2412871ce9311dd438637489049d2b3a5447950df8c12240a86ec8031211436e1cf890aa1b313d447f50d79cfa116a86ac4f911fd434e27788fea1a313dc47f50cf89e223fa866c4f311fd432e74a83eca19324042b788890b31431e73f85ed0a9214a2862c909112640547fe5087808200fc482842b12013bd677a908715622a9c554850511fd430e53684b714dd421e54a9086a183040448050bf83a2075c73950bd964e172459450bb85aa39ca767c5c11d9d42e6791902d0b8a39e285bc76b0ee6245a85ac8a710d9420e8418a16a10f421c54f5079a0f23472859d0791a353a5e74b8a42a0e741cc52950b1920611a485550af90da21c47ed86d9082142b63738904a157240c31e860ca15330f41078c3ea14f2de43208b7aa14b240c31d85310c21428e63f8767190142860e98794a13f175c09d8e791d1239da84ecbb321162ec284dcb8516f2253c5bd5099987a) (ReplayFast.packedGroup 6 0x4d5648088930a6e3d429a9cfed12114d46280865909b14d3e44c8e5d10754d3632c86631ead3e2e4808425111242347c5534b915610f437c4fc7a15a390c872528189be13a49408fc6a69310a42129117268f038448053458cca19740af80d71201389e86f8e2722954d0e0d89134a6834d043dd82ab12094d063db8906a4eb00d488b4e1d9206387493a533f91fe11f47b4533d9c4216d288dc06f22354cee7208830a67314242838916a0673804819533782da038c0af52b3920a3cd49598e78a553315c6358c7725514cd64828f351cf21a6489752d7a5ae44ba999c8af0df54af60be92bca663170473c532f8b8616da996ccdb23764a84995cce719d23dd466a8cd6a6531a348a04e019c123804867532799ae3392992c11124554c8e1db8e92a643319498fcc75190941ce4819149132a452a7eacf3520b23f5275ac4770c593bde77b8eb520e53bae4408eeaa63b01a48ed4eeba1c225dc775531b9d063cf2966c16d259a240a98ccc1d18614c5e48080d7261d4c56483806904f63df2989cb2702522ca2988cc7f05023202987c9011cee476c01b922aa61b37d480c530b8a8a20e471685baa1df332c66b52ada55a43ba984cf071de94b7e777854f25bd4c1e59385d716514c165a88b58a6071adc13853018a8618d471585baa5ff00c491552fda5f218da7f9cc7f1fe6320297dc6cf1ffd4be67038e0122654bde2a186371c5616d297acfd31c1a3ffa979c69122814bc60ea81cf1ce54bbe37d89b10df94bb621986faa5d714b473a52e982da035c0af52e7964e173c59452e597b63e345ee52e397b63b545ee52e18a9e229c77792df9bd616ea96ed0571e6e10cc47f52a9a35a473c8d78c9723623a5c95452db9f5e099a963c639258d4b6634b912f1c923f4a96bc97922594b5682b86fb25a710f447f5033a06644ca968c535108a4372919c63b24654b3e482869d1dd54b3629b89009cd705b44808173209a240a718ce311cd6245a965d1351d594b262958f40a58f18fc48b52c598ee3222961cdf91bda16f288dc06522354b066448c96a57f2f6c9208bdca57b03bc0ad52bb809247a295ccdef1bce433a95bcdb312294ad679a8e790d521c02959c69921c14ac68748df121d54abe23d862ca1934324956c99520314aae4538eeea55346d466192a1254f3334952ccd919cd4a8e35a88a50e014a868c2907b1ede42cc7838f9f1de94a7e4548e94a53b37b46fb90cea537051493b898b249d4a6631e8e78a52f18f489d529583aa073c75652938ad215b473a529196b22db2947c43511561bf2946d0ad13564382945c43511561bea7e8c43d1fa14a264828f351cf21a6477552878c7a11d4319528391fe1f3494152859cea3a04756528391fe11f421e90d2a493241421090ad249237dc940c98109ad49fe22f90d6a4fb3ff471490e6a4f7056c4a18160a4f3105c75852778a8649d631d8634a4e738bc7118634a4e343544c490cca4df2414440926d8d3a49ae8728df3225d3ede4838f291e4e11a47db5269884213fc26b52679e4e39e434b9138a4cb242444087e12485498e47f84fd08e64362930ce1d1f25497e1a4908ea4bb241c34e88c71ffd496e1b1833ca4b31ed42129254a4af13fc7ad525588d6197426852538ade16048448900a4a305ac0bd8f3ea49f150c7c9524d8a9e11f4468862ca45b195491651d79196475c483524b920e11a490852499bee37cc2694e0ba1be382c82752478e361c5c48b524589fa119426a5243921247c490552419daa069c483523f8f421ec47ce523d915e0dd437c523b913621e443a5239921243c48f88def1bea43b291bc905069e00f488c52358c6a18cc2a184711e6948ce2a38634a4633ebc869522f90f621d2916c56b0c9948ae4809107127a4422914c907034609dc891522788e213f427d5225915a3bba911c41b1d61488606f8e72a43f1a3c3529140a06f1be437d8e3d206d487623886430c5d486e7088e132289486689a9063036a1be290bc41d1d6148567438f3ca427241c23188c72423241c34e91cca41f119c27e84d49f1f151c7c7520d9cf23cd43558700a417242487390f10d32482629a8e78a40f43c47238ffca40b1e7c3d58f9ca407416479a92018a6a45228ffc7e30fca39d28fec6932281417682e8904a3f7241c234914b1c2644ca8fcc4710c7a47de31b899f0c6547d63489174a3df1f8c8f751f3825604bc79e51f19086211473c51ef8d2a45d285dc2d3217547b648391df23b601a47be51eb833244d28f4c0310102036488b51e7836644d27e7cfcf1215362e05c90fe9b1b36346c5914ea3cb05240a38e72a3c7241401a91d8a3c3067489a51df8242049479e51dd85c20b7c7395103a206250486051db8242049473b51d9920a06941ad9118a3af40541dc8908a3ab12b486b51d38d5e45028e8d1d10f520aac48351d18f5e241271cce391c6e20c276aced50d3e24128e7cc8919163ef463a8c5f18c9473648387a31ffd472e6318c72a393310462a51c7983230b283fcc1918654206840907ea1072dfc5c8517f96fe2e5a8c0cb5516d13c2e5aa8b6e9de33bc45a14e9b9d362c7a784cb07163d3c1674d8b18a2fb2c1c58c51839d8a460c6214ec5a13a3b14617509da13a45f47828f0917c5427684e8c1aa2fb45f47859181175145f68be917f172545f68bd917d1701))) (q (q (ReplayFast.packedGroup 6 0x52662f885ef1ce9525e7168e78a92b4f6c47f54938f921e4a960cc7725823a5aa48cc3d207630faa47d01b0d2a4502a46cc3f187a0864a45d0991209522661e895f187d521e39a8223120d521648590db12c64542a41c7c9087a1beaa40c4bb09723f6aa3fc8ff0f92434aa3ec5830fda21b2a3dc7c90f4e1e72a3cd35710e951de4809109125a43faa3ac633133618c28ebd1d7120551cea2b8792a4ff179423d927ea8e312ac5378a951ded3b4e4528ed2a8ab128c22f85e528a951be06e80e11ce551b6453946b9d7621b2a34c53711063ff2a33c9a9205d368e6d18e76a8cb2d948538b6d17054f3e4808425279d518e83d92a7a8024a9aa30cce720f5517e3e488fea8bb1e8c482545b8f36263c3c9536fa6de241aa2cc9030cba4292a2bc7370e7239d2a2ac73908f6435aa29c22b033206f49a1545181ee35640e680332889513e0199118a1372e1c84d8b6516d94b0e8568fc7258639e2a26c163126a056aa25d1f1107151263e287929f2b3e5447f5447835e08848f054459ce6402488b5443887615b420c8eb0a8831eb421284d2a87f1e9c3ca4fcb99c2338c8248fcaa7df2de49f78b7aa87b24040b69106a877241484a895321e950e609a813912295066a0c85391201508e1948e7710aa508aa1bc2a5122950d6a008ccca867254c892543188ce39e2a17c907034650aaa16d1d10f4644928bcc90922f2437276ac26d12ae09aa920d2411daa2412a15c907224624c489353038d664c0aa14d42912115096480834f284950a689f899721cd509e741827f1ced509601e90c0a8473a0c73c54218d664502a0fc905055248da9acc8a726b150768458634a83724048809419817645e44845417985231146239099182a471aa0ad12f24d6392473c532f8cda4cbaa09c33f24b5504648581451e394e3610f8083056a4e32a07cb27165204cc09d8e76a02313f4808540da1823644883540b91fe43344c390d0a81310f48665407844206cc8f54da59b4a39da7d1c90b07663e8aa02c49f09a9427601a92a981c24302972c439242d4a86484869321894cb6482911512b643da773ce871cf14db6483936d226d4f4e9e98ee726594f4e4848ee719b646ec9e992a0a7733b9c9dc92e51896316462292a8a3133b9c95051afa77246ba7d4d3b91f5141de83b9188a1034b8c84052bfa0ee4b8c95f909d18653bf69718efc9df74b8c77d519ba5c6466a755d0771d553c0e83b8f029d374afc83b8e9aa31741dc8c54ec5a0ee4b8c95f8ec4a2f741dc95f917aa3074afc83b92e323063152782d2bf20ee3c12778d077257e3bc277cd077257e3be2780d077257e3c0277bd077257e3bda770d077257e3b845b75191a31a46428c7d18d231d461677391849f873b9c7e151879dce461a750cee71d4141ee773907aa3674b948d951b1a5ca46c274bd3b91d2d3b8e9dc8c9d1dc5500e9728cc0a8034b9466153ff8942129473a4f8d8f72438a76aced51f1a241a9fece731da206cc13353fb81d203b473953f982c624e40b253f7893215fc75853f5893215fc91153f381ea03dc73953f190f221fc48b501391fe37542189012a7df191c3228e78a7db18f477653eb9cf247c43558836a7d34f248908914a7cf24040b680e321814bce35892f2a7cb44dc4d59132a7c730f48338c3ea6df1e9c9b753e1887a22b437c53df838a072c73953dd81ba42229edcaa90a0a2a9a9ecc90718c23ef499053d781de4f560be8162a7a73fd467353d1920210649e7c65d21d14f3695f90771df242f47eb53cba3a20a743cc53c98412082c48a53c7885a105475853c5807a0d6c08553c38c5e26a431653c18bce240a9dfc63d08e218c29dec3e11215421615a821f04cd4ede4408874a7771a547fe518da0ee46349dd8b151d824edc84253bb9d564212760d31316014b9665e87ef197d41de5639077158e2b249728ec112054b9605d8900a0ef24248bc8ac89dcf22ac68052bfa57e3b9c2139076a57f240495f8ee7085241da95fc90520ee010c77352e3a5c6241c95f92e512094ee66509341193d4ede781918aa4cf499c48353b5895e11dc86b53b381c64ec61b6833ca75f1f249b353ad896610dc90b53aba17a2c0a9d4c5430b9e16ea9d3c173259a437a9d2c0e127053f360228fcd222d3f3e48583c51f9d4e8e1bd836f10e14e8615182ad1229362e0908d8aa73f0ac4148539d91fe12bc23b90d4a4534c549148e76a7373ebc23e826aa72f39d475d9396a733415c3e28270a72f12cc21b8eb0a72b1a2c9c9c6a722814cee99d8838a7231f2447f538f9cea14bc75d89031cea406c863538d85320a429c5c08501061e529c4c1b7056a09c29c3c8ff270b12bc2598e74a5b3241c96c8904a55f4b842a792af1d754a7e470929ea19324042e2856f21913d0e73a8fdb0a9a3d0a9c1c031222d4e066f58df5219d4dfe86c8de921a5482e48489051cf2482c34c8e4b225d4df627f8df309ad4dee27f842124d24de64c084d2a6ef14042818916a6eb2414390887b225d4dce47f84fd08e243529b8c9071daa4dbe2358ffea6db260c7e9536ba6b62604900536991fe39e42199012a6cf22ac21e8ebb206d4d9647f84fd08e243629b1c2b520ae3cd496e920ca6c30dbc19e535f88ee3e1a9aec65d084a3d52900c9030c7648029adc9030c7614d4827535991123d8a9abc89526a5) (ReplayFast.packedGroup 6 0x56ce7868b83172956c661e95afa9de30faad6d385292556ae9ec90a0ab534524a0c90c0ab4f07fc0fd9094ab3b1e9cace55a5a0fe505aad1c54f1079548e8559522ab4302dc895559fa2863624891559d88d61d52acdc5cf0b693c368c58f0ca103462c8404f0fa3163c3a8ccd18b23313b0e8c58ec29d8b462c7625183a316460aa3dc49d28f5566624e87ad0f39565e29a90109dcf3b9c73b5559a6ae5564482533386da4ccaacac63b0c7a39e2ac9c1ad226956461548906ab1f229443a50bba1760d1c19e558d887e01249c886faa37733549718cd927a646ec665918919923fd4673531da24644940cf931cab170eb41d89536ab131f2481b5587806e04eca1e558587623a4a9ebc3dd27ad560e33a854f08e24f0aac0c6b7035e4f82a35c8ab28d555fe1138735120d361e1388d8704cd55f614b821f052155ee0249348aaf33cdc21a920ca54f1ed421284d0a347307461b906f233a31648d18c69234e31dca508c89236a533c9539188aaef240401e93e6aaeb373c6e5843d2a3555ce3f494b8a60b2e1484d90a7260950760af8fc128394af64828f3520ba108c94653d7a7ae24d495e50eb8a9218daa4bcc3d0e3a30fa958d2b1292e43aa941d2830cea23faab8c43b0df155be41889bd106555b61898cd4aa93338467188572a9155ae8959419a832240aab0c7a32ac150c6a1889069bbf4cc429b8ddeaad3242475983472acf36548895431a8623ca2ab2d4f721bd558e21b9506a6db241c3b0936caac31f0c3cc555f90f6227443b555d8a6218ec2e0911ca86f0abca1b555b8a9a43f2aaccfed06c224244418900aaaf540c4ba920eaaab242ca42890323ae0ecc9b755538a32108426755518a22145c7dd554f919a18fc318518b974653dc5d051b3a366462caa68b1ca317462c59a554d964e2ca44a48b14aa97314c62882270e6a241aaa4cce12846338aaa3c9090a6e1a7486ed0dd137a3ff2aa2c67511fd550e422890723e2119c794554188fa4dfaa9fc291053e0a5448a553d8fc2229c4408876aa77242489f89ad21e154e625684b11ce954de0938123122954d623090d6aa67245c31f88c1229554c643a89a310d954be75694a5225154b65818f0912022cc45999313162a45f2a95c08302da3f067e0815eaa53241c3d49132a87f3a8ca1f55278446521ca1f89069d2b233c74a5525a162548e7138e78aa43234c1e28830aa3f1a447519140aa3b0d0c92d551b9d7616caa8cc43d2a0d4d8e31e863b26c5545e845817d0c6554566428c87214631c48e54f6391563d8aa89c8a7266215bc2df5511914e3d62a84c6232a11543e2a788a710613bce75892231de5542647f85470c3a54229b6c69b26d945a66e49168aa1b4044a05550b85362452a84d01121a9541e33a8eeeaa0b4fd447f550388ce13f426b533f91fe1f3499f5501825a04c479e5169a11a45a2a0bcc452152505a779c0431209464e45f8e90a32f465c8c98b7916f62dc44a78b649dfb0f74803914ea80352941d99152a42b134c70484d09cc73ff473190f29d9323fc54a90c31ded4056921890923e240544cc88c721e63b243508e79242a448a90ec8191f3a47c440e921ca407480c48151afa35e5002771cee3280146c677191b09e1b3c3477e4eab9d562cd28d9d18b166d5006a0091b2a5c750046674fa99f52320c64a4efb9df64b8c7798c26a9ff3bec61154039df630827d4cfa928053a5e64c8e96a97f021ca5f54fd9f7a241c7f985d50ba2425aa7dc49f11fd53e625b88fea9ef199448154bb9ba652eaa61d01b298553d66e48dc528d953ce85f8e732176511a775ceeb12094a6e9e0929aa3f747ec48154d78f6a535aa47cdcd291d52aea558902a75b15b49d64d8b9b162402966c16d02e64b3487550139ba6404aa78c16d02e64b34874536ba6d6240a9a2c65126894d1e32886650cba4d1c0af52d5856a4b5296ec2b525b9494e2be9252a3ab17ac23191d4a3eb1cc48fa4f9792161f843f78f9712113c6e78d89089d7b356475e4dc79b9e371aa29c2df28a5501e0e382dd280d53be389902b0e3a3b9aa11c32b284553b61698221033a418a9f2d3e5120d4e9603f93a49fef050c04382331fed4a369468904a9d70b3411781b320a147be39891eea0470f8c81190209db33a6476c4f09a0ee3c22a74d08b0ce23cfaa73c22104e553967ce8ff90cb21352a71c8891f8d538634e888121c94e3e9c78902a9bf0d5c1a88914a9bb36d448a54db9bde39e2a6cc90b07ba436aa6bc46b29a55356210912ca9a71a744638754a9a31a744824ff18f323fc4255815ea99f325c74b54cd887a16caa65c7ef21b552eea5d8908a99303b4a63c049222d53161af8e92a98739d475d85490bc652e2a60cde709ad52fe0448e72a97b10942139118a97747c429a913ea97314bc87e53f5886e4fd29fbc43727ed52de99d8e78a91f372439686b3291d52cea59934aa96b242c1ef9020a9671abc9b354b1918a438aa57d08b24f552b684592e0a95714ac31d9146a9530f8c1ef945aa94f371c73a54a585ae0b6473954679206519c86f53a79206198429b9467274d51a6a3489089b8f372c6e385e31e85528e80d9024a94346bc8d85491982a3072a46d48d29222452a4fcef91de23f5c9898b14a93b3214850d40319263ea2a2ec1c128ba4282a4dc4d512ea135a998c5c52661)) (q (ReplayFast.packedGroup 6 0x1e9c72a87a712160ccc9e08331290a0ebc1d9832d2346240c7b9846b120a0cd419b88b329f6527ca7b816902da13542688def2bc6446484a82871b5e36d448a837306d63704ae187352a4e54a4722879910d6219c7088e791c42151437985b920be592aa4fd4fb0f4e242c19993c1066252141d9832d234659544818f7308d6241419a83371166058c47f908b1b86527c6e1890b06664f041989485075e0cb48d18905066a0cdc4599635050e43e488c8db50086495487f8d9d2c2e245410c9482a93f4f146ce81112186425484980432b72178c9fb8ea3287e39143cc886b293d3956844927b02ba370c6cd94f71caa4f0419b833302ba53dc93d8d9b1b8642244858331290a0ebc1d9832d2346241419a88b31b6a24546d79119008600d426884cf0946129c2f194672b7e39d472291331ffe38cc7088e35100258e4b07910f1cf2570c71092bf1e2d395684a90f9008600d4b2280fd099e128c25385e328ce56fc73a95291c8a3ffc7198e111caa38d4400960f221e4adcae18dad1e2e44a42a88311106238847308edf0ef2470c29f52bf862245b2a4fd01109ca40b2774c8ff29f6457c8bb8e451abe44a4061901120c2173c774808ca78b4f1487f810b084e4952861cdb512160ccc9e08331290a0ebc4599617122a08643e486fb0f3210e4adf4db3865a0cc44818f731b65468e48583ab061a36ec8a8561786e24f22aefc3ab075e24527b9d1d7118e44aa6d9c72b0f4e0ccc19683312caa240c9e08335066e22cc6d9886b1ee61cac3d3846b120a242cb1a95ff0f223914aef87a7120a11acadc828711fe4464808804324aa1344a7b816321fe422c08893a8abbf49ec0ae8dc31b3653dcaef961709a13dceafc88fe9b671cac6d987c328b557e624e87c50f3136ce3958333065a0cc4b2a890308d64f044828335066e22ccaff936f1b661cac3d394fb11fe1f143ce4db3a4f605746e18d9b29ee05bca3385e30bca20048878dbd256e36cca8590f927920864afc87c31cea1abc7b95617abc636d488c82852a160eac86d554baa96585c8d151bbac2e46eab00d6012186527a9e9d61727a54ee6aa5961727714f36b0090c327994626b0b9188a393552c8e4518bac02430c8c592bea34b552c8d24fadaa963eb274dd0c31d353b1686196011d8945ee861960122f53c168618f049de3430cb008ef09def430c77b4fd7ac023f5a770d60121863b828c8d60123214636b00918d16962d8a7b7d6171edd3e7eb0b8f9eacdf552c62b566dac022d22b35d601168d59a6aa58c58ac8b599c482964521f1599e3da842909a149763da925caccb43e49a095df920a58d4aef9094acc31aacb30920cacc737bc268566192fa1bf2b2fc4e309ce1be2b2ec42109b5596e7ed854d106159663e6965788721be2b2ac9030bc2194447184a90afa19bc32656538842106c73c8fdb267555ae776956aaca3242c1d583bd2299593e889830f2299593646887e10d6a20eab25c5cf220158267229608ac9319ccb23c4372a3559169a095deac8715144228d72a53318ec94c5641a6824462b1fc0b7225158f6468950eaad7452c8aa91d72ad558ee3d38e449c531f349a54e218a8a388441b8e29205d58e60fd871d251d58de47184a90c9938867108e2f106d4ade88792b71b7b44ac6de910eac6b241414e9236a3075804aa590c31d8a4724b0c9182a27f506489f5179a482424a89fd13f137e45e2b19d559220d58c621e9001206d58be3e48796ac5b45fc7865627920200f4b13562b8f923a7ab14c9592229589e48080b72c4b0d6c8605623910621ca774cee9027d588647f87c92811432e15b90caac3f108c73c4d959b2e3654884561d920a0d6c88a561b920205b444093571212362c98b5619a91230a2b0bcd1f11a634828c7d6011692463a84dcb732135585648187050e163cd42329501ac12584a8f9d1f32a023abab09c4d512ee1362b08d5c32c1f0f14469950eac1b37bc7ad560b88324baab04d0df1eb6452ab03c41b1bba2414779835b21295816483872b0f4e44cab01c9070d2e5722b00cb3d27822cfaaffc90b076608a486d55fd921608c41e495c2abf7242c1ed82291f4557e621d92eeab87242cae1914eabef16942d3933aabeb50d466c55f392160b44af8c90b079245aaaf7d5e32231513e154944e9f6322247d855ed91c657ae2be90b4abd3242442190e6a883196ca2055db8552576a759c909034a3aca910c0e72441579e2b78872abcb420c84055e192120694af055e3884e010c48051c580e208948e255e18766444aaefc04309a157760d290f8abb700e40f75443894e510aaecc6ab0df9575e79e822304ad575605c9100aba71f2c94f55d19cea515c8a04ef9a18623fc54a93db1df13c0678090c3a18623fa7dac3c91f69573e7519158ab9b1f2438155cba80630d2ae4c9070f6a11ac81855c7a99e518aae2c9091102439aae1c967204144de4839031137244da780cf011dee4f6c54b55c1920e1e8c7e955bf92160f749e094871f46241c48185e31d4553669e094d8ab7b52fc15a957cab77229c3f08872a2cb47748b24d73906e26d441c524d8cea49326bbcd771ae64252adcc4d709aa526c02194f72181542e149950aa553240401892a89dcf09fc3b88ee6ab6f10ec2539222a05730f48158c3eab6b31248378c3d187e525c60e871327de) (q (ReplayFast.packedGroup 6 0x16e484a85cf20cd40b6482832d066a22cc7568d7111fe4254b1594830cea10f4435902d20cd51c67de8c5ea4330cd419891350d6e1e9c481846b065a0ccc45992190f8e1ef498486630cb251c4963863d0c763a747ee8e5d1cf21bf46f494c0a4330cd419891350d6e1e9c485890308d60ccc459879724321c0443588df11c237b47a08ea31bba134426b86591cae581c8a491d71182453448b88d3269d3a7635b8837133e3a72984c9032ad6437c26884d50c7218f431d88c50e8a1d046f78e792c0e3f7489e56078c7a18ec96387111cf1591619a833112164544a7d9261283236dc3d391a31caa44d435b8e8106660cdc0ac815520c2240c2358db3065a22cc7f887950f8e1ef443588df10ce3d04a3886390c7a18ec963960d1d8e39d4b2296071bba1c6c37e564589a23ac42ff96451c8a3f747df88d31d39591626b8de91cf151c6481846b22aa452432c91d71182231c8a68fe72226234c426883aac1b186c30c88309cab05540ac833706663ab473d88ff0f9258ac7f8886b10ce3d0475151a39b6e0ccca7d833506620cb4847923d11fd592e6f885b49b6f0cd4830926101724544485814b1b660cc419688b3011252fc79591350d6e418c0a594bf1d0223fca7d890308d624143d382870f9243e488c86f90e02010c940843920ce135c7638e750a82597c7c94e25866a0cc489a86b711fe53ec19988b32a8a10f49b991e72a32153c43485b50dfa583c41b8e4b20b63892930d4fb24c236dc1b9923d11fd36dea7d890b22a2240c482832d24c21e9c19b833520c205549e28db71b66592a70ac43b1de548f6459962b10d6546283ecf1720c5418604e9236ac971e9c196833112063dcc0aa94fb08d60cdcadc964b11fe1e9ca7d890308d605140a6814b06620cd44598043006a41842688ead1e2e0234331913520c6479c83e86b706fe58ac3e4923d2cbe23843cc9281087241547518e152291592e860865d24aa164486f5261865a0cc4485915112063dcc0a58db3066a0cdcb1a8089297e3cac89a86b711fe53ec481846b120a22cc3d382872b7243e488c84fd03e6010c3e4965f0df21c04940871324c24da28a8c9052caa0cc41968335066e0ccc8a8908924f605746e18d9b120653dc0b7846b2c96468c3d394dd00863d5447f5151a9f636cc482890b2caa0cc41968337066622cc3d391511caa05a40b188ff211605ec6ce8179290a240c8eb83b308d64f14a0c80b721be452432e863b220e00f4021803509ae3c5c808914f1c8a234c2a787330e6218b4940951aa2a3242c6e18dc1289a058cae19151120653dc39a91d7076611ac26a84d12ad63914b0690de9cab3954a3894fb2c8a3054b2a8b8d20ee46cc8c7966d169e2d748cb8ec32336240c23580b7283232443d38db3120a343c4858331065a0cd419988ff152a4f6c7108c71290a475c1d583b3075e0c0417c914921be317ca468cc919c21974581952d2cd62d6484d8b991e1e500c8cf8fad261236d46d78914a61342548498043006a2a0c26b91771e32580427f8b6528ca3354853863b23022e548418ff31e1a42048d38c1d294241bc83f91b52cd23114634966f18ee31948e79308ac8b1e9ca7d890506620cb419a833323465914a7b816f02da240c23584d12bc65372b22c333065a0cc48d18e550f4e53ec6d989051216595419a83371166058c47f908b1c42521448191d707660ebc23593c51b6e044448a8e8d1b5e425487c90930076010c01a96451b4e36b4adc93510cc63ba48b08185237e41846af8d831b023c648a7826f11a61adc2a78e1d2ba636ec419530998ea533c6429435214233646658ce719ae461c6728f6f1d424c24859d0b31f3d36ee7ee90109b5f22ccb0b821929053956482890b06620cb419a833311660a3414390db229e23fc87c83ab075e37046da9617122a0864a414db3acaa0cc41968335066e0ccc9e08db3120611acb2587a71b66240c23580b728324f04482965506620cb419a8337066622cca7d8e5502d2058c47f817b1b3a178c2f28daf120a52fc1438e812232010c9cb4dafa90a475ca33865d220e00f402184d727ee50fcadf886b0f321394a834e559b66240c23594192782242c198832d066a0ccc72a94f701f205bc88c90951b5e36d46dd89151b823c7ca334e55982a59545c68db3169e4644a389077236659b45ae91971d86466ca7d87a7120611ac05b93c1120a343c4858331065a0cd419b833302c623fc54a8dc327b639549e088ff0f4e36cc05b872b2bf20cc419a8333051a52fc8a7826522693956638948506020eac1d983af05f2332462f948d19c2395464890c3212a424c01d8043006a591407d8a8309ae540c8bb8f190be62c0ca9684ff16ca33545bd96012cd62dc45ad9181170a5194841917f173242047868f0f29fe30748cf906f20fe3eb4b348c4518d259bc63b8c65235a473c63a94a1299e46d4a1a8cd919ce461c7b793091f3e42cc7508ce519ae527c6654e35aa1643e2b25d41924f605746e18d9b29ee03e40b78dbb29bb446484a8daf29b938863d3872b2bf136ee481890b075645446dd9467118e444aa4fd0a1190a31fc64093111dcd39564828331065a0cd4459828d297e0a1c89a906321f21adc6da87c9122a08643804db392160ccc9e083311b6652141d783b3065a59544818f7308d6241419a83371166) (ReplayFast.packedGroup 6 0x40b6b2a96351e761ed44858331065a0cdc19988b321b6453c8eb890308d640b4198833321b6240c8eb914f2c6a36dc79d94fb11a636b41998331229e242cb1a8db71e76240c46983c529f60cb419a88b3211e58ec99988fe9b5b36b4a7d83310666178c2f295bf1c4a23fa6d6c8ff120611ac3da88b32c561f2471288df11c21e6482a8ea32292153429593bf2af140b6844927b02ba422ca7b946726ba0f14469854f278640b447f534f894e106c26855799e6a55e2712d62b10d6488a999c54f0cea4fd431a93c31b6611dc96f8fdb26764a62b1dc3310666178c2f295bf27ea23faadfd5bf1cea1a44aaa4f3b86620ccca084db7921608c44858db7028a240c9e0963511663cecb1d833306620cdc19a832d2caa58d46db93c1121605149998e251e7622cc1b28373261223fcb28890b269e594448588d111a6454c1d7891505624e7c6d682710d6e495c90c534f8f92240c23587b5093a4d3c481828326c60ac4ab5891529ee59729a7d53f26f64d3ca7b94e923f248cc906534f92064decab592450c764832b1dd60711fd499e31e863b24cd4a3e380928f0f0e58ec73c56078a9e1f2433a843d0df247e479b86b11e6a546ca60c4771f1d59761d78e92a4af1fac8fa4f3b9e7623fa93fc4a324fd3cee4858db7028a4ccc19a8331065a0ccc847854f06e258d4712890327821ed419b88b320c619d49fa924d1d5a47e4b2882b50522127479d849d2c6a4fd44858db72666389419986750a9e240c23593c10f6a0cc419683351166234c46788cd1f7e416c763866320c21cc4399878d2a363aec7ed955f087e4ddc9d2934909ad3cee93b93c31f5e11dc7ed950f26761adc73c826f26f610c46d6816d053e00c47ac8f3b220d41860a293c1120647e49fa854f08d61ed4b1d935f1ffe3f6c348951b1d7639d421890609d8f1274481846b0f6a55ac30d8ec71fb6495c72b9602a4af519ca9192572cb9395e7268e3f106d3896481846b028a052c9e087b506620cb419a8337116653ec0aa8083297e496447f913520c61adc71281ad1cba4164ab596451cae50648a488c1269a19e4a604e579cba43fc86091db08523a1426b8f352cbe48caa60d2331fa9397637e897d0e014866481846b0f921be4380843920b255aca8287331d463f6c2a688312c8b233c466934caa0b11ac9af947b1fb639d4470854d269a23344185333921636dc0a293c12c6a23fc1b7890308d60cc419988b30f9210f433a933320b248d41e5905b2292405c79a84710a9e18da9e2c36f06da3894a5f4db7921608c46db8331066658d43da9655065a0cdc45990db229e475c481846b278a242c19883331206453c6db96350f6a22cca7d808311fe4decafe88d32a0a55142a79583278611dc7ed9611267620e43588e792c8a49ca9e2d08924f6057484594f7278a0cdc199815d29ee49ec84590890662436c481846b229e475c3da832d066a22cc84795fd11a6519c2a793c3205a23fa9e2d5fd11a6519c9ae88ff1eaa560c3e4843d0842405c906535d82ba53dc08888ff26ba3d54214941aa05b153c24e8f55248a11dcb09965309be405ab22c5e31ce94dce0b4817b02c5488e21c92229f6717949af4db786620ccc485823112160f148a75635ac6a1e9c6db873527223ecc3cc5151918e1fd49b755f78d2a4dba6dbcdb7093a23fa6dbd6351b6e48f447f53478e2639e299bc54f0f4e240c2358331065a0cd419b8333116639ec01a9117087e36cc2d985b921164cdc9a3956b09aa18f431d86170c2a37d47638e791fb657da6d9c86b0af250fa6dbc3332caa36dc19b93091b66127447f4db386ea0dcc19983312caa242c6d991511b6e59443d38145120624141968335066e22cc9b98ead226a1adcb22963506ea36cc8a88db7205a1e9c481846b120a0cb419b8333007a010c26894f7268a044447f93c50f9258aca0c879910ce4862b22d09529ba05bc1d7815f229a422c08888ff11a64f143e4923301725912984c16902f6057ab22d0670e014dce4828035222e537408d816f1e7d562639587c30f3140b6b1a8db7121659548a8890506620cb419a8337066622cc1b6836f06d640b41e291e722a63ab41d78035222e537421f816902be23fc845849d0f9258ac913886b2b115606a0c910eac6b58d424e88feac6b242c11896349b532414a85891521f236a4148563592164544b1a8ead066a0cc489a95810f9223faac0d58111fd418673c8e558a56431ab1ac32d066a241401a90951b6a44649a08db7066e445c21f88b306660cc4b2a8db322a2240c23592612c6a395401a9117120611ac08d93452b1a23fcab584d50e26418272ace5502d2057c8458d9d26e623fc88395890b0e495272ace551b8637049a3915309a213548eb8def2a4a1aac38986fc9cab0a4c14d83310666594448a502d92160eac1dd914ca0c318ec80852619216468c8318eaca347241401a911703f242526dbd151066e0ccc0ac81551b6e1e9c8d1873528be3fc28d1d4fb22a205546db91a324c202e4a0c833520c2242c6d9890506620cb4459902d12164544481833520c2468c199833729f605546db87a724c250642358db306620cb49b08e55226a1adcb2287332432219c4348fdb0f2e1f1c3de93090cba045c70a9106a05b40b4740913523ce1adcb22854f0e66486475d8fdb288610ec70a901d0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x4f1446390df0a5e54ac855832d066a22cc73d96650d3a480c96a8eeb2afa3a8c9085665acca520c47f551d8fc2153c3d3951d2cc653dc7ae86590cc6057c8458d8126ba3ab489a86b71d3a543c4218841119e400c7fc8f9d2afa40343de95711d4645c49474d81a9ee24244828d81259e18f4b22941ca6bb153c4848903118e00d493a90c1220e10fca0c85b522923c6c2eb9298acc724243f08903118e4dac235832d066e22cc86f90ab283214dc6c093eb2aee598cadc55738af21524ab9516f92160f148f395d39d5a453a6dcd607237e3cec48483331216240c463846b278a0cc41968335066e22cc9b087e11b72574c845934521be55ac85594190a6e45bc6c086b726ba4b2aae9cf3b12120cb419b83330fc2581c9e28903118e4dacae994f71eba4d1408888ff21fe1f24a0c8f1b26d1574e4598333066a0cb41988f3b1212581c48593c5237e0cdc9b08903118e36e43f0846b21be42aca0c85371b0255dc9ae96411d5a44d474e91f11bde38763d384d09b03242446389050f6a360e9379264a6bb00d493a8115220136e686d914f1b724d72930c33106665042a95c90b04620cd4198832d0666423c19b93b12a56153cb03890b237e4f1479d89091206231c3f088b320c61e9ca8e8ead24c2220434e954726a257a47fe843f1ade506447f91010cea47e49a485b4aa3b11ac844927b02ba453c84594f711a618d4b2084d1267637bc94c552b866e0ccc1988335065a3cec4849607121646fc48188c708d654ac0a28fc111fe3894a7b816f2c8213f427f92652a3a0efc118914eac7b1ad4b1e51bfa78a240c328857d0cde58da801d05726d14d8e78293629e4f3c9c2339002a78b242c1188f3b12121f8448193c52782242cb038331066622cc8a785e124f6583c2f2854f21161ac4a61843b2a35474e34a87e723a54f1648582311e76242448188c7065a0cc419a833706664f04b0390db229e36e42f0935d920611ac1b98365211249ec0ae930929ee05bca338da90f6a4d7292ec46b24b94d4693a9117120a10a43da869d21c9581eb038231121545862a89419225140369238f5721f242548068904ac0f3cec4848903118e11acb0394fb1166242c47f91612a8a48049a8814b278a1f842a791f927d61f248095351920611ac48488c722c24804aa288ff010653ec1988333229e4d4448488c708d60cb419a88b30fc2153c8fc831911a64cec31a862d1cf2404423b92e12c823aec43085fb27754586198833328213e1e23c872f1f0d3ba63e787c11f394d461968331066a0cdc19993610fc2240c463846b29f622cc8a788d3258635c404188ff20225904a7b86510cb2198c32e8163211604449b490ff12fa1f3c3e0941921aa3e748a486191071369e9888e771b5f31fc13f8c80acbb220443b53639fae4eacb0055bf8f6a3cd49674d719baa37649d45369a6ca4da2a13cc7f19024c44a138ff2a587374c6eb93a8a6bf11849af55e992121a6caf451418d2a1ac48a04f93a6da50c2940ce411cb94d262e785d71cf1581e9e083310666581c8eb9484ac835904b0989049d8f37646eb901121aa25f49b25607ac0e11ac4814db38d623aea999d011202610c44c490d4a75347c441d8fc90d56151c73c56079216240cb0393a912164f04198833304624cca9d4c2311e7624243f08331066622cc3d393c1229e23fc04194fb282255142a788d310724cecac1884523e24044218964b09ad4cce48583c5229d581e48196070f4e0ccc19b93c126e63cec484832d06620cd49b087e106e60d9447f8083121653ec99b82312782436c8a78db9266624247aa84d72a0617d427f8f1b1cf247c42a393a8a66f24243f088810d3a49a47fe92430bea4912999c9052a1657ba9d4c8d31f91581e2f089029da72344769533d8a8e3f22715d5b91c8a4042b0ad28d08424172a80c7b5120611ac7aa84211c4e5404b0a86971cba38fc3aa5017a02e40bc715933cac83456caf196132c821352b2ac66329df196448b506788d61ed49bd934d0e0a5402b32c9051c4e59948338d6b29dd38d6a4d84d708524302b0bc43928154036021900cacc3598473c551d920a54741b896171c6938960b4817902c558d68fc8e789e77242c79d96350f6a23fc7ecc7c91fb140b605b93e69e7758d44598f3b205a4f044818e252caa581c47f4db78afe56dab2ac8ff12165954816833120c63ab473d96351b6e3cec712833706660cd419693b10a9e4ea4481846b27821ed4459849d266619d499b8db311a6233c466905b23f23bbc7df843f1d8e4e949a486632502135c7c9937710f64b0a712d3a9121640b4b1a8db711fe0dd41968331066e0ccc481846b27821ed445987c9093a3894b15879910d6237c47088670e621ccc75190551e863d04ab5941929ee4d1408890fea753242c81696351b6e4ea46b888feac7721344298916acb7596c73a4dada83243fa6b8d4fb0f6a0cc41968335066e22cc712962b0f9221ac43387990e621ccc7518d7106de40a26b8c15512064f0490c8f431e821adca0c9135218235c47565029887a40a29d4d6351b6e3cec485902d02960554a7d890308d64f043da8331065a0cd419b83331166423c9d890631d5a40242a78e7b1ae223fc92c8db32182441c999937b0cea47e42dd94192752234c467905b1cf21764a3391491f7e580c3318769258d) (ReplayFast.packedGroup 6 0xf4b125281823a2c52725ce4b25015a4e75d886c9dcb2e647874ee785023b9a6dacd871afb35f46d14ed7966259aab44d689223135de43889bf10d9468e48288b30112072c8d18035222e42546bb8ed71b6a3b941c38380ad23021ca5f91e7a7be479ab41c0892d05427e84f8b28ad1f118c9da568d988a59bab45c03d28795a260f89114ad0f3b2c8f8567d970659f2b42d17d1fad5a0e48281c323455a06843803d21c959fe251943ea76b17949da56158f6a5852b3ecc31172a3c3460e567b91021f849db89a710e5480e9018ce2acf3151c42285352b5f18ec88e554b986a46747d68c1518e23074aa58c3118fe32049dc87772b5e30f2b3bd4a1299e4a92ad7cc35233a3eb460a890518e23074aa58c31262256bc9dc56759fae2d6ab39cfd7230159c663f8c8126223b9a8e1c54710ae3f22763c4711d8d3b7e60f8c309dcf1ddc7734f459d763d1295bd1812bc94afe622966f18c958e634e95c4a93f10c42da517fa5be52da861c49d278957e66388b71260a2e64787940316da2e0c8cf8c35172a31247869669183a46947cfcc312771427684e89009b77332c965cc7529394a3e5ca8f0c9b4b09c46c38da4aae310fca8388fea01b06bc1335003920a00ec1069094aa1f5564439535d98ee42848d691cf299e3b8c8dd50f7a1ee24126c0c1af22694ede3f093b6acc71f844cf88cf25a93bae48281bf234600d4b08c287223143de87c892d21ed4b5643f93f11f3a233441c4deb91fe153ca8386750b7637ac96a54b7a61652da96ac8731cb623fc33a849d046221b43c488df11c24d9496a8e2d23e239e44848e412c214b562a788ff107220dc46988cd0d6e099c9bb8faf1f294a968da9435254a462294fc8cf253d480e194832b1ced59963f0903cac2b3cd4b0a50ab884242b2a38c7ef207a2422a8acc6718ea5454a388c84ab5305d48834d6f8a9a52e26bac7eb25e536b68a5914929ee36b2b05c69d1102582a9a8c909118e49928aac53122a941f683e8e729e5708c414e808305213dce8eb8f7321b602dc7954f5d8f461e72766c8c51182245aaf8c9090d3a22044638ffc9b07360c48452fd8c7a4bf2b05c535101d52f68e391c8aa4b1a44a105493810653e4a4988fe9b7319d48fc4e3b9c7e38ec7e950918cbe438a9e8c7131cb9391e7238e3b106d58362f185e51ce941d648188c720e94c365bc864116f5366e0ad8d9b02b93cee79d849d11fd547647f87cd08fa436286fcc3d248e30fa7a1c41f09fe456a994c6a7265158ae2a38838a37f4b0c8df50fd8a9243f285ccecf1cf210c485c4f1d84623c726dec69d20613cee79d89011b7a19744814dbd9b7a4f0479d8901120658ac399873128863d0ab15d62b1e76242c6de89012782240c23590a5065a0cc4ab5863d21be1e9c19a8337066622cc9b0951d10d651ec47f551daa3a217c43392bd261a11ac48086ab26525834a9a8f4327a2506430190911c894c369868e78aa3b51ec47f562b91663cec480856f2a3223fa986c41f261a136a916c8e30cde19326decf3b120236f432e89029b7b3cec48089031b7a371ca218ea29b7b240c79d890108d60ccc198948523ae519c29887a71216437c48483b3226639146de856f245a58ac1968335066e22cc2a7951d0a9e52148eb890b0462453c4698db92a8a4b82a8ec79510be5474a928e791b72384430f94bc9b7311ac8998e451cf24a6497c8e110c5e5904a6ed08b2899437e86f89029b7b240c235922d0f4e242c79d890106620cb419a833706660dcc6e3948523ae519ca0c85370a6236f448483b3075e53746dc87330e623a8cb05908d1d6210e447f4db988d6391480888fea9bb136cb208425084e51340bd94dca45b3cec48088e30cde48b42f08902aa4f08c4a93562b9216051479d89012c561974481562bac5624246dc8f3b12020ccc198915f0ade1e9c48588b3290a5044afe95f123ae549c481885f08d65474766913328ce391473c95251c22188431294bd89b616242dd562b9e762404b15865d120558ae79d890106620ccca4291d72c5536e66dc83330662457c3d3890b1e7624041968335066e3d949eb890324aa52f414393c511fd437e463952a9b733cec48088e30cde48b42f08902ac57240c235952b8a6e519aa8ec9010b8a107c80c4f3b9e762424a8e87330e6254ac253950caa5754aca8e87310e663cec48489032c5636e447f551d9e762424a8e84a3094e47bca86d4c312055476a9587a7278a23fa91ec49d11fd35c64cf8d70ac570cdc19988ff06620cb4b15886710be238446f87c91212240c463846b066a22cc91e90552bd24d84a8e88ff0f921cd49e085e3229e3a8c469843925865432a8ed20122924044297940b08723a8a6dcc331065a0cd419988b3211e153c33a9647ac8e530aacece3f2b394986482804329b94d8e58a9362a78b1f243cc51bf9ae24da2b03cdef09a954aea958f3b1212240c25184a723de530aa95c90b046254ac79d89092c0e0ccc48591bf1206231c23593c506620cb419a8337116649849b58db92ae654746dc9607237e54ac79d89090666242c48188c708d64f14198832d066a0cdc86f94f71eba05740a5916f26a200d493a90c1281a441c21f94191dba35d405f8ee51dad4d4648287b511024b3c9a890591ade56a286fc33306620cd48b796070666240c79d890908d6)) (q (ReplayFast.packedGroup 6 0x40449068fc7252a00d4ace56539206237c470879110ba5aecb47890b04621e249de80d708d61ed4ae188d32ca6242c11895c311a6240cb4787910f6a4dec3c4846b010e0224a529555290a57fc34b869123ae4f9482085e31cea4d3c20d8de52a06135ca848e790a0620e44258e671c61410648192992a464524a7b8e1702c639d48458de524664102b29d27b02ba422ca7b9365269e584c26896530a8e20e442896a2accf5acc43989092ab221ecb3393c12cc6052c0a693c104620a3c04494bf294a567474091350d6e4862b31d4ab268a0444992842909ae140cb319376accf240406b890308d6599c48582312b86234c3da937b08d60a3c04380892c8252947b995552bfe4f9434b86df216e39e426b854726ee399c41c54aba782240cb4787b526f611ac9a784d1248a52ac94a957b2b3952ae9068d75295639d2a99d53312054c9648080d702a64c92b29d0112ca64e542a68e74ad7f51ec47f56b9921608c4ae15667a4f6057408894f72cce584ca0d93771182519ab5bd6af218622ccb5b88fe9bd337d46f485b4ad7711ac3da89090d3a231ca6b90e7107e3fe4b0984d70cb2108485b9350ad6f546424e89030f6a4dec2c0947b277a237c470878910ca242c11896b707923a7448493512d6a5aeca6b56b7921608c42bc93f5093a1ed49bd846b0a9e5a3c33a8ebb2d4e3a0434893952a3e0ad494c86b7266e5adc9e096b8ad6f153c4858231093a570caaa88d305b2560c41c94bf1cf2212c0ae885129ee5adab5ec1452bf95aee7038f94ad7318dc31a8faf11a6099ab5bd3772c254cde3da937b08d624249a888c7266e47e2b5ac90926a23844a6b56b391025ac63f08872a0cb33846718fbb06560ca48325663a58e23046d65417910256ea8e4c9012d0237069159051118e2422828d22b221250647fe5081a89a3cfc03f8eaca1875abc3d190c311fd392e3558e4b1075420e3558e5d1c92390c3aa53d18d564f42ad2ca831606240447f8a9527b65802734c8430d5620ea8c7d37d1cf1482690490349d3b242c0a283df2b85396601a9094a643376c6ea8dd927d546ee8dd966f26424282ad4c1232b515a0e9718cd89e570ad40df8f2aad5f5abc48186510bc212a42be922cad3f05349ef56a1a58e1f0482a4da58d6e3692b57c901120a5abc1ad890b2d420f7cb4f88b311fe546406b96831cb22a0ab41c9012d425abc459969f11fe5464b418c29120611ac7d98e9d199230545c68b031e0646ccb368b4f16ba3b24a96966b16b2426c5cc8f0f28064f6c54a890b07be08c48c791971d86466c853890518e258047858b83172a3c3460e906f186e59a48ce91a51cd21fbc3f587ed1fb6504481f8e7b08723ac45b2841323025694841966f210231ac8e38c77235a473c8d887c911fe1fb43f5903f121608c41ef87ef2ca2035c6878cd518e222cc677940b0df213f435b8fbb20a246d475691892b864dcca658ce71b820ebc66c948d286a4724a0b4e59810600f497481112879505ea8a8e969cd3240c48088ff2d425abc459969f2a325a0c06b890b10e61f24a3d8e69282e23849e0814520aa23fc24e87c90a9e10f4a4186750c6a502c72c88cd26ed5a0e06b890b07be08c448281ff03f60df41b4968321ee570c9b983bd2a153a7648088b32d3e23fca8c80d72d5e242cb508231120a240c3f08d6f1aee21cc8a094170fe239d40a6814b1cf652947398e9d20a15abe481846b2d3e24243f08d6f2d4222cc47f8fb31aee21cc8a0903f1cea10e475884132d5e1f8427e85030a02598ab57c78928155ab661e8717187d5aaea5295fe9f6b05147da559d829a052c75694a52b393baea7b9466ac57128c7ed56a19c5623faa86c4a3094e54326b7c5e31add4446887896722215a7e485969f12025a84b1588ff27824d7c2c08eeb0f925a9ab41c90506b6053410196831d5a5aa6a5290509dd724140a5814d27be08c41ad8eeb1d5a52946c055a596062404ad2908121064604a4a9600a68f30f461f9497268d5a9e75d92618d624f82715c7a7218558ae47f87a72185567678b8d80ad43240cb5088feab4b3054ad28904a2a33a0475b56a58866502ab50c9092d1e47bc75d569f8b025a7c43296a1282e240c47f846b1f6624248f78ebaa82f30545818f032366463cb368b4f16ba465c5c68ec32336240448583e32d322a0c780952d2cd62d6484d8b991e1e500c48195fd28ca2e547868c1d186e46748379669234a2d94853890518e223fc54a93db2c024604841908120fe505cb378c6b18ee46b48e7890b07c608c4ae188d3077a3704482835b2d3211ac6878c1519aa22cc677878311be23843c896a5121608c4ae188d306b611ac463915105e656e47fc84fd09fe20e441d85471cf21a6cace5151918e242c11895c311a60d6c23594852bfe0c048a8962b1c555a9666491b12d4a366c0ae94f702de134426a920f24c252346f781bf1f7630a48da91c723124724673951519b23a5ca1a56a5920a0d6c235890b010e02241478287294a4464aff8f732bc6391489984d72022151c41c8e672d47212c9bb56a191fe1e9c8615607ac0e1342b4fd47b11fd508e42b9422acc7598c9d4564188d6140432c9640a4c31e9c9308f54ad3b24040b69624ad374024844569981064222b4bcc312d195a563d18794aaeb1524aba4f9f985242647cf56259202) (ReplayFast.packedGroup 6 0x3e543ae84792a5256ea89ec7590eb655ba7fcc905266e388414b8901207e56ec23c8e29037e43dc3d387c5041e1e747ca88e111be40447fc87610d5a1a6c89e4e298d6a38a27c3c8b3266e1f84b2188c71c4211ac48289011f0e1ea414b95291f26523c3ae87570eb21d6c27f956f1f2a152c81f4f8788d63e1ca4787e11d7656ec2a594b8ab773aec459903f1cea10dcadd8ef32ab25a2435a96589b87234423e86750a9e4f0a98fd31f1d2d5ad6413882327854bee36a92faad23240417a82f9218743fc4949100ac8f53dc91556bba10e4a32a96d52d2cd559be623966ea66f4cdc48196bb0bc219443379636a66f15f4b5d5653a8324522795c3df1e5545de0709176ac4f24040b680dd2c4d48b62be922ca7fb429c5c155df9b7e2452b5dd6bb121536d66da8270a3932a5c77b5581a7be49d2830c7c9269555d633a9574a10709c49cd90571ed138ae21890d4a21f3e1462f5033a0661e0480056bbad76443c715831507be08c4a084e2b9c5623fa9f1c6970ee25702887d10f27c60f7cb5d8313062a0f144818901116623fc841910f27c60f7c11896bb062a0f144598379271219d482d9153229e091483050839aea420c1b3837701ae5604041816d2d324ba492894e92782052c0a6811123f21e8c3e491c91212444c99295df00620ac49fe8faf2ca556061e2958111fe240c9db87e124ba3e143c89336ab0323fc481846b1f6635d4ac051c991021a743f091c8a107546475d84632769443e481846b120a4f8c1ef82312d760c4c18a8901221e240c47f890527c65aec18a88b3210608c418a83c511660de49c4854f22a60914b2350839206231c23588ff1f660f7c11883c50f4e12743e4947b229e420c86188e111be4f040a5905526d65a448a596b526d1443e484911329d60d6c8eb83ab075e443ca0c80b728ce5a44a7b8dc306ce0ddc06b930922ae5a7c6d44dc391fe0f7c4599519087a160479f815d1b86468c7564dbb87be08c41e2914f02960534b4893df24ea45ba9f1ce2b11fd444e8898908ab0336dc75d8fdb1cea21cc2f19580acff372cb3f542798e2509c9f18c89188a533cb37943518ca36ec9e94eeba20e506c7755113a22624f488650c3ad4e5462b23c6752d1e231c9b786952c8d5606aad95592b015aee48596bb11c6430c11896492c565aecaf587ef28215abe234877727c946ee8eb83b31ffd5926b5d88e32c913c368d08fad16ca2dc48538b851992242466a8c7116b251945cd8f0f280630d4624966918d231dc8d694a12bf22e546708ce31e1a215c1958c1d284e30c46448c45299e46eab24c8ff2c92240cb57962b2d7e430c11888b32d7651f42f0967b1212240433891d523f237ac3f787eb1fb65944a9c8ea51cf6035c0b68871010642bcaac8e7b23f208c448082b506fa0da449791e92d6e059c088817b287a43fca9f9087016e073c7588e73085a446cb5e8e892c3542be21c9279215e3974b308821246537aeb5d88b30afa21b2b24c90311665aecaf588ff0fd6153c8ea96491fb558ae86183df1215475623b91d4a3d34a5479587a323d256746c1c909118e360ab29cf8f2af15aeeb5796bb2ca636dcb155653ad5e430cb5d8d750f22128ca3656bbad76240cb57846b11fe3ecc9fa8fdaad77240c48096bf02da430c04196af11665aecb2993c12d3249ec8ab85812116505c48495fd1bd5594e48096af21865afcb5d96532a02242ab29d6530cea23fab29c8ff120622ccb57846b1f66594c48196af21865afc48096bb23f254140b6808322ae4ba499290871202240cb5790c32d7e5aec485823102da020c8ab814d23f2541497493250062529401e934508d61ed426d8de50a06140427f960911c2237c8a9953311a621ec7e396bc9bd74f042a789a92d6e4b8431794b708e223faa80c16d01063f042c0941712120514afe55058f6a54142109350a68b23fc33a90c31bca4d146e98dd50f124da29a2c9032d5e430cb5f87b511662404b5d890b099a47e4a828de5099208c49a2816d01060ad4a80969922ae16046f553459aea240c8fc846b1f66132448587b5120205b404188b3275e1e248ab9345281648340a69325087248cc0188e7511a6529482d8e16aca74fd4b295501a52a1e24ace940b087e4e92a82c90926a2220434e870b0ddd3796a3d88fea9571a5c382912cad770f7c48555ed8a2654cab04d1d707665822b5fd6bf116657b432584a50c921284b5d55ed92065afc328846b2d5e1ed4268841b2bda3f6c7d988feabdb57b4b5f56bb9fb621b270bc90308d6420c48192992a4645242958e171cf25aeca8c56539aea10f47a256bda3f248cc73c5667930e3a9a99bc90911024cdab5dd1f92d6b422c9a253378f6a4dec23593372d6a39bcb0986632d755ade46996b8a77b4264afc56bf92065abcb5f88ff2d1e4fd47ed56bf91fe5afc48590c30f221e2447088df277a2404b5b80d7120611acb5787b51166599c485879111c2237c9de890310ba5aecb5e890311be23843c8885d2d76242c3c493bd08d61ed448088b32ca652ac0a5814d2782240cb478231051e0224a5f94a52b3a3a0489a86b71cba1be46f2965b2a0a234c82d9500a95752ac9e0937b0462240406b94f7268a53a40889365245610a426b95ff0a8e48cc7c788d3119a3ebc26f9377109620dc35b8267056a591479b55ff8852))) (q (q (ReplayFast.packedGroup 6 0x335406b8cc90a9e4f84a418675087a1aac9be92270b7e591c73c85cb1c5a57e4aa58c3d18be491c3a38743119a3a42850cfdb244623fa974c901221a035c0b6811d022e4ba404d922aa61f359c98755c9936e5722a4bcc1d120630a45c6890126262c0c7848ed71e0646cc5af8b71260a3b94a7f8b4f16b2429c8c69197233257e461e8c3f0e26525cad291809ccf076c733530f9aca35a4987535d989259a2762d5e5214e240a8c1d1831d8a59bc9ae5515920a304c76c96c327b2545463b90a1235a473c66594a1299e50d49e94f879e763e1ab27d099182952a6a54890aad9b5b3439987311d7553ae48583c51206240406b890905960d6cae194eb2c9e36ec9e08ead022a00d42359564ada34a64b3bc4692291591e48090651f76049401d9647241d525e6148c3120de30dc8ce966918e23e7c60a954b292e317c9ec8fbd18ee469c8e796769d9710cc765940aad9f020c97456cd9e764cdc8868f8706f21f0c35a85ad0df143966fb940aad175a2c4805565a456506cab253bd98522d944828c1327795346a6890e4ad97189c9d451c9a39245f2acec14b029a3d1cace56c98e663a8c7ed90fca5bf153c96f92738c5a49cc31a510da21a22c4a8c88fead8f073c6c0510da21a15fc2bc8ea2ad8b1bc489756c398524264a5e52739c0a49cab60c9050f6a106c7b85471ab8651c48a75395829a052c75693df2269396648281c31cb159269ab8feaaa1f36dc75156038ee2580aab6cebb2ada3f6ca879648aaf72d64a3256418d5620f2943c66f0afa58da9a1c1cf2685443679d910ca21f242c1658c7918ca0f148875277a4ee4a1a939c839267649cc73c52b796ca4ada969d2d328fd3c4623886369edf3dbc78856378ca258da733c1d91ccd48663d395dead5f240c31d85e30a5645229f1d3e32d5e39e2b27d1d72c9d598e6f3912c9c6353eca7b96129ccf3ab4b4c4fd18f9a3f42a84c091224158b6853962ca08310f48004fd38d6e1d641385287a50e4ad297ad2f5282a3f4a999cdd32665591679a920d08663cda74bcc851d2d57fe447883f21cd385ea8a8e96ac2f585c73a51d39e76474a977c81d0b6952dea7f8c34a4ef150c31d9276a68b153c96f9345119a52da83ed00720f94ad679a92b5086a4bba777c66f0af610dc7775609931618da8ffd1ff23fa39d2709ce131c0e18bc31b88d31bcb4f0481053458a9e4b7c2dd95391cf13f965548fe5154d54167d7826eaa0337e42dc545fa9f2517a72ece7523fe586e2978ffcabbf12749e2545fa8be1e6296dc6b725b54d769ec951526b936c66d895de9d13503473b5321847e09041364f538a6a3d4a77ac54f26753c1e7838ef49ae335c499051e9a6d64da2a94c8ff0f8a54a293bc637131649da857d465251d54e62e585cd122d37ae18c8315229d4a0e4b490daacf73bdc8be51d3a3a659ec99b87912505562661a950d989259b28eac23123a94f5606b93d4a3a74cdc3d391d32a1a56228eac3c5229d525eb46966f292e471c9f795e4a67f23fc21e8675267d59ee99b87a70f86474ca86879ca56f240c5a790a7256d52a619994a8a8fb304c76c56bf866652a2796d06519cd58ae63c8c889db341fc84c968ca34b1a448dd55c18f4657044c29138a95352a499b509fa13e2c9a77dd46f1e7d59fe593934916514d0e11d9342a0cf419c481531d920e0aa498e552f9ac6357ca974ec79d8e23fa8b2c14b1abe4592a8fcdcf2a3d37166e2967ea447126491154519aba356ca285199a3323bea761cec31df5466e8cc919a9dff3b0c8cd4f6f9ede3bfa783cf6f1e0d59a6b3491a4a7b359a4635566dacd231a2755ceab2cd946ce8d9966c9e1f2e6c787566b966659aaadec1bf2b795aaeb55890aac2b58544824fd98f5a3f626d6d0731b595006a00890a9dfb3bf448556afad5e241a9f1d3e3120d4a7e33b929ea2831f8c8a0544fa89e2412ac3d587120145a66e29168a977375ca5d568f8e665a3a6b7c7e51add55ce2f195729f67117c7d9525da4ba241a89fd13f12113b76a0c8edcaa2b54549ec4d7f9b0a35fc76c56499fb65922886d3371f0e0c54485910d2c56240c48588ff1b8605141188f2cac57388447f510da21a4cdab24ce75298644442f194192ab544361ef8e2111fd49fe7ed927ea223444448451a38e421c7c9635279885e49e2b1dd63b19c53b4e2a68ed2a407480c6704da9909a338ab4fc66f26131784326533391fe375499956599212220434e8ffcad131e8c3e28798a97315342f186309f27529486d55bb8f864a8ab08c28f2c2154a647f847d11a24d9486c937f23e235cc41d85470d5a404289ec4a3094e39d270dc3b32909516e3e1945a9ff31f147ae54e78e1610d43814da18fc224241d98f15299549fea928e749c331ed44428e189faf3f5c78554a98f8652a270cc66329613e1e7c393371c32240c3f5927f1fb63aecadb4e198a9e3b4aa47c7c5270a1e627c3cf8712053fde3f089089c53141c7ce4f879f0e23fa81fc1bd1b013e1e48593371c4208c41ef8dc307923a74a0881452042242499b8dc3079238841ef823108d6231c7c3903f056a38a281fc8b3266e1f84b218901207e1f8499b8e21120a09141258ff7291e0a5c73f8e1927be3c6c1489011093a1f14a5f8f951b423ebca73548fa91e3fe281fd36d20221f1481f8e1b227a581281fd48f207e) (ReplayFast.packedGroup 6 0x469a849c3410416424a99bcf1b1cf155b699885bea4db49b44825547918e551a83ac46b20e93e0648491f121e257a47c0500fa792403c87c55479212224caa34f718f6a10947b850a181de0f9419e552f816a0304a9754278f923a7aa32c0f328c94b5e48282050e1a4b5c48251ad921214cc42290f2a78f4f1c73a51d3878224526b7c0ab22095a1e41f88412d0d3fae1e090caad931e8c3cc55b7869e423aadacf09217a3b5a6d4cda919c151960758e72a9d70ad41484deb97063c3a8f3d1e71ce54ef63f7886cad9b20ec4cf8836ab13500cac44dbb8fc235c2886c42109fe134a9f0c8b327c2240c2f09286a9534ddc86c53e192164f841f183df295226e47b088fea7c34f84886836f121636ec3958d0f0e661cc4b6693bd1b7644349f0836f0e6a5b346f594eb192137ae88693e106de240c4858dbb0e6a1cac1e28315229a475c6f593c106f22e348538b6516063c0c8d98b4f16ba2dc45c28ee512024c4c7648f091dae2d64a32928f29fe46348ca9199185230d48ce8b6d2d9a035cada93e11b7644341b7890b0e6a37ac9e0831312025b34b59890906b64444a0c95b72d9156d660a8c1d2b6a30c4b348feb0fc235bc6bb88731d461e1446f88e12ab221e4235936b022e10ec6d686fb0c7a474a7f5c735078a0c548a691d71bd64f041898c711a1e240c886836f19de24044848cc91f9e0d6c62f8feb222259b4a0c8c77235a5284a13863b08d645229dec905277a32443c690a110d94ef65c68903214e2d945818f0323662d3c5ae8b71170a3b9448093131d923c2476b8b59231a46548cc837906de2414b598cc90626338467793bd2b6e55b2a75c78d1aee53aa8e9d047258d36ee88693e106f22d945a7890126262c0c7648f091dae2d645b68b8d1206429c78191b316ba2dc45c28ee528ca4a3ca7f8c29186a36ec60995b5120a426460e8c312d1a4f643d1836f1216474c48482cb1eea4cdc3e190a32d9a035c18988d10d6a4a8c6ba91130df237b482c91d707663edc2a38d0f221e32246f196bf28aa11ac9f292fb2d5e1d8c9d1927f11c24d349a74de3a66e428c48190a716ca2c0c78191b3169e2d745b88b851dca240488693131e123b5c5ac9465251e53fc8c69195233230a461a919d16da56d4b349099183a30c4b4693d92352242c8e98cc923621f0c6778c912ac2533c6f19435236e46246738cd92ada16c46ff9276ad7f05b4b4c8083278250726ddc901221a4f841b7890b23a624241658379266e1f0c06b86b50df210fc6dd910d06de4cdc71088fea7c3242c9f083df2d7e26e41f18f6111fd4f869f089090fc2240cb668d6f1f0e24048868ea3292e0dd481e88731aee55643c58e152b4d525e7c38d0f12065b349f089090e561f847fa8cc7171a2404886931316063b247848ed7169e2d64a32928f19aa2d94a4b93e112123e1c48196cd1ade3a8c398938711fe1f2421c940b098e3ac2a4bcf3b19de40f46bb8c150f1a3244a4b53e1a21a4f841be836912064ba42358a831f0e1cac6388d0f13723cec677890b0e6a2e34480931316063b247848ed716ca3c0c8d98b5f16e24c147728b4f16b2519494794ff214e46348cb919901ae07ec0ff9489233e56747c387331e765b3447f92231fb656943c6886cab4b2e349748901221a5b3448589031f0e3cec9f095a5256e23fc24e89b926f65acc664931316063b247848ed716ca3c0c8d98b5f16e24c148c691971dca46645a78b5928ca4a3ca7f9489233e1cac6388d0f19de3354648906f2d6611ac4dc873301ae0d6c47f849d24463d847518fdb11be23842f1955b10e65064295887b2b7244448089377119a412a837cc13183a41bc61b966920fe4ee433a8ec71f7556764828c1521ee0d6c60e95a71cb241bcaf1959d2cd24dccae183bd2a16324447f8a952b4a4f6c7aa92b729ee41fc0b1928123054f8648192e908d63e1c3998f3b12161cd4480910d1d925b3406b93e10e663b247868c910f1a42844364f0d971a24049898b031e123b5c5b28f0323662d7c5b893051dca240c5a78b5928ca4a3ca7f918d232e46646148c35233a426462496692d663324541872b18e2343c67790a719aa3c344dc873312063e7c24e92230f924dec7518fdb0bc6556c439852b0dc6540c9064f9f971a24049898b031e123b5c5b28f0323662d7c5b893051dca240c5a78b5928ca4a3ca7f918d232e46646148c35233a4264624966915061ccc54b8f9f183e4adcb0095b72a1e2aa45538fdb0bc6146c28a886d2ab61e14295920c9f3f24041ad909918925acc6648c29120611ac3958c711a1e26e43998cef19aa035c6188f9f2d1a338467193d90656215442b8c77235a528408b95b72a1e509c7ed85e318be21b4aad88730e8e1e2c3c294190db636b4adc928b1eb53c3660993bd183a3c346708ce32a2a317c42b885310aa4adc3a390712c02543c54b85e3093a1f24a41929f20cd4f86482835b27c21e1c3c7878d1fde21b47ed8e7b11fe10e437c8eb11de6502c35b961109864e547b9927b28ce0444a0d53e1920611ac4dc8cef192223fc24e87c91ec2237c47093e1118e35bc3f08ea310e610e475887fd28ce130ca0553e18f92240c82a849d171a24049898b031e123b5c5b28f0323662d7c5b893051dca2d3c5ac9465251e53fc8c69197233230a460a890508d61cac68789b9214e)) (q (ReplayFast.packedGroup 6 0x1a64ae251eb835e47aaba2d41922053b460cc8ed0a6bf1ccc9af50e79086439aba1cf1d1215439e4229368adfb10ccb7e5629a3ae436aa8ad5152ab258a44825429a27e50a4873955922055d06aac834f10e55cb6b968900a23337b43805629ac524462b9fc90b078e3e92b82d7051ce95cf634c8e78a2335564a8a9118ae77227443c8872ae73439c4cc90f2ae6f1e5c4dd8794a8b7515ca2d5271a4e223fab21c8a72c855cd62a295129b1724041ad8d8b12015cce4838f3d2865362e6c591df1e7a00ec9154f498f6a3d229e7c8930a6e4f3a70dce1b12153cbe1d98f2ea7630d1c9d851d9920a0aa401e91d89ef70d1c1ba833c9f071ac47c18f7aae630484915572f868e3cec19e572d884a43a2adcd5b91c6a2412b95c41b29c150162359404ae53241c1d99228a0cf241c0349066ae4f39dc8ed803728795c964d690aca19b40048668df71cf14ee69dc9106ae47138c79b500ba016211cae257218ede39e2b8fd4a51ce63c5c6c0c19b1b013cbe1e28f2e9f4f0f147d3571d81ce073493a4e058c6a381431656858c6e5a143174f719ee22412895d2590cba11ac4c6912aa9bb24042129354a8d324243f094689e4710c42e28f22ac3f2404b0f92acadaf1c942ea96d6a56f4adca6e93c2ae374f040a2924cab5f14c4ad755258fd65492b30c0950122450a764d1b31d9241da7ead1f924663f54b3054818c9e5204916571980fe00cc8935717ae2e423475f57178fd621d2b8ad08d1fb621cab89c56f114e21cab88c8a510e555ee0a28903169e55ea749c1711d255c3e4528e68a55b24042b79331255956663e49598ae1b422c337815eae17234c2a793c2ac7f052cb1f57098f565c1e3cf92c6ae0b515ca105703a532240a7d1c90b1d5a3e8ab80d1d722995bfe1a78f2526c1423e85f908eadfb1c2c79b56fb90864a62b7cc1210172042a976c70b25d9534648287a329a1481e48485371106481a966c88325995bdea3790889fef556475f8877068e3fdab7ac8a510d94a0e485928320415bce2b78d84ade3025c04c9142addf234c1e2854d1f915bb6aa8963aaadf234c1e2956eadd710fc9c886f8abc7578c48251d3877a474ab00c90101720484861536181b64d829b1cf0126c54f369e6960112015ba64808035281957be48281c12bdd3b86a7b865102b93aae7558b2723663c0c5818b01128e2ca28f3c907044e1cea807c1c1201d4b564df92d4ac5b58b44814ed19da2479a72ece5d12113bc67788ee0a24f3574893550b9de2542a7fcc72b1ff1582e463960aac8f373cb2356e785a21fbc4538fb0a4ff1f8c93f55e79156579aa10c7e328415356a6a8904a70f038c9c350938382424aa97cd5b2a5d56de0e095b6abff57fc48452d1a5a224228ead1d512154a1e2f09286a8bf020ca2f55258e5a54927d2c90b1f4a453a88dc237029a01f488d532382ee4c8ab04d6090c69418e11a9062a577075495d534385be4d0a8b2cd5b22c9547e6e4951eab6b56d4a9651e3920a0a5c8f156e5828a3892b71cd691aca503ab70c56f208948be44c922e9c6b1354a7b8e34adbf476c861565d914a5972ae0d5c1120d5b767ab8fe71e6d5b6e9229264a207440c48056d9a782475c86d505b91a6416aa3ed47d120935e61a38d78a2c343c48b08838adaf228474755f9abf2241ab42d3c111a6453a9b1d3632d095b569bf8e789f03220c7c055938326564ab69c5f90bea584ab23c901211a2224b2353d3a482450aaa5c8ff202239e423990d0abf306648a156478a5a4f3a6f1c2c907ca074c6f15289920a3cd48559288a8370d3ca1d4f73884a199c2695395914a1f84a984fef8f923a7a75fcebf10e1419e13d9124aa2b220c4408901007a24127adc901069e5a2a6bed59f1afa448aaeec905068e5772945c90b04623a72906d2c70bc247da7cfc8a52a614d4e44b9352a2b7456c26c84d31d324d048a14f0d91024092b42cb1512022c0485e96849b0b1f846c254218d2650828c1c7ad26f54a0635b86b504d5542e770928eaad324240d29568a773477c98e55a1ab422422825c0671ce541bea0c853721fd4ade33893c2ab4b241434e890511021b92991c2ad26453d361f18f4d1d7f2704437502d92020d24816559d833256726c7cd8f0e3e3afa8d1c9032296468ca91559d9e8e3602831c2e320c54ba6a7b816d09a14e1e2c08d85914e21ca77dd00924f6053477d4d899b1236141364fe982da3fa2ad3ce731e8e449a81ec5e321f9449e9fd94c6a867241ca199126a60b2d645b993049df705b477d552b92061974a95549788d61e9c26a4f878f861ad437c56239d52588a90bce75270a485a93bc8ff0cea127421e947e9fdb3fb444490fe9b0f06dc6c35639ac7224229fed41929ee421c2c790c09dc33c0483b8b1d1dae2d6c77093fd120556a6ad489009bff1094449859ca31323fc8f8968708664332a6ac70b29a958b68bd962cac7758ec67050c3a1862402b61cc132d85484e4838733242549fe35891fca81f503c85e8900a7473cf4a1552fb84da415c37c55d592023cf48ef95d4a6470d6499156bf869e4eca6f1c3492765551eaa389089b1f4b1c3908ebea61312d4984512b8f6a109426752a788c24a9a80cc4252031444605c9110aacf559c8954d979b2e363c08f53098ce24c22887d595205d48c69189166ad8f08bcb6350a39f5a) (q (ReplayFast.packedGroup 6 0x4256482820703424252bebd3291ce942860e9837521415f56a7b864f02b945f67a48e74aa9b0f24118826ca517242c1e4928aacd703dc7e655f3828a57ca9d5d67527563c22a82c3dd05a20cf2938c9090a6e230c44890dc9d67506429b890907663acab96c90111265cb286ad0d524e25412af1c4292bc53c067808ed72cd655348be4d6fa3b635bc73b57d39206429cad95745a9ee5d12be8d1d720415f3e1df83c327915f3676b8ec11ded5f2e3df879f0f395f26b398ec123015f1e7ad8d9128495f1685b9330a9bb1974a6e57c38d3a1e8c89752b58f864ad2a9ac4a32a6954ae481846b118e54aabe0c905084a1eb48564deb96da37aa77bcef71dae59acaa6967aaf3f5eec58e966b2f422c0cb3d55c9920e1a7446395c924b946468c8979e9d873c2cb1691972ed23b0a855c63d21555d7e8ea975e9d375eec74d566d989659b29eccc4b27b159a66259668a33b31249ec54ffa9fe4672bdfd4ff186d500ea01919ca45b500c61b4eab9d562d72adaceab16bd4636755918ca36746cc5ae562da3662d7a785d1b323194f369e68f0aa3034f348c04f09a79a2d6a780cf011e1141de78090769def3bdc784500fa01e2412a96cdd72a593b466b08ed0ae4f035cb9354818bc25202acecd612b395bae02496eaae3f3d1cb8f4ef19de258b2733c95d1ccd41d683a89029e671aac79951318f6644c26decdbd120d5e8e24e97a2ad632294b584f1d9e3a242a7a4cf49120936060de8d809e5f088c797563f85b258fab2ec7e12cb95c660e19718ae170f24b85516d81aa45b2bced79d1209591e8458faf21a93d2e7a5890aab0b0a9cac24dcb9b96591a849d093120954be074952ea8431cdca10552da66214c42ce4ec99156520abcfd1972f3d5e9e0b697a69d873b94761579faf3e3b0abdec9032f7a3bfc5c6919b1d922c0c78191b30bc22d3c5ae93052a5a3bdc54b95b5093648b2bdecec916063c0c8d9918d232e2d3c5ae4ec99d9246345a78b5d232e3bfc5c6890311c612a4327856b2d3d5eee77b9076a2d310e48b4536185b64d82bb4cb65214e5da2b7cc35b2df147ae11091eaaa2710c4a895667acce3f52762c8a5276d45b6063916ca2f745ec76256c3ad862412898c7070a2644c2868cf57122e227c38052218692488419e553389d613a437c542f920e09dca175553aaa654caba1c7ef2e8538be32d91449ce339c47ce4dbd918e36f2711ce231c5e18da9d1c90704464e8a744c901033e0d3c74450e9a10e00f487457719212231cbb855d3aba6242a88cd1190df157e62129214a38f49f497a51e5921608c41ed914ca90f521c48554b5921608c4a5a4d5f9ac6356c6af890b200e4792b37d68d2cde58648e354c5855e05dca625591ab2257e26f3d3791bce4342bdcc8ff095e11dc96957b79ce600d4ad350458fc24112bdac83f1d1d5ece3e48798a48f491c7ab943a9ef707040778f7aa5df20549775379a6f2135aa02c5010cb25012bd8cc7f0eda3202826c9030cba4132bd7c39b072e50cabd6d341052e58babd4c9072f523ceaadad5b5160619744815127a01239cc85f8031224d5eae2a785beab6b56d454a8ef6a9c3538448257a9a4823ffabd1c6752f455e9e0718fc0a44f19d491357a59d5a0f748b957a3887a1f2491357a1962a42f4bc0579fa60a3b92bcec8810d261b927a5d02112d63d2abcdc1c92bbd5e668eb9484a6c74d8c8c0579791a640827f5c37d1fd55e562e985baa21b24243da869d241e443493e8e78af27358c6ae890b05be3c62bc8cddb1bae4d22ae8c6b32ba156160b783d506be56128cfc90b21b61fbc16896f4a33b46748cf961918695026a0488feac6f2a5477b952d2af623fc3399636af1f2d3c9824d6d920e06546b6578d8f921ac437c578b91a65c2c939978988ee3f6a806ce731e2e4032a8cc8ad2a3145f6780917ca95752ac4825335a66a2412855c9050c764164855578785ee0bec86156378afa4f04b1b8902af0b1efc9635783aece241a99acf35215742ac99a4d69920e3a8c92e4d6d9ada35a49d18906a51f242434c88432e715c9609485bea9ab535438584212e4955ee5c6957b251d38f683088ab1c7a520abc0cb1d1dad3c3eabd8f0eae735ce4484577f99c23fd41758908aefb241c757942aaef711dc47f5135838e44d278ec3db1e39513e48281cd289d5de639a823122b15dde0a293d4a107420c47f57759c3e38b47e44f99a0223e62bb9c7ef2821437686e8908aee324243f193baaedf242c1ed96b89af335e448251e592160f6c8f28f1ca9c7241421294e2aedb242c1e282cb1f094ec60e093b0aed741f4677576996e22e12bb3c90b078a088c8a9501991124062bb2c4c509f554564409514aabb150caae569798524264b4b4fcf9216088c7e7576392160514b9f5561a9f21cacab05761920e4dc479d575f921608c48a7854f11a65d763f088a71071397648492131cb9533645594ccaeb7151445085cd0b7d4076480812500764072bacd3772b7148de482807d20123c940cc9236aeaf1e9c23584daaaff242c8ea974b078a241c8a787a72afe1e62baad3772815568e45395a2aea748143cb5751a3e25b32738ce710a0e5a1a6c4c9071e7a39dc6c49432ae9f01a47894fa79f4e242aba6c90b229e153cab7574b92160f147d25749921650444b18fa4ae8f24243f091f11cf2) (ReplayFast.packedGroup 6 0x178cb06908d0872485ac26d1873099617e45287e1272a588c1f1944cb0bb4e0495c90ecb0b7029424e85052a394f1e9c293c6b0b30a749ef8290b0af4eb49c755d78766575aa48c0e902965132a58c7a50cbe52c27a6c8891e99518ea5b8c1d29fa30c4a50968d236a473ca3151558c7645528ced19d29225862c2ad35d2fb6524684c9490b08f4614a4e9846b0a7222495651afa99e52748d79683236a6122c23d683308d3f0e6648fc2ab8f56c4aa495c6b0a340e438056dfadbe24026b7ce77008e35baae8d2412ba14ad645592b4b00b5c644838f153009613e1099120a8c342ccaa49460b0834614c20584da1663c1a8a1c9070552450a74dc039041a4452760cef71d823a6aae3d1b52a1a571a7e1cccb1f85612e8d392a5a58a52849525849a30a611e6739841b0823c1aa31d185299e518c7835845a8c242cac21cce71ede610683d90b2ab8f461496295c71edd518ea3190b2ab8f571c8594fc399922424c1c932b20f642cc7838fc3307f46e4a1a8f7519a960f66659838a36f30a48d0964f28053ea66428fa8a5c74b8c8db583ba5c6336aa1ad435236d60e6a1a8cdaa35731dc8d5519598ee322a785cf0b232946368c69194a32f3c2c8cb53d3a31a465a8c2cd0f2309461e6879186a167343c8594e4f8f26393c3ca50d79d32435aa32cd5d1ab25194452958d222d382e1d98e0a9ce73d1c7395035a06a4f4a940ced525015746ae88e749d4b3f6c7525165a2ca242aac0cd592b0154b62538ef29bb7376ca964ed19ac63b42b93d72712015be606b96f8a9ab53544825807b00e241abf3c2232fcd37fe32e8dfeb007600c48553b185924ec2749c3d71d253c1678288feacd7075cb3555358e6654d29e6cf09279947ae0de91eaac7f0374b1f57199ab25c62784cf011e1140e610e9038a03340644804ed7914a21cab99d1191c9639e26b2cd652e655b7e0d196de9d373a6c76b58378332545293ed27d241560d67d691a8afdf0d6cbf75697920a304cb4b53358f5a4cd28e4d1c92ce555462979148a7a74f4c87855a1ab4224228b6c14b22d937ae5b290a71bd55bb6b7685132aa148a648281a5289d50ce12e9432a19b22946dd90cd1e6d39ce8f597d8a46339ec21c92311ce53a4e1a283b7055a3a4aab3c9092ace48a295ec90511124af2b99d82120c95626609890518524264ac452bd920a1e8c95e5697983a5a5a8e3d24120f9406e48289092426241c34e88c70f46220480d961b238d605696398149b07360c48252099216088c7df55e99212231caf491f124114d6e6b295b1268e35ac9ad91d72e6560cea43925cb0635c64b8f582f878a4e22c16c7bf0f3e1e5ac15d1d12489473e63891ceb0530bf4177914c9adf08446b756df85e20bb4b6f56bb856a06fcabe51cfa39e586463b54fd98e246ac8d38c771f7a317c6bc5619a33a58649ec5027a04e5ec4a7e56719552146c55355d99e6a576473c4dafa61e241448093111b5e369cb3891db2c021c2c91595592d7553f6a9c94fcabab240406b816d2ba9609e47186510952608ac12cc29296e607a97dd719120e0aa4111971f2fd354bcb944f139e265fa473b5281a5024beac11c57d2d3d58ceb199050adf305b401e96f8a773241c480803d277147b648091ed245560866e88dd3268d40ae6ec8ddb268d35966b28d672055607ea86964f1af15f0ebe18904acc75a3c8f78e749bdb37b4b31581d9f5e606aaeac90704460aa401e835b22464c3caea4f0f9f8a4522bc7d62d2f1e3c3ac0dc2231e7a3b52788c63d1e214a96a678d0f25495bfe16d96feac4b0c04b12573d88d218f4ba257b5913221e4bda561dacf239e28ecc905007a0aa40d291d912b25872b26c8a52c99382e8eb90dd26b6382cb9e58198fde3e92b42c4712d09605e99c90d8a2cb36348b25815919a464abebcea32fad567eaf1922a9faf3f5cbe94fed9fda5a02901d66f18c95f3658e97ccaeff3384bbf920305d2567ac09cdd31bae490ac08d2412e713e0648487e11f01603e23b91f6b01b18f423791f6b017234cbe8559d8446358c16b959caaa721ecaa95809ad1a4f629e9d73923ae4f4ac03c1a50766567ac02d7d91b47241c1548067228535e660e966cabbb241c48281a5224657746bc959f1b4559d6b3a8fd6b0070f14165914cacdb5efcb3658018d625b32bffc89b10fa21c2b96c9010a6e5cb2b0dc909118e1ccc751901b2c355ff610a932c9bff14dc6ff55a185b25682bfdc90b078a0b6c8a657f99e4a0cf2891c907034a0ecc89157f7a7e221d2bfac45f1dd9450e48381a50766450abf9c14d029642faba2c903118e3bb4839974522915fc648287ad11024a22a0dd41b120945769ab834920493c16bcf8b15152a2a0c9ed8f0522b95546aa88fbb0a3258ea864c42321915fbe0d281eeafdb1ac488c57eb92020d24b004f87914a3e1abf4c125008e4412bf3c3bd075a454abf2d76916a24c12916cc1d2459556e134896304dd3a9673a8ea52ab55f8e3fc87ff225d45ae168916aaf07475c4639782afc3133c7019474afbf05349f9507f983e41fabeed08b0ce2056aa45c735229d424644988df11861eac8484e9591c2228c74a53aba3ae4a0a8aec8ff152a45749d54d87878a361a815d02b29155f6e9ae96192cd15e8678097a116055e7e58a979eacdb5434b369619ac3230c2becd7191ce5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241cc1398732fce088c47f8e9312121f84441984f290a453cbcc83b111a60f04a349241114e588ca26817b2a26424c2b78872a12724149e489070552424c807932d223e3abc159809f2241544e48487e1110614dc878883f240e55246e3909125424e14a89908b08ee179478797852a2d544e9d68e74b09f3a4c48488830a6e1f8448388ff30e655246e382232782052c0a6984f120e61cc74989090fc205340a58e7311a6220c482928f278223fca89958311fd544e33a854f2a265af2c27ce7325e2454c48291d725424314848953b270a490441f8841309e588cc3e807f20fa41148468477278e47c42118dcd23ee41cc3358f6d1bf648143df8798a78f18f422e9072b0fb241484888832a9261f48f88423278e373423b987aaa9319e43e58e94b0f761ec8fb4dcd9b9a2412c27c9052122220c4518813102e4efc8f88423278e11dc3188dcd8c72363c90290ac9d27241cc3988ff1c363e140a5814d306224144538e9300fe53cc6e64e93b04e241c70d814b30e60534c1888ff1f0a2414453888907820eccbf382231d2660c448288d311fe03c406b87ad0cba538c80c958326613a4e9288dcd217e3a4ca7994132992474cbbe8eaf2742421c15992411efa438404f984e9b9b19d47d893ad2f125c2aae8d3c1120e0ecc111847d04be50ac0ce8ead1cf657446e68fdaaba311f412f8dcd2ba250aa824c907209255249d09314ac4703bcb1158739b8e241cc138e2311fe2e34452987307c60f741ef8c910f924e54a9889090fd65db47c293852b5a33544698797305a4e5448489070446474498a88d307662294a9887eb19921f246778b65214e3c2c7de8c61228606948918e9904be09f45a78c7123665da47729199236e3eb48d394a130e21794b069217211a4f1c8f384392ffe3fdc39e8f371e66559c8e08e5120721c9ac38cc2930e2597c60a95cb2b8d60b648296fd11121eac90b982d1faa5c5c3358679130e37ec82a8ea70c625914412965f21a239948395873914a241c111982711fe1f24c3989090fc214dc7b189052dfa3f14a7c807f2312241c48488830fc2241494787c92dfa4a6429b88a504464f047568e81209e4f043e489052dfa229446986751fa9413e8a991d721e2604c9329149107e210422e904f211a21da8c4d485229e462495088d32116485c7ea4fc5b0e6242444187e11ec6241494788ff0f925bf494c8537304e3f14c39890911061f847b18905251e23fc3e496fd253214dc4838223278239ac9e098731212220c7b1890511fe1f24b7e8907304e229411188d31faa422c4c38fe920b139ae8a991d725424994735987d01de61e27e2d48522ae5e6495092171cd53d8ec398909110614dc3f088ff0f92241cc1388a504463d8ca7c8fc500fe53e448488830a6e1f843e48907114a088c9e08ead1d020664829890703320aa4111839320da096c89a9874a0a7454c8eb920721e220fc4228841209e4e54a498877226a423435b8dfb22324a648394fc5ae96453cbcc88d321e24b0c8c4908b1d2a4334c0b84330cbe4ea47e294669ec7241cc398909110614dc3f082231ec661cc48488830a6e1f8447f87c9114a371c48382232782052c0a6905330e6242444185370fc223fc3e488a51b8e234c1e2839330c20f14469814d02964f0448488830a6e1f8447f87c9114a237c470905530ea03bc792886b259a0e4c469814d02964f0448382a91212088c47f91f9277e53a4a7b8eed21d23a64ac890351d5a511440e96eaa59b4ea421997ed278e3cdc23b8df90c664b34a745861a72a6184c3b93a908665fb479b93851bee502a829d15323ae51a490390f124822114829822322a6475c47f87c9114a237c47090552099414e9ca98611e4a61f48f8964520a64464bf693c7283e37e46f9881d270a11dcb8190ed276a17f440c86309ec75d2c8a7979911a643c47b1982722ae4e9c0b694f7114a36ec441853711fe1f2479c80ef10d65f749588e0108e216bc95b4f39914a1f84b705189b0be03bca265817908220fcc0b9188a09f1f244528dc711be238482a9149209e3ce4823845d1c12585a823d04720a561f631e91f930f739aca74587991061f8445296b12c464234a74980eb0ef4f0448382a91212088c47f863d23f24efca7494f71dda3a64ac890351d5a2074b759450b0eb1f8445296e0b0e7241c7c288d32e45597e238863d23f24efc89d88252cbd61c63e496fd0dae1eac7ea87010cf2261c41290550c615c8e47f8e3d114a23fcb91958311fd5c8e33a854f0ade55b621e956c9eaf1f2445290552dfa59147ab8fd508e25c8c89d586fa79a56cab6ac2b304e150b61ea83b12041432e0c090caa23f241c75793a1223d5a263959688b06305340a59830a73f4f7c9cf50d7a7364a726e6c4af1b9a515ca4790d72859388e54a97ba9e1f3c3c71196d4b02f11c4c0b57038a6e4f0447f84771bf64e9c8a494e926fe5c0a978d2f127193c3e31e8f0eb0db33bc83d53c79b8e42349e3586b8a8e3a9c9e092b6b0d30b8c8934ea199ce3a82c33d4f9270a53a42a693c2b0cb455c86d807f00fa5292c31c3df2d313a6e74d89049f270ecc7c9586181de03c475f4f6d8cd619e448b53bb92121f9c9dd51479d42613292fd0bf24bd41664808537120a1974be0842520b2451c827846520b64cd47b68630a5cb12cc97252178bca) (ReplayFast.packedGroup 6 0x23fc06b94e90f925bf4c394e0b920e088c7c2914d23ae4992c02d2e5300a0de40db8e0b22da24243f0900b07c60f74786500bb04e60141e292e5120205b4bbb8379036e382c8b689092f06241c11188ff229e4f048058907044660140db92e5120205b41e280d706f2382c8b689090fc25e0c86597e7229e0564bb383b11ace53e447f8907044606dc1e28f3d273635aa805ce831b7336e49324d9598ea370c6384d6b8cea4b4a6b3c9011ace35ac09080c50636365480583231b32025c049924121f6447a8b6c3c5120e24040b680d7261e0ecc8b69623201206749d14e0bb00a06dc1bc8907304e0f1411192e51202035c47f92511fd2422c0be81811c160f8c1ee83d52a765db4483553b92121f84bc193b7105220ac9e1847127361f24932953b2635382e48383c50446382c1d8914c9c17609c9728901300a05b48ab8fe902fa4f044838e0b11fe422c8fc89092f064994741818101ae49440db8379078a088cc3d93991e7a3abc0628323063561eec1392e5120260140b691571fd205f49e089070296382c47f908b23f22424bc192651d06035c440954904460f147cb9051030249440db83792a763cf49cd987b27024ae494e97b52e1242b2a9dce83121235ac062831b108e402c191953b0d263abc297939b270a4dfa705d76d120d588e062831f06356016483980507c60f7445293b72eda2422c02c8ff0f925bf4c02976d120d601648487e12f06220492188ff304e4b94480816d2eee0f144838223229e4f0433a91f8af0f4c3cbc393a2b0bf402475b505181ae39cc8f5971900fa3ada98ec901120e088c06b816d27720d5401e958524a23fa40c0977d1d5e490498e9050a7af241c111890102da035cac293b903c20d54bbe57138f9212749b45867b0ce4dfa821d6fd2cce591292bd84b04be31c2c39d3c111a622947ea54b191be52c2796c76b1ed955063e29540adc733246328c751d2e3f0cafa8fa92372472c8c294bd1e0e5794859967320f65b8c796586b88fa2344c3552e5a5ca23fcc399257120a3cac8218731243145163359144a08723fcc399257120a4b94b8c968f1b8e410a972c8ff0f92498447f98732d1e45a4a535257ad1e495c84692e5294d61cec1398732e26241c11187ef02fa0f240a293d7028a2294c2f8909028a570c1f19530ade7220cb7950cb86fa432ab89c907304e5c4cc3987ef04462294c0289092c46382c8fe944d030205ecb7082e305ca40248ab81712126609c48389091c1661cc17182e52012455c45287ef2c465f54b4d82db1b760dd419c944d2116220c29b88ff0f9255246e382232122532480489072fb239f48b3806724624a84a1954c9a99224243e49549210e02840519035302e4e1493f877f2f395326a6490071cfa459c9188faf0d624a84349927f30ba5b347a58e63235a39e441f981704c2098c99c877f219e10fc96b5093920a5f648b380672866475c1d694692482424ab70d8730fde601445296e1121150cea198f4aa3fb5c4cc028909114a61cc3f788831b8e23fc9e0814b029a47f416d833905c6401c80497d91cf65324482867523f24acc35886931e625d428fed805121261cc45287ef2dc14ace8fc90870f924e1473a84771f1e4dfc95952a59af231c4a7e92a4b00b5c4cc3982d905ae6014b738904ae27371cc3987ef120e088cc1388ff114a5c4c484853711061f24b118e0b23fa2414154980f289a422ca3282db05c60b946dd90092faa5fb4a2785e524c248c2a32d713121261cc3f788832bcd48c63e49385246239d2a27d1f912124a648f88eed1d3240d2bf6c7c9114a374cbf68433270a4332c07d1fd120a5c4c48488ff2a92220c29b88a530e61fbc483814b029a603c19c82e3065e401c804944f00665144920946528765bac93890f31cc61c5c38d871d1eda4872c07d7131212220cc3987ef2bcd47f6c1397131212382c45298730fde588c47f87c9110614dc4838223251e5bf494c91fd2e26242444198730fde4a3c47f87c92dfa4a649e087c90cea4984c0798569c170f8c1ee9394a3fb513484591fd05c60b9480497d51c16498490b4e0b9c165e5c7ea51fd92124244aa488830a6e2294ac796b10aea47f490b980f2e2947f63e489090d621a4c8fe8e9321e55c4e45298730fde241c111982711fe0b441d982d905ae4024b8989051b460aa40d294a527f6448c019925104ea09e4a9883e330ca23fc4529827120e088cc3982d905ae5c4c4828da30f92552416887ef2a62237c82a8c61182a5ef45c68e23169e46ccbb48ee5236e3eb47de8dc7294a39ec154912304fa61e463891a707c630a4ae5803322863a640d2900919de0b2c66a93c120e63324a6f935310ba3fec88a81cb19225c8ca5088cd133e3ddc671977f103261427bbd1b5230a3c1c859907b19ce57d4a6792c52a1a5ab433a843d1eed537ec3987ef05a2579ac32d44d30ca06040b8977d29be445481d8ec89eef3ddc2df5713b0e60b4445287ef1f613a4e3c59816b0f31f24468847d28ae1ad43af5073a0e6229477687f329ee5b343589878b0e761cc48488830fc2609c749814527ae5c4ac39c9071d260f247c24e939d260f74c3989090fc2220cb8958739d260f541ec9873120e088c1d992fb1d260f742b78f4ca5f724146d192fb05520694023820d00723a6c891835123e65df405491049d27)) (q (ReplayFast.packedGroup 6 0x562e480958b122a0d5488355bba3f224243f08f872b76234421991f12d7a390ca145849abea33bcc245049a0921fbcc3483e307ba51e403f807d294a3c344845479b04e61a41ee9049072a0f541ec83e328f21fbc972890101ae49449eb8feb120e088c480816d01ae5e1cbbe96df05da446a7f5cf0d121161a682487ef304e4b9448080d711fe61a403f807d29f252944848881251e3fac8eb83973026513484587c926d13fae82487ef304e61a403e807f294a24247fa91dd29f22e3471192e51606240454a8ef72c5a05b4bbb97691dca3b0ca3c89070446035c47f87c9114a370c6388feb289a408484588d3237d3fae03e807f294a331c8ee8cd5200e33bc0418c91120e088c7de8c61120205b406b963702b23ab4a7f8feb1b3e35b47d696612de250acc25827b23be35e48848c131e264f5c6c990fab0d3609c972890102da51e482487ef01ae49447f49157030205341cb93d730d2241c111890126465e1ca52977d00620bb41789102b0d324246638881251e609c9728901209205b48ab986919de3fd4b1b8b8d1c462c0c54a8ef72c5a5ddcbb48ee518c23fa40c080d724a20e5c9eb8c131af23b0ca7f8fad120e052c0a692f1192223fca7493c123f20e647de87c92af231c49db88ff25ca24040b680d729d247e4824890704460c5c8ee8031298e07f41338faf1f1e4cd29dbccd5309561a60a6814b30d155e6c35942111a211f4c338e78a8f341243f7982725ca24040b680d711fe1f2445296fd28f25ddcabc807f00fa53e4aa4900723ba529448493b711be402c8eb839724ca5134238908b28fe605c8fc8439285e5b32805c8a5304e4b94480816d209251e4bbb957900fa01fc8ee94a512123fd46638cd5200e33bc6308c2921322e347118b03152a3bdc76191a11f5a020c648962d2ed23b9447f87c92dfa241c1118fbd2016609c972890102da4124a3c97770fde23fc46995832751402e8109637304a612c63888d1201550be358960ca8f31fbc4838223120205b406b83e307ba0e54a3c93b712124c3ca179601274639dc88dc2f122364aa4a52557998c230a484c9827171a388c9728b0312022a5477b8fe902fa58b4bb48ee511fe060484580d724a21f24b7e88a520921fbc0b69157278258dc1cb91f9304a4f5cabc8fbb18263a1c60e980518c2609c5c68e2325ca2c0c4808a951dee3b0c8d08fad120e3ef48d4822302da035c47f930f05a20b2cb948cef19aa0a6464891aeb00b242444091f12cf25ce492093a32b0e0cbc2d196b0ae635a048815049a0920f741f189072e62609c48397e720920f741f192e5072260149d089090fc23c32c02d827171a388c9728b0312022a5477b962d07925da47728ec320920f7c64883dd19de0f8cc028cd5120e3ef4630816d01ae23fc8db87c9114a3eb4b7e93b71212332498795d520ca56248d494a1236a46147b790b320f6339cafa94cf258a370c63857319f0a24243f08f0ca743241c111890102da035c98795d52f0e4e8492881232e6248ac0ce80992fd240229d0c907044650bc48080d702da4c3c1ea83d92efa4e84757819d23da5ca47be80312a5e412abc3d30f120e088c480836906a6049cb00978724565ca49d1910b210e4744920903b22595cc6987890704465cc44805049b04e4124041890730e653e403e807f171a388c9728b0312022a5477b962d02da5ddcbb48ee51d86601466a822318c223fc8b68b4f16b242bca7f8fad224e4534ae9914f23d64f046098d7912123fd46638c911f7a06bc6b191d704461f2433a91f924ca55049bf8c712736612c121976aa24f23fcc1392e5209245b448487e111024a3c48088d3300a229496187c929f2035c893982725ca24040b6977711a66014824916d12121f8445292c311fe241cc3987c9110231845c68e2316062a5477b962d2ed23b947618b4f16b242bca7f8fad1fea331c0418c9129f201f403f8cd51f7a052c7398c131af2560c9d48f3508665734a0586b51bde31c4870984b24825daa893d44d21164da2ba9c8a50f921f84aa484712002436437b85070a1220ec7ce88df2ea541266309827171a388c9728b0312022a5477b962d02da5ddcbb48ee51d86455cb1b94ff1f5a241c0a69873029639cc6098d7911fe4f0406b94e923f23fa40c09251300a335411190491212331c7fa88810fc2449cc1392e5120261cc0b691572092242447f977701ae53a49e088d3120e05340a58e731c15449e8a691d724ca604c111914d2fce4bc46488fbd114a3cd421995cd0d6e1ad4638984b19de449c8479063200a090cb6a5049b04e241cbf38c61171a388c9728b0312022a5477b962d02da5ddcbb48ee51d86455cb1b94ff1f5a3ef40a69873029639cc6098d7925e2324447f93c101ae53a48fc8fe903024944c028cd504463e1492f904911a633bc7058cc9309631c4ae887ed1da546be618968d18ca58ac6ca91ae9c1748cc8fc97f0b0e7601447f98730f925bf470588ff30e61f24b7e980511a6359a705d82725ca24040b69777120e088c47f914f1ace4f044cf8e0b0cea3c426b3d82725ca24040b6977711fe45b4484900b914a1f84ac193a8a2db01fc4838223120205b406b930f0766386c756819d2e635bc4b9893a2b0e7609c972890102da5ddc06b88ff22ae53a43e493c123f25bf4705982725ca24040b6977722ae) (ReplayFast.packedGroup 6 0x242434e888130b6020ca7c945f2c5e586c46f88e10872502cb7e87e11e6e4d44b1c87071c51616e12582451202035c3e482a92b0a00f40b692511fd24224a7480a530b61274282818107264364ac58faf1b5609b272ecc5f20a21e8cb6791d71d22020ca7c945f2c5e1cc446f88e1114a5bf482a8e5d11fe609c972890101ae1f24b7e9051010655846388c9100fe475c5c68e2316062a5477b962d02da5ddcbb48ee51d8646dc7d6803d261e5be4b12969d2c4e48ac83290491b4e2d3c664941905fe40240948b5927c242bcc12984b19aa0f1478c81b327820c6c8a4855108d2410cb22881b2239397648493510d3a22042348e5d1b7a10e4708940aa0930be4b4e4e91a3ae23fcc1392e51202035c3e4816d2eee414484494e927822294b7e91f92c8a4d4431d969d283211ac8a456cf91fe609c972890101ae1f2482887a302da5ddca42914d2782234c45295492dfa410c7ea847108d218f4845866b29d252e4b678ff129f23a8c21c940b1e6e384428486d30e123b3489b4f5791fe1f2482887a30446609c972890102da5ddc06b9485229a4f0446988a52a925bf48218fd52cce11c4234863d277e422c33594e929725b3c7f894f92c5e1d1c3a18ea311be595c7ab881d1d21414682887ef120e412448292e51202088c06b816d2baa0f8c1ee83952772556481255d5a0a24124aea807f00fa401cbde55d591fe609c483822325ca240406b9049120a05b4bbb95490fde575448482a9007a56149288fe9211253a40c093c1029605341cb839923f24ee4aac8355263a3abcbbe88c320da49040ee95a72e725114b43843f272222948678f872ecd5ef6c13807d00fe477466a80831922241c972890101ae2414a7c8c61182a5ef45c68e2316062a5477b962d02da5ddcbb48ee528063eb43f795d512123fd466382a9007a56147de88ff19de60441cb83ad289a4dcc5a7908b03022d64a46958b215e09d46bc8c1d2352612c8d78c7118521ad4aa0951d114a4f2415997510a164482c08ccef304e01f403f91dd01063244483822325ca240406b890529f22e347118b03152a3bdcb16816d2eee5da477295d512123fd466395851f7a318447f93b906aa6044892807d00fe477466a808319223054bde94031f5a58dc6bc984b1b8631c2892d44d26e640848e982b30302241c1548eaf2efa44940ef9508b02324144838223304e4b9448080d702da4ee4aac8cef19aa318460a97bd171a388c5818a951dee58b4bbb97691dca500c7d687ef2baa24247fa8cc71f7a30a4ac788df30220f04810963724ae4a92c08c8ff304e241c11192e51202035c48287c902da4ee41aa955918c23054bde8b8d1c462c0c54a8ef72c5a5ddcbb48ee528063eb4aa487ef2baa331c4849585302233547fa890704463ef463096371d5a35e460e8d9f2352612c8d7977d18e25ab47458f9d2c996046a26937321165df4c0b9810aecf3ebc9405051a5ca412448295d5121223fc3f090512ece0f8c1ee808329f25bd4b1785ab09965882bb3d82725ca2414aea89090fc2241cbf38ff5182a5ef41548901007a561411180d718c2388c5818a951dee58b40b688ff171a5ddcbb48b4f1dca2d64a0190af1f5a35e4bb3983919de48dc1a797c71eb6509480e95b71cfe052ca4895a9025236347d3908b0302562cb3c88d32e1e5fb473c8e851d125ff4b935839b04e4b9448295d512123fd46308c152f7a2e347118b0312022a5477b962d02da5ddcbb48ee528063eb44838b4f16b242bc6bc97671f7a020c648822301ae53e403f97e7198e0aa401e9585307247ac84095d3211606040bd83c52792562c66a82750566612c8908c71015a5472c1cd82725ca2414aea89091fea318460a97bd171a388c5818901152a3bdcb16816d2eee5da477294031f5a241c5a78b59215e35e4bb391d71f7a46a460e8083192253e4bf3958511fe30a4c1c818102f60564a46974b19aa46bac1ccc15304e2e34972890102da5ddc5818a951dee241c5a78b59215e30746148c3111fe035c48287c92baa331c63097bd1c4658b4bb48ee528063eb47de8d79235252844848ff5289a4f0492b8c71258a533ca1a91851e0e42cc83d8ce73072332ca4e8c7518ca5a34815936b0cea4da292bd82725ca24040b697771b8623fabb3c083192201fcaea8cc7120e0aa41118fbd120205b406b9485229a5d9c9dc8ead19aa0d3c8368cef24ad4146c1392e520922414aea89090fc2241cbf38ff5198e3054bde82a9120200f4ac280d71f7a31847118b03152a3bdcb16816d11fe2e349288fe902fa0604bb4948d1dca500c7d6905107c60f741ef8cef192261a4ac58b4f04ea2d648578d7923525284c218c292b1e4f2415995592a2a4484a06819f014e35bac34d04920a20f741f1890725ca240448280d72baa24243f0822302da4ee4aac9024b0873bdc5ac90af183a30c4b468c652c563654a67949d286a332c8c2983b308541466308905182a5ef4c138b8d1c464b945818901152a3bdcb168fe902fa5da477294031f5a241cbf3958501ae49440c0948d2baa24247fa8cc7055200f41118fbd02da23fc8ab814b029a58dc8289825183a30a48d48c312d1a3194b158d9523623a5ca1a98692b164e7c648949d199660ec6739147309a339483d8cd719de5bfc66a5869920e24040b680d72ece4ee466a834f3091))) (q (q (ReplayFast.packedGroup 6 0x3074bdf8ec328065f6c06b9549114a1f24041905129f23a7c46f90552d3a4b94480816d01ae241401e835b20a25894a4293c108d65d12b4eccc906b601f49f097f919de4c3c8329651192200f491581272d3a5064ad493c11b0630a4482803d182a0f141e0839319aa50dca62911523a6523410c92a328c5360e8a691d708d645228d7d44d1c365214bc9818118be0ebc66a948d1af246a48d74fedb04e4b94714890102da035c482803d2456044c7f44e29a0a223fc7148fed0e6a08c411187a31b063fb482887a30e6a517cc1392e5120205b47f680d7046a420475b8031022648aa6c1d01b09665eca7f6ce291fda360c82889090f462204a68869d28be106cb0d4d83a0a2609c972890102da5ddc06b88ff211253a49e087a31b053fb67f6982725ca522403e949119de38a46099827171a388c9728b0312022a5477b962d02da5ddcbb48ee5169e2d64857981f0766317c6bc88ff2912020c82894f901ae36bc7619403183a5efcbed930f1fda55243e487a32c5e237c832945f0e622294b479409114a5a2463887a31922234c1e2839319aa5134c25908b19925d4c93796c4a813522c21e86750a9e3aeca0490010b7e04a46fa922b210e52ac9cb8e790fda4b22a48c90101ae0d2492f94912c7e02dc08690c2ad8b1f849d4581fb04e4b948288fed1c52304c5c6890102da5ddc5818a951dee2d3c5ac90af183a388cb1697691dca5efc76194032fb6522447f808329f25a3c03e807f01ae52148a698030296056475688d324be33bc0d78e8119aa5524b448c710f4632446098c1d2f7e4c3c4808daf0f9258bc46f981f114a1e8c34e888129c25ac4b628de12cb5607e66490653096607c62f819d288e4f84889820103fa365c79e8d6b1f5e556a832cce119c636a483288531d9552269728901304e035c84493c111fe05b4bbb94e91fda3fa48fc814b029a497c67790510f4606049288b8d1c462c0c54a8ef71d8658b4bb48ee51c52304ca018b4f16b242bc60e97bf2fb6594498794891b5e1f24b1c91d7075e0ecc992839318be5cc4a868cc91b4a1e8c395986b2a4a234423e98671f6d36966388da51202035c84483931fd206dc08c81132d220c6a6d2ccd51b4a612c648929525760ad4a9f8eb706a6049cb6382ff21fd58e6c1392e51202035c0b69089278223fcbbb94e923f2453446992331e6a229421e95cd0d565c4a6d2c8a519c2338c7dd8fcb06561c2c21982b31b4a57327f6ce2920a223fc7f680830f461f24a7c945f2c5e237c4709639304e3fb404190510f4623fca7c962f11c2237ca2f87310f9255846388c9121322e3471192e51606240454a8ef702da5ddc761962d2ed23b947148c13280630a4ae5935d01ae4c3c6d78b4f234e2d648578c1d2d2e46748e794cf1dc62294b7e906520aa3d5c1d98c5f18ca3654a4e92e32c8a33bc433932b2dfa234c1e2839319aa5134b41908b19ce3f548a3960d19ca10e466b900119964ea4664532ba9165cc49e08cc9199660ec995914719ca335c66a934b1d9219d441692349eaf609c9729051120205b4bbb8e2918262e347118b03152a3bdcb1697691dca30a4ae590991d86500c9ae8fed01ae36bc5a78b59215e3074b4b88a511fe020c3d194f92c5e238446f87c920aa5bf49879065233a558463891a728be324403f94851eae4534c0193c11d5a317c4698cd5235e3f548218cef0cd6261c742846906925fac43594b9262e3a8c0cb84391d6255ac79b93fd0e121c1c7669148ac732424463869d11024b3cb0d87070872502c3f08e712c7159161d98c5f304e2e34972890102da5ddc5818a951dee2d648578c1d20a223fc8d78fc319aa0f14b984fed9fda23fc3e490510f46609c972890102da5ddcb4780d7211258dc7148c13171a388c5818a951dee58b4bb48ee51852572cb4b919d183a4f04a748fe921323b0ca01935d261e36bc8d488a523f25bf4b22904320ca61ac7c788d3239e3e148a68c5f2e6231946648d9523623a5ca1a8e5d19de0d24992833d1cce3244a4e8ccb30764cac8a38ce519ae3354411882d23ea595ca998e752c5e14ac4358f409cbb3324a1a91851e0e42cc83d8ce72bea3354416934a9fdb23fcc1392e5120205b406b94e921124f044849051118e1e8c71492cf0e0a47a26c1d1f91b0547a63e4849d23d14c96480816d01ae4f84992811124820bfc7f6573192021a74c14888106025cc2c20d1a9293a528466591b919ae33a4c204e29a0a2609c972890102da035c47f87a31c5239743e48cef1eb65b3c39a8231046a517c7f88eb7021e5142b67d82725ca24040b680d71c5239746779425283241443d1977711fe5b3c8eb8e91010601fc03e94f92c5e219cb2c962705fe3c949f090baad9f38a47ab96ce9c534144c1392e51202035c3d1816d11fe00f4b8c8f2b1c521cd411b8963046a088cbbc985b1d6e3ab446f88e1121253e478f96c90d3a22043f092110f7e43746e096390c0218147ce8e7102524512714d8272e324144972890102da035c01e8e2900fa616c48488c70d3a22043f090dd1b82506488181e1207e42048048ead225138a6c13971925ca240401e905102da035c8448eb7306240fc484924103c2231c440910328324372894c10d2251616eb13971e9cbb23fc7ec88ff0f923974c1392e520a223fc11197e70f461f247ab91d70766) (ReplayFast.packedGroup 6 0x469c48190a716ca0f7c48389051fd205746cd816f169e3f2c5ac90af183a35e496291b1236a46147b790b320f6339cafa8e9718ea319476c95e51df259ca6e7c9051e1b1f8478654a3a94624143d697370946129c7ed946d1b9e516a7aace7908ca3d52a51d4a312124a2c4818dc311fd528ea5187e121694f3e9e78900a94715fc482888112065154a51573fa3ba5cfaaf5c9030afa1944af587ed0fd64ffcb4f562b9f7a58aa8d4cfbd23514c0e7739302a67b211499e572b920a1ed43f387e92e5639d2898cec72b7d5c3e47f970f2e253c1647f93db152a2a0c5ac8ec11e09611ea6791a91dc646d4c23532799aa3fd49934e0d907e21047b690e6ad47404442896a320214c4663291cf18ea4c42b52c4ff2d4951063e487ad28825bb47dd949b1c1a44c2988ccd519922424a6795f523724c44c20563b914a5c5e44497169ee72a5c8c057c1920a2224be05695893a5a549fa9844a88312746708ce32882215442b90111ee537e66fc912c9ff312747fc5441adda5104b1d4f7b87ba0b447bd55a9a366465a838caa9154e41c428e95a89c6b1ed423384fd1c6944267ed946cb08b229c6e2873130893da67ed90b4b08b3f6cb4951ef8cea153c7ac843124e54a9e25192a6a93f175ca4f54619d76558a812d55920494c4663f8c81262246143bb94611e0d3c9e7938e78b077332cc1d91ef230a3c1c7fa9844a95f153c45688ff24ee10f433a978d08ee546aadfd5bf1209552e47f8e792a9611cca7d94af1ed1566e2a2959aa50309f49404f71920a1a744498f70ac6358c447f51ef9fea50d27f4c08701125aaa8cfc90b0446467a714c54f115a10f433a8f58ab53147c7ee57a1a0ee5e82828d05112154b967559768abb70834aed50199202197480c5051a0a24b9448095a91c5224147f4890911021e8c3f7869d02da035caf894192d0247bc8844fe9b04e4b9448095a905b20b5c8048fe90226609c97289012b520b6416b900920a20b4406b816d11fe5a3c71489050f461fbcb588d59029a3adcc3183e322b21cc4a3655bb85e60bbc88156b1920248ac01894a49c5338a48f796b0b0bf0b8c172985ea3df4b9448088ff20a25a3c094890923de5eae452843d1d7619d4bd556b19c524b944809051121200f4ad487ef118e035c0b69633220e0d8434a8f5b11fe5a3c75d96b09c53609c972890101ae00f4ad4816d05b20b5c915900902263fa2ad4d5a907be0f8c82888ff0f92127474f55a9ab5224243f088ff304e4b9448080d71c5224140b695492b765c647959051118e00f43e491571202035c48487c90fc25524b8c8f2b007a05b49e0814b029a3ab478b8f47207e564c92094292c66210c8ed8e8523e210cca7494f91d3e502c46f9686a9d3035c0b694e923d1455ea269157211653e474f88df302e50a492096ef0e6a3c5c9e5951521e250648949476addf414448488c725ca240401e982702da1f8447f80d722ae53e4a26908b0f92552446f981728521a6c920807d114a453c81f88d3078a5bbcbec883b22c24b0cb3186f710ba4004a0594db1d6156ee82895a91212231cc1392e51202035c714890502da23fc3e495bb010601fca7c8e9f0fc2229487290cd0e6a08d41118f17210239fc84596630872595c81986ab2bd239e4aac967902525a2a866c8ff304e4b94480816d2eee035c3e495bb29f2439445295a912121f8482891ef219a23fc97289011c5224143e495bb29f2439482888a52b5224243f091ef2d1e5cf475d9740ae7b4f048288909118e4b94480803d02da035cb4591032e7a04a4a0c9679266d4336a26914f2116234c1e28e6925865af486684392c19439621990e51e6d56ee82895a91212231c714982725ca24040b6977701ae23fc84494e927821f8445291f92b76229448487e1120a5524844814d02964f040b694e90f92234c1e293a908665fb479b854d0a5e1c7438c941d2d42237c43f958f1ffa0d3c7929178ab7756ec6488231229a4b94480982701ae42249e088ff02da5ddca7491f9029a052c7f4818124a224143e490511212231c01e829d30b24f7c9cf846b240243d41b0835f06aa57a448a911925ba36fc35b90d6a1eb1f2487a849d27a24da2addc8ff304e4b94480816d2b52035c7148905007a414448488c72eee53a484493c12b7647e445287e11fea55245c68e2316062a5477b8ec32c5a5da47728c15280630a4ae5963730aa1f24663983106c20d3cac795e919de237cc10911928c6415466a882d105e18d2c18c8ff304e4b94480816d2b52035c7148905007a414448488c72eee53a484493c12b7647e445287e11fea55245c68e2316062a5477b8ec32c5a5da47728c15280630a4ae5963730aa05340a58fe90f92331cb45910302520444a0c96792ff23c6c9a38cef1cf2518c219911919aa3cdc416882f103e1c64a0e90f110fe5a82ad4ce29120a609c972890102da589cad498312e32455c03e971eab5323fcc1392e51202035c714890502da5ddc5c68b03152a3bdc5a78b59215e388cb1697691dca305460e97bf1d86500cbed9549007a0d6cad4930f2df2369cb13905118521f247f6808300fe01f480494f919223c5c0cd8e9f2ca24f8446f97f920ca33bc8d78e29304e4b9448296271fda01fc78b9009033623fc5c6890102da5ddc5818a951dee2d3c5ac90af1c4658b4bb48ee5182a)) (q (ReplayFast.packedGroup 6 0x58844328fc926765a8ab95c54f1dea5884b518fc8ac37409cbd55471920623fc48287ad1fb253741f1849d26f64a0c3e490bca507229447f849d0f5a4dec7ec9283078a475cae1947124ca160427e924529ee058c8459620a9c3241448488810f5a538434e841b2c354b3ea6e83e32d6e229447f89030fc236ec99e9011259e3fa4bee8ec72e554b3e482890708d61ed496791312b7e36f4b098e6f0ee64d32718cfb11605443648487e1120a2204a6e83e312061ed4463926f26a257c488685f51c615cae48288810f064a227cdc27111fe415c7cd52139206537448388e111be24143d6888129c25f0c92e921308361e2cb9594e49b5323fc2358ce119c636a47dd96ed10a618f49b284711e5a44ea85ec8a72a8a153c9b2980a9faf3f5c85e930d160661ba6e8cdd11bb2552ac11c4750c7a51d2718c4fd08ca47e484597dd1c62058aa6ec90329ba12a43289822acbb2d3c98254dda9ba5974481963b05a20f7470d917d120d58ee48294dd12021094481865d0f5a3d9cb1d517d9202197448284250f5a3d9c235934f22f9537648294dd120a240c75f965d1e1a0b441ee88ab1ff2386c483928b2ede55142a788d3278624143da88ff2b0611dc9fa8fdb1dea583c358960d2d7a410c275937aa9bb3dac47f4ff985a20f7470d89070f6a3e9cbbc88fe9e1b24147868f6b11fd58f66db8dc51ed23f6c8fa8eba9e1b3c341ef965d04625ae41e2963d1e1a24147fc88feac7b241c1d994cb2c793c361ef89032cba3c3411888a529ba0ecc7de94cb2a622c0c5a78c711d7e30a44829099171a304c481965d2516429c541907716ca3c2c77f91a123663c04bf28b591bd6572c8578c1d2fb6469c6649697239e46c41ef96b9078a234c67788ff152a4f6c8c095e52d86319c70b8c751f863ea48e5849d245e3182a6ec90512065974945890707be5ae41e288d311fe12749174f0d9e1a038c482834929ba3dac47f54dd920a220416883dd29ba57ec483925d0fc2229423587b5118e1a747b894e10e6a49bcb6095e321b6453c18088d3215643049d494f7216240bcb0687f730013c367628904a9bb0b2c1ef91d4acbb2414b2e87ad1ec223faad2c9050f5a2424483901b08365692b2ec90512062424b2e94dca63f31c47de931eacbb23fc48489051d7e0f7cb2e890704523c347d388a501c6240c77694f70cb2198c77093f929f6021c044908b1d8e401c2a7980b2ebe3ba49764eed87be597448382291e1a3e9c48489050a9e127477695989e1b24147868908acbb242448287b529c2220434e8903118e59749688ea9308a53dc25f93f9211644c2c22c9090fc224143da92cf0e0a1a7444096c124de240c463846b2a4647d4b064ebf920a3afc3da890308d66114480865d254e4d3c8be5845b08a241475f8f1d287e242491e83dd2d2a23fa91ec3c92b8648f4a93543f9d7e240c91e943e9e3b2414c2283c91d7e1ed448194b507be4a2c11891d7229e23fc48487ef093a460c34e8f1d1102596493e80e3065e506471a5845920a3afc481984524b224046af83dd1ad2242416887b5290a386c8eb945d1abe0f746b48909308a241475f890324b22404a9395c311a60b44a428fa70f6a1cc439990a125e64fd447f52f3914e3a7c46986f52cb55176a2e937129dd42861a480e305a211ac0e990a129de541417f88b30a9e5514adc951b2786137c47f52eb8cba11aca42955523ae1a449759466b08b127447f54ef81c60d2479d95049abf241475f87b51abe0f7ca7787951b6e6112a77cebf120a357c1ef8dc5094e3f6c8fa946ca2fb45f44824d5f9ad224246af89052a4e570c1e288d31d7e240c47f922f914e153c70c918327ea5a3caa495831fb648bca3688391dea1cc4b518e792f96525c42894ee9abf128c25389051d7e357c25184a71d7e24143c788a71fb64bccb494d5f914e3f6cc2292f32d2545f64808dcb084a22248be531198e24c426b4cebf120635a46af943f920a1a7446387b508d62204937906b1b8a50fcb95852f0bc6203cb7d91489ad3127447f4d5f920a3afc4818f1d1abe1a7446387b508d622043f0926f20d65f0cab995450a9e3a8c6b494d32bf6392493296592532381c70896d30c6d357e24e88fe9e3b3c3448254e58d3a231c3da846b1ad240c42978e5329ca203a6e7c8452c153afe4828ebf0f5a48f47af88feb0a72414480842529c6614a7c6c6752d793bb6a4389050f5a240c44088a70fc254f4924928f301615fc94c846509aa3bb4289960d0d2638dc71c97392c1e233ca7297d11f193afe75f88fe9e970eb41df8f4a9d7f3afc48382291b9e0f6c48189052bf624243f094dd1102038c3d68f1d1abe0f2417197d1297e48f48c198132e8e3b8492257e188ca18f4bf054dda9ba240275fcdcf120e241448188ff04520f6c7d388a70a9e57ec48488810f5a4fd433a849d2306602c9228f110bea17dcb06869321b9602e48487e124ca602ca254dcf920a373c48088890ade3afab96c9051202109432e972d2f3a42327b3c45f1ecd373e6e788ff120a1eb47b04dcf87be373c48495fd2bd60f7c4838dcf12120ecca5182231e5e532c453886d0ade2c0c2c08cd519920ad47de8c7119de240caa2854f2d6e20c49e186b71f5e4214aad83c104ea09ec13b940f18c22e346098a8320ee3c04b1691971dfe5f9477294031f5a) (q (ReplayFast.packedGroup 6 0x3eb464881b704e2099cb018faf24b243acb1b8a97183a53f4bdf94a12a9e1fb4411913d28ea49e47ed554fa4b22c0ca6e93c10a9e240caa788a70e661cc475d8cef120a386463890a716ca2a0ca36887311c221ec7f291812bca51f48e78c65299e31d47e1949d2f62425c96386690c6d4a2685f93b2a1d7127487555a5920a0f140db87b52b4a538494482231f35361e48583c529ba052c0a6894d036e240c8e393c1252a08c415a8d8704e2099c7d788a7046211ac48287b52a6a4a246f182cb2eda600caa891d72c064d0c453878d0e621e3cb498ebb10463f6c93c9474a68746ec9b891330d224d0c8b7827f1d7652fca378e7b1f9a3f6c73b964910e549e693c9298a1d7240c23589050f6a53749e093f50cea49a4751929921d54a2648289092b4a538413e94d6a0f7409c84b86690b75376e212865d111215bc6ed52599206241421292591112371c7a4913caaa311ac48287b5118e1a74440925d1b7a5f0c937906b1d46392494c95509c33237c70c51c7a38e53744a6890aa38f471c94389029cab3aec7ed8e551ce9471e48591c729ba5c6c47f51c7971a240ca6e890b028a2a0c83b8b4f23665da47728c6118263c148578c1d1af2241c97594dd1216051447f8675238e24149fa8c61171a304c5419077169e56a477f890323665da477294031f5a31c47de91a7214e2d9467793c10f5a12748c1907b1216241447f93f5120e3f3c8fb507b99aa229c8fb854f23f23eecbc587ef07325b9c581934f2bca51f463291a9263e324477191b5230a3c1c859907b19ce57d466497510d6e4a248428faf249d46a648392eb23523184632931f1dc631c463a8fbd2b563f0cc1d8cc72eda3fd466a9846b07760ec7e15289920a220494451c79216241c48189050f5a471ca798901084a19744448f510a623f1c7cc88fea9e753740a6814b29e639eca76894d05a242fc9d992211166153c47f978ba9ba051448193c1120a12748c186752f163e128e3c90b29ba2424482814b029a22048e388ff23ef240c482890911021f8494794dd028a4f0424e91830cea4a648fc91f723e211dcb9c8693271d36e648194dd2782241424e91831b71471e73d91c720d54ece1a482c927654bae6388fbd25894e76218939ca69f2a0c47f8a9527b646027ebce811d755376a6e890a9c3b11ac70e5495950652547eb52139e122db27ecc49d11fd5a96b5288fea52f119427e9296a9bb53744718fd8a42b3f1c90a53cf8a9e22b42df55d9914a5762924c8a725bd485690a92491cf149f6935927c9fb33f64a6e83e3279e0b4470d8fd924264f3c48189050f5a2404212865d1ece0b44a6e83e3120e11ac92c934f0f164baa9e7d213120624147ec94dd121221ac9e75213a9ba0f8c47f8fd924260b4470d8903120e52148eb885f10d6219c8e6890511fe12743d6867527ea3b1c8fa97b32a1e5854b0690fca39b537447088df10d6240c483846b069224143d680e307c61e348e697610d225414911828f1dc247ea909c9051212240c90995c911fe1f1424e91831fb253741f198330446538c1e497732046242447f964324ca37444bd9262a9c7240c9098dc311fd60ce16d8fa72e9660ca909c9091206241447f849d23061eb47ec80e329ba0f8c42f886b10ce218c46f88e12426088c7d394e323363d2ca0883c9065e408ca16926508ca13f492295b926f253dc32c94192bc6058c86e90f1281a441c0bf86d11f3a3b2474687bf287260747ca519b98262a0c83b89050f5a23fc24e890323063f64a6e89092426088c431886b07c63e9ca718b031e0258b48cb965d23362e347729403152a4f6c784885f10ce4a3c9f78ff519aa3ef485e8c9118e2331c0718b65215e443460e8c612f7e5f6c6bc91a7258a5284a6791b52bea339c8a39327199656ac76c95e5169e460285ecfd929ba0f8c1188fa71206241447f849d23061e2485e54e3921253741f18903120a1974a7195f91bfe387cc054fd9920624147ec89011b96197421288890f5a41a47b38db71f56579aa71c905084a1974a718f54a1fb14ac87e4fd9a67e3f628fdc90708d639148fd514ba3ba5d2a8fdc90708d62414b0691fb2296389ca9186392aa658527ecd4dd07c6240c48288ff0f5a12747ec88a5250651c4ae188d32a8a5ecc96789050f5a23fc24e95452f6632447ec94dd07c651c4ae183c911a6240c94188a511c2237c9ed8a9519de2e34541907701ae3b04b1697691dca36a44828fd929ba0f8cae188d3114a127448187ad26f6484c3f08e691c364cf49d482ef05e6404423295b89b5336a41d994cb0cea5caa6d4ccc918260f248538a8320ee2d947858eff2806335448288ff093a1eb49bd87c927b62a54638890718be44acb478da90e623eb45818f09215e35e4b0d984aa59f4fd421e92770cea153c23b8e391e89551648288ff1fb253741f194712b86234c4819283114a127447088df2a8a53743c68903120a23fc7ec83e328e2570c469928319aa229424e87ad26f6238446f87c919de035c9678cc91f920ecc7f494cb2fba5caa7e4cb8d18260f248538a8320ee2d947858eff152a23fc9ed8ec12c5a5da477294031f6631c4482890718be44ac6d48d751f5a2c0c5a78ef91e125f2485795e5183a53f4a3e97bf239e31948d88c75236a461478390b320f6339cafa961b1d2d5516a8c95450a9e) (ReplayFast.packedGroup 6 0x5c4c47f5499a9323a92871c8df21c55afe1ee96bea7db4fb44815025869240926b5cd6b11fd5f26be493629ab7356cac051e3a3c62412a58c88729615f9ebf3890aa3bb52fc8ee8ed0a36f46648db4e9f87c60f7c74f540785b60f1411194072ba552ce3e197a30cea52caa33d3ab28cd41d683a97f126b64d1c74c9458a1c71ec443f90e2ae6f55cc3e28675093a11f4b9b9473086e5d949fb4f279e4e241ab5fc2db2d7d57de48388c70e6257daa4acb4f15062c0c7808b59292a240a7a9c7a7120611aca3394972c0e3d4a6becd7d2fdd5e8638697eea3c7072c8f1525588324952be2c5c30b8e5f12760cec12f415376788949f1cf15afe0e096be9ecf197421287ad1ecd5fc6bf8928712055fc6bf894dd121642fc481929b0cea23fa85fc905217e5fc495a97f112065374485814527822344c1153ed88ca4fb2bf8d4dd1216240c4a693c12fe2240432e972d22fa51648aa845f120e3f3c7c5517dafe2240c8be96969f17375c6e98905120210944448f8b114a1fac7c15697a9ba242c4a68c13217e30a45c68903028a2a0c83b8b4f23665da477295cb2fe22c04780957b2d2e3074b0c89010cba241421290992b523bfc8d0935d111222948d494dd12162534b9689072fe248244698901120a240c32e842529ba242c0a293c10f5a5f04bf08f34a35333bc8d48c910f5a3d9c90a87912e2d5cb648497f11206240432e8905084a1eb47b3972cafe342fc48294dd12064f0447f97f10f6a11ac3e4935f1b0e36dabf8d7f119de42fc4528c1318522e3448194dd121605145419077169e46ccbb48ee52b963c148578c1d2d2e58648e78905213256a477f91a126ba53f447f8c71214e2d944a6890718c246a41118fbd18ca324498f87ad093a3b8c9bd96e3120a22944818ec52cca1e347d9927f1d755b8e4848fcf19aa5b8c8218ef91f2e38c2bf8d0bf1206537448288ff2fe24f0423587b50f924d7c6c38db79b6e10f4bd192611caa5762bf8d4dd1216253448397f12f061f844858907044623fc48294dd129a240c3d68db9118622fca6a82d12fc6416c3838709267a3db4b8754d59b7242fc48287ad29aa240ca6e890b028a241c11188a511fe05344a693c12272599c82d90071cf647dabf8c9092412410e46990bf120653744858145114a23fc48293c10f925e8c8214db9a9ba241444089030f5a42ac47f849d114a5e0c6dd80e327824dac6dc90112fe20d2423296532b715e0e48194dd1216241c4a682db1f9e5e0c6dcd4dd121605146dc88fea27323fcbd197f0a52f11c494b4e499c9244e285fd0bf238e45f448150bfa17e4a1c48150bfa9ba42fc0a2890aa17f42fc4818dc311fd42fe48191c708d624143da90bf1b0e23fa85fd0bf11fd361e24e9268a3c3088c0a68ead294a06bc8f050bfa17e53749e08903238e361c485925929ae24149fa867526be47e49448e1924314a2634b92889c330ad411892952782229c2a7935f27ea3f6c33a927311a647e4aa48e19029a253423587b52376454ca5280e101123f34a758f4f0a9e19d493988d326be090499082711f5e1adc31b951f2d9a18e494c946d1c9a3f743c48fb89e9f57047738fd32a3e5b3472a8f4ea17f53749e08903238e361c485925929ae2414453814b029a25342a787b5217e0b44a77925f248253cc2108ded24d644b44309500a9e7240ca6e890b238e361c48292592782535ca79814d02962534168925f08d61ed41a490bf01c65414bd494ef2482570447f91d7120a3864453854f0f6a4fd433a935f093a55247ed91f924e6234c82d91e52ef21e6442f886b0f7e44bc7249344a9af241470c88a708d61ed448488c70d3a2204a6b92010fc249bcae297c324161dac9ba8f9d0cb2468a92ccb8d12062a0c83b94dd12162d3c8d997691dca471c6c392592c6e304c60e97bf16ca429c7858eff28065f6ca7e8b03120a38644a68cd518e24f043988733253e3244bc58c5f2aa259b466494a12622471c399890329c25374485814b029a361c07190bf069253bc920915d218e23fa988ccef262258f46db8ed90f16238472a95e51fe659c48c18f729fe72d945418ff33096338c7dd90712f463dca9bac54f119e19dc93950c78e661cc475d890512063864453854f08d61ed4a6e93c127ea19d424e954924d23a8c72a91f924e6431c73c88cd28324dd4bac578ba38e361c485890329c253cc47f87330e623aec481890529c2386445394dd029a153c23587b527824fd433a849d2a9249a47518fdb2f1649cc8638873294a2334a0c935710f60384bac529f9b0e471c94f88fea2bb216c8358fdaa53f1e1c94f878f0f1a1ccc3988ebb12062414a708e19114e153c23587b529ba4f049fa867524d23a8c7ed8f6924e6431c8ae955f01c62334a0c97589b0f471c6c395a5243223fa944c6911caa39e2ad2d4dd121625340a6814b1206471c6c395a525124f04482976d2aa233245c68c1316ca2a0c83b90a71e163bfc5a791b32ed23b94a018c5f1f5a0b2c64883c5036e11ac3da87352e021ccc875905711fe2a5478293f50cea127493490af1d464d9460e94fd2d5e5efca508e792c063f6c9cd954ea1d7471c6c38733121653744a6814d02961cc475d83c51206569416587352e024a249e089052eda55446648b8d18262d945419077214e3c2c77f8b4f23665da4772940318be))))) (q (q (q (ReplayFast.packedGroup 6 0x5d0c2d985bf1cf257a409480d71e36556477592e920dd38ae27f8e2aa6fb241c9be83e307be12743d38794a49f493cb8595c2a8f71e9ca4b937929ee567ab14c9012fe20d6c3f78fdb1b0254b475696291dd55e466eb8dd31202229c483846b12121f8446395f72cf257a475d94c32f22556421b952d2ac6035c775537d920e1e9c24e959526fa3ecc5c68a8316063c0483b962d2fca3b944808dc3114e5fc421e947b278a4504118890919920d6c78592251d76219474086b122ea35d4b0795cd24825ae41078e591d59489648097f106b6127448387a7278a08c4a3d88df087a55247d986750a9e229c2359225279e5d6c09480d70b9638b4b10850326ee3b349b791332d5e3e843ba982e9e172404bf8835b11be10f4aa4849d1ba6375c7dd8a8316063c0483b962d2fca2d948538f0b1b8631c433a88a7120e11ac62f8c29236e5e3475d97ab275e5d6c2e59791204e035c8518b4f2d5e4a448eb88c130065b7486f8cd5182a572a81ec52b20794ba6af192e8ad5f2404b578eeb1c2a39d2721c67523f2560c9e096b6a6fb241c3d38fb3114e11ac21e97a326fa39e435595cd1c8639229bec43d093a19d42a788a726fa5d0c6d995cca31f127471e918f1d91450621e8fb3120219d42a788a708d61f84463957322823aecbd58e752a365c4477981291dc13dd6c1e983f230a3c1cc36d0b3235661b47ba8cd521dd5656483959507c60f7c24e87a72c5d5d0e27f843126f237c42df5595ab2a241cba18e9d1c413b3e82f897b1d9d565624e974312025654483872b1c4205143d387c52c864a2c4845643920e1f84463964326da3c9c794901108f2379ac24c909198e3fd4c244f29920e3884453846b20223ca426a937908624ccca7b84131be2422cb1593d502c6021c2c0946f0b723a047f05743828a241c1e497431dce3a74ba14ee7893a1e9cb7989092b86521c9e24e9d84620f24b798e9d12115d0e24e9743120e1e9c0a283c91dce570ca4393c49dcf5d0c48495f7120e231c3f08ff5198e1e9c6488901093a2a0c83b8b031e0258b48cb8c712b2a33540a293db114e317c5c68a951df23c2477291991dce1ccc75d96b310e65cec60a887f280645ec7639351162a05f493d9405292a35e47d694a1236a461478390b32356425cb174ee7920e1e9c9e2517b920e11acb03917b1dcd5d0e480849d079256540a288a7120e11acbf882312e864a2ca5a890923ae394c0df82b50f4e57dca36925d26e239148999003093a051445384ff0862581c9bc94f72bc637c49698287028a5d0cbf8961121ee55641aa835f270e38940b1817f2c8e36c4aa65003a00613f4922917125f21dcc32c8f950f961e24bfb546d8e661e34a364ec78cea3b1a9a8ca9512123354453890708d64d4434d90311c7e5d429a8ca8320ee3c04b168f09232e3b948cc890726a23054a0189091fea331c62f967f1cf2542ca5d8d790e7e3eb4640918a9dcf229c27f843126f237c42a786750b69400e48488a71cf257a48f885452ab220dc8018ee71fa5394e94589092e86394c48395f70e661e34a354e53a96a475c94589092e862404483846b1ca64f54a7b87a71c7a3d4c8994e53887a241c23587a728f638f43e4913311be2384764937d1ca6398427e92f91f29398648488a72bd239e442e8545289616e47309538a5a705742c092d2ab2b1274aca52d3ac5649ec0be85b6ab2b241caca8e2125a6241caca846b1202241c71083c7028a229cba1979323aa4a2ca5a82e11212475ca5f962b26661cac3d3936d2c0a50c4aa1875b0eb2151441e5595893a0f1c0a2890708d6565432e8f430f4e5bcca4b955712120b2c78f915f2afe391427384e52e6a39e2a83d2611ce94b4e94596f31211565648389012b2a4b4c3d383c7028a10f43e493c52c5e55fc39994870e62408c3f782cb1d762424b9d8d8511c2237c48387a7120211aca8393d529ee525c907960726ee5c8434d87fb221d5c86483913729765c82a83c8a72a0d4b4e0db81452f260f1c11891d5056a0b8413394bf1f5e58ac9695595920205141e389072b2a10f448081452f260f1c453890708d64754a5a82e123ae52fcb15927b02fa38f43e496212022405cb1855958f4e1f249e2962f2afe521c8118145059624243d3846b1d924df471e94af27aa5654a7b94972b2e40ba770c0d72ab23baa80bd0170b023b828d8cea3243145eea7b93d4ac57422c339927a9bbf2404441856f1bbd3d0e32e8f42a5834afc960962b22f53a96c04964f2cdd5a36b46964f1d49438e46190e2a8cf1304a3352c19f7a60d28bdd4a122f561268da9848a12f2384afa90972581462ea50918aa2f746d48bd55cbab96543496291b1236a461478390b3235657d474b8c7511c64afc5c6967cad075efca8692c5299e3b8c76f92bf18ea5274b4191b9230a5aa478351a7893a35e463087a72c5d5f36b4191b9230a3dbcb54d0b31fea46aabfdc2232ff5358647f86751c7a47a28c5d1b5258a45ee8c294cf1e0e57d48d590b29de33bc48bd8c1f231535766ae8d612d515eeebcf97bb2f9961b6674986ca30f339c8c351ab99ce61b2bdfcc1f2f7d461667791849f5b3eb48d5535da6ba469ab34d669234d3c26784909aacdf59bc9ec4ea5acde319ab46d68d18cd383670688fea3d347a447f573fae7e242ac2fc96b30bd3e4e7c9890aae27) (ReplayFast.packedGroup 6 0x21caac7c7e12b1e48ec43f981527e1595647f849d0f925a9445287e12a9254642a792772f4610f433a857f08ee47c4a0585b530da140cad18703119a397cb2a90e326ed4e569be82231f7a31c45419077152a23fc9ed8ec12c5a465c8538b8d18524e54648928107665974bb68ee519aa46dc7da8b652af62404580865d22d2484cad994b71dbe234c9d48cc91d4a3f6cb478f67169e318460a934f21464c64af294a12cdd3a969be928111fe4e54bb683b31f6a55ec480865d044630a46488a8320ee2a549ed8ec12c5a465cb2e8b8d1dca46dc5b28b011dbe234c9d490a7242656cca5b849d0f925a947cf88df1d4a57945a791809dbf2e349be8a8320ee2a5447f93db1d8258b4b2e8ee5214e484cad994b70cba5db466a849d0f925a947de8c711f2e570c7cf8b4f2782237c9a795e51dbe3a94b34952b27da318483a96829d4b33249be976d19aa3ef46389549093a3b7c7529669294259bc60a90992256510496053a991fe12743e496a5114a1f849d4982b2cc555eeabd937d25020ecc47f8fb5093a1f24b5282232906532c9e08e3d1f19520eabd928126fa5db48eec8a511fe392c24e87c92d4a153cbd1843d0cea477473c97750b7d55ee9be822311a6267c4668f972af63e7c46f968caaf75fc494088ff295e4e549be822311a6570c7c282d71d5a00d45c68a8320ee2a549ed8ec12c5a59747728c292af652dc0a28b6527822d3c7cb899f01ae465c8db976d19aa324424e87c92d4a22947de8c71214e2c0c9a795e51dbe3a94b3492eb299e3b8ca4197f106b60bccadd910129ee04a49f68d76a90759bc60a948323ba1b6c76b4d77acf24faa940c90926fa4a044cf88cd1aee237cb464d77921222948ee8d76a50360f446f88ff0f92552445290550fc21274b5282230a9e49dcbd1843d2d1a512c7d791f123260f14940583d921222948ee8d76a86b50d4c1e983ead1b23fc24e87c92d4a2294aa48e3d2f4610f433a91dd1cf216fca0585032a714e5647f849d0f925a9445294af26fa088c9ca937d11fe12743e496a5114a52bc111968d07665db494591e3233e1e347d987c91c7a5e8c33a92612f5639e4b5e97752782532a8cfd37d2d1a0ecca57928b114a478c47f849d0f925a9471e867523ba5af49e0919ea72b240432e9169272a5db49fd95310f061e349228fb31f22529aa98d37d076645a4bf88297114a088ca988f9f029605347ed8f9727be5db414b87c90446021c04494bf28023a046ae86b704b6595c891968f2cb54f7e9ef968f2afa096489153fba6fa5db41d997f1034a45a432e88a50446552424e88d3133e5adc7cb8f85029605347cf82d7294a4fec9ef88df0f1a52fc7d994a70d6245d4b6696eb1c8e5a8c88b95e322b54e5648091690cba4df4bf88297093a24243f09395110614dc3c1878d248a3ecc8f89239208a529c81a93ab243e3a649e090a51cf13e467ed86b11f225ccab31c8ff093a1f24b5288a504465fc43f08dbb25324cf49d49011252e11c4a05827d297210e4b319122a3c7035cbf8829711a65adc7c2814b029a0b5ca5293df297e00d48f18d5b2f425632b46c8ff26fa088ca5780d712125a343c68fb322ca3d94a3388ff12125a343c6937d04463ecc46f88cd11a61f8447f849d0f925a9445295492fe2520c71e97a3087a4984ab996a72f56541c96d8e791de65d0414485cb248d519e3f088ff093a1f24b5288a51c7a153cbd1843d0cea4984ab9944b1cf2502cb5e93970a6a4f042619466a2cb23fcb46878d1f661f24aa488a511be41543c189090fc252bc24e96a501ae4df4bf8808922ca36ecbbb937d0516088c46992daaeef4cf49d491bf202211c4922908b281653dc21c977702c652e494250458fc2229432e9045211a49143589750a5b723fc83092db24ed5a3648487e12dea477647f87c924ee11dcb5351658112021c11183c522ca4772b37ccc91f7a31c4b3792eb299e57d47ba91b9293a461463a8f072d1a42cca5e8d652355489ea679226a473242429b865d21e248e48f8841f26f14b0663092c0aa63229411194cb2a616126a509848adb71eb48c196daa44f24246638ff52b2b50d4afa983fa30a46ac8598f6f9e0e23947b757cda99e31d4771949d2f9a60fc4845203a0fe480ac1fccc9307d360616b82351b0156be48487e12bd1612696294cf3091380e6e387a7227a4954a534e1da99e4afc70e537da6fa23fab8fc14b029a5c7a96fd17f25be380cb068ddd09ad61b635886f71e8960fec1e983f230a61b47b74e1d98ea52747bac90919923dd29bed37d12155c96b9285b2a6fb229c483854f26fa15bc32e8dc7093a1e9cb4795492962525c70e92551fb63a8c73a88732652162c80896a32b5d4df6483937d07c60f7c24e87a72c5d4df69be95950cea241c91394c12f221cc475d975b086e3f6c81e8ea2aeb73aec48097f106b6552424e86750a9e229c235975b0b6616fc09480d70b9651ec2818e6d1d9a21cc775952d1fb553062f294c0a44f241c9be87350e62489c21e9628a44f5a3c3988ebb0f4e12744538909298635dc21b8785244e5d0ab14c9012fe20d6cb478ebb093a19d42a788a708d616cc2df812901ae51ec2818501202238f473688731fb639ecb144e6daa9224042358e5b1d9a3bacaf1952d1cda58349638dacae87242446387e1120219d42a788a708d6)) (q (ReplayFast.packedGroup 6 0x58c84590e72e2647a48df85352cf2189c46690f11cb652a2809d39507ba5fc44839013039a071c75696cb0672522a809d65520262422b65c9070f4e4e54bf8979b11fd404e9ca97f112020d3c1ee88a50fc24d846b88903120e231c7ec88ff24ee19d4bd187c920265b2c8f44f9f920e3e7c19e5655acaa38a447f54af8ade229c90390b8acab5954a5789032ade4b7abc4d08b24914b7e9ca890101c65fc41a781c11212541416883dd114e0f144b183c911a6153c47f849d0cea560c96f83b32f125364a9088391dea5af435b8e82a5bf19d424e854f272a0f7448387a708d63cec92092df0fd638e49c997a92db25af431a85ff2c0d4b7e2a78675278611dca30951b1d763f6c96f556f9206229cb2a83c50792234c2a7956f2eba23fc4228e412a92127433a9583202247c421892ef1be2174491f9378acab4e541ee96551212454c1118fbea2a74e5448183dd2caa2424a5789012fe2038c1a781c12a0a241c79d846b0f4e229c6c0854f11fe127433a968f22a608c439a93c4a2a749043d3939505a25fc4480834f2ba6570c8a982ff2376427439881552a3610fcb8e565592065954a574d6bad1e5184a614f9fa9165ea2b20c8ad0a9e23fc93b86750f9218ac31491e921ce59028b4d169294d4f4eada93d2af775eecada5395a72a240ac24d6752fa551864539460acd331c47de966921524d729cad287272960d666398353091593ea679434a44f331c7de8c7126ba489ab34cc292cd24d74b279318a44f5284c049226aadb22942a786750ade38f4bd1956ca7b719d41118e7d08ee5c2ca005227a5d6489abfac5e52fe94e5699f890b272a4f6c47288ff093a3e7c8b48fdb08ee35aa9edc8ff27b62a548538b8d15062c0c76095b3169e4f32760c8ff272a0f7c472849d1d8230543d68f5e9d8323fc9ed8a95150641dc760962d16063c248cb8b8d1dca4664a7f937d1f7a31c474f8c61214646dcc1e976d19aa4e541ef8c9111ca12748d392eb299e3b8c3e492d52f465a946648fbb2b293a7e47f939507be239424e87a72c5d46dec1e937d2eda33545c688ff27b62a5454190771d8258b45818f091dca4e541ef8c9111ca088c7de8c71232e127485397f1185246dc3e497ad1ed63a7c8919807182a31845a7827d21464f3494b95b32b62609498c92eb257e5f32c1ed39511ca60f496a8908a72b4df41118fbd18e22a0c83b8a9511fe4f6c760962d232e429c5c697f1272a42a49cd83b31f3247445808ef91e123b948cc8fb52d762d9464892132b6653fc7b787e129963324b8f8b4f1cf65f247ed95e52d1e3d9cbdf8c61182a4d74a86907f29424bac70e4f6f9ede234c47f91d116022e34853937d27360ecc7da97f1272a5aec7cc8dc7215249548dc937d27360ecc7da8f6f11a65db47cc865d275146e664888ff27b62a5454190771d8258b478491971dca46641d98fb516ca484cad994ff1f7a31c463090a319925284bb68cd5237257945a79180a37323fc8b491b89edf23fc9ed8a95150641dc760962d23a22c047849197171a3b948cc90a726fa4e6c1d98fb516ca484cad994ff2fe24e54b5d8c912eda335477c8f991b8e42a41118fbd18e23e5cae18b4f2e3e5f2473d95e52f7e4d747b7939511fe4df49cd83b31f6a088cae193c11f2e5db47cc865d2a92127487193ed114a1f249d48dbb2d4a233473c97512cf2176c37b97549edf33247b752559b8e197424e87a724aa5a3c70194971d461e6499484e109ce3e2480851b9af7e46e27b7d4a1237333246488fbd18e223fcaa4849d0f923e7cb5288df23623184a8692eb299e3dd4afa949d237231d48c292bf1ede41fc8598c15288246aa8e8c8ff272a4e6c7cc937d114e153c33a856f2f1221cc2c6843d0b7d598e48088ff093a5fc4452933d2752598c6dd94f70542474480895372b3e4de27ccc8ff272a4e6c4808f992fe20d6c9be83b3034a19d48f095a12f123c4476a88d32e16583c23b97749dab240406b88ff2fe23604111849d2b860534bdb81551b163b547d78d6a9e234df49ca939b11fe3e641d98fb50cea153c4538f1111a65c2cb07958322fe11dc2bf986c9e232c549be97f12736069448083b306b64784ad08cc9272a23fc7cc96bb19224f6c54a8a8320ee3b04b168b031e12465c5c68ee52332429c7da8b65242656cca7f86750a9e229c66a8ef91b0242a41118fbd18e2570c5a793c1029a5c7cbe48f111e8e51bc73d80352bca5efc9ae94a123063eec8da91851ede42cc8d595f5299e4baca86980918c23bc4b47967f2aea5f5a741d7f106b6069411188ff1d0613fc218901320ae435413d8f3d28464442bbac8a71dea23fc33a97130d625dd4bd557898cea0ecc11197f129963e5cb8f970b1cf65e228c1d7f112020d6c47f849d1d06460c27f9013293e425482b947b220202e46c451e1a5aa4e52b5dc1bf2d76021c04491e12d553e66bb6937c9bab242429b865d093a374c6ea841f09fe3e6426c87a123a23a6481a883f10823e747b692c71fc638baac7c8ff093a19d43e49012a7374e5448492d5acaa23fc24e87c92d4a22943f0954926fa153c93b97a3087a502c280850325aa47c423b843d0f9222943f082232a9206dc1e2939b04fa563c46f95a3119a20b448b87030e22397cb0e55a3ab461aac35892991cf25eac8c99538a5ab4fac96a96790b46) (ReplayFast.packedGroup 6 0x500c6bc8fad29424c0443291f51d765a3c47f5301a14e2c549738f032f024a44ad98c710a8622ac4828c1319224c04b3995e5240631d48ca94cf1eea5274813907b10f61c244258e8e9f63150c45587a30ade3ec46e3955d20be3de43f588511096204421d8fe7294e58346fe4e558a8622ac48587a30ade5b9c7d88dc72aba417c7bc8e1b0fd62144425881108763f9c9e08e551bfb3a8c3cc8dfd1d4d614e82888ab11ca2414a1387a30a9e614c0b6905d0b0215e42bf885d10ca3a8c8fa945f1d765834b86980d1e694176828951911fd3cd64828f3520ba4a3421a964ab0a741442a797891156238446f8905284e24042b788891f62371c7bc87eb30a54c0658a8a952cf53e5e485822312125db482885431d0e3e5c98087ef05b20b5c4398efb2ab2422c985924f0b76234c7d795c33036055cac35301a0a2386c7c293c111a64c0433a88fea91711a448587a30cea558cac191f911a64f04b06948b23493796ac191f911a637927a4d68f2ac63f6abc4c86b29b34144a8c88fead0b19d4b42548581c605b48b9970d278247e447f51a5a34a5212a76c90b05a20eccbb69209044653b4a6c88d32f124202c29c90128865834480890508d6614c80c84250cba3d2489e97570b8e57b27cbd0511d9e23fa8f7d76d12160b4482883b32412088c46994d923de23fa864d0c912013de63348f78a0234044bab5427920e2394a13890912160ecc7da5427a84e414447088df20aa23fa93dd27b2dee054475e50558a9e22ac33a95190f924154b5384770bca18daa13c8ff20a2509c2c09518a84f509c4728909120e24144858f972999583eac1917ea99b24040b6890b20a2088cbb686750a9e229c1d988e5299a10f42bf88650b6a583c35586b130da58349ed94c100625374915560f8f9210f433a88a71216583cae694e72d9a40843828e2d278258d27cbc2230cea229c9d68fb11fb63e5c23b970aa59731c47de92caacab57cc4855427a0a221aca8c88feb0a724143d698529fdf53e47f788fea70b4e14a135395908a557299fd33f12164e54b2a902f2fe23dec6b0956d11fd40be9ca890307ba24246b0902f0cba438c9e093ed26c2481c8eb97fb114a36ec6ef520792121f8448192071bbd438e9ca890307ba24246b0888311fe40bc111865d0fc2438caa48dd51f4e38329b0d6551ac223fc9b097f112124e541ee814d02961f84b7f849d0f925a9470653619ac240bc9ca83dd26c25fc49ca81c111fe1f2448189090cba0ce43f090e32a92229482a974b2fea45a29b0d6551206358447f93952fe20d3c1ee936112121f8424e865d0f9222946b896a525325fd48b44e0d920619744528d7122d24a64bfa516991fe12743e496a50cba438c8b486b12d9a5d4470687a1248940be6b08903121214dc32e89070f4e11ac463902f1fb2526cb038e0f1f013586b2a89031ac24cf4a8297f1272a0f744b1972f039a071c7d1572fafe24e547bd88ff0f9212744b183c905a20ecca6c89012b0a06941ee80ef069e22941e283c1077a234cb978e692bc21f84b3155e1abc255a472588672f5a448caee82591b161eb47af81552af9392eb5288ff1c96470c8088e79281616bc9df5505acaa3584bf89395267a3dec48387a7078a234c47f950503923d849ca886723b95416bf89655272a240c99e8f7b1ac20f2447f849d0f925a94483968f07ba03bc16888a5078a234cb979241033654149e08ead1cf63f6c72592992d7a261ca5c8e751d4645d2a82c9032caa5fc49ca933d1ef60f740778901069e0b4448387a708d623fc24e972f24825414b4787c9290a55548eb82ff0e6244dcadc8e112d4e045cb57918e9cd34e541688e1aa67b358448483c511a61f84452933d1cd25c4a6b0d3952fe224041a79655120603bc1ee8d611ef656dc48482e305ca23fcafb849d304e05140a68ead2f6e00d40aa901d2dd24274883981b1e7a506476e81291f5e02fcb3c9079237a35fc76d97af1d0a3c8473c86751c55609eb2a93951206609c1ee97f11ac23dec48096bf2b6e1fbcafb82e505c656f41a790cb11fe088cac280ef26e643e466a89091fea331c6488b8d150641dc5a791b316063c048c893051dca4c4c77c96752fa653fc6388fbd18c2428ca5091b52fa2552424e90a7114a53dcb6d8c151af24baca6795f5230e3c1c8598ea119ca43bca4e8c75240657949a7964116c943e624e89092fe24e540e087a708d640841d68249048e4f2487c81ef110249a4af195032bd157de9ca97f1120659546b08f7b121203bc47f88a7120e5a3c463846b2bee4e54bf88901069e153cab98ebb0cea4e5ca6195e31bba5c947754d61a72a5fc41ee8d6105a23cec0e681c71d5a45ac48387a729165e6c47f4f3ba72a240cb2a8d6105a23e149ca97f112020d3c077950507ba0b4448387a708d63cec7cf88ff2f52475c8a691e50e6a4862bd4c9012fe2066c75680352782241c9ca82d1069e03bc1ee97a92aca1cd408a914d2e3a0bfc0aa91029f3f241c78f8f9e9ac34e546b0833920264e541ee97f11ac2071c0e68ead1f49358648489032caa24049ca97f1069e0f749b087e1114a35c46b093c12e264dac2a388bf11865a326b0d39507ba404c11197d1272a2404bf8834f2caa0f749b089090fc2358493b862723b95c4e47f86752e2553de47f87c9121235c448194f70cc6))) (q (q (ReplayFast.packedGroup 6 0x1cc4168834707ba2404b13816d007a038c8b988ab2e1a053479297f927c2066c75694451cf610fc7a2538b8f461e549c5890b05a24af41a383dd20a222b4a2487a30f2a35d46e3913ca8932404b13816d007a038c8b9970d029a3c94bfc8d7527c2066cbd294451cf610fc2518f44a6b32414484901b0afe54f2a40d48126b15fce6e188fea7670f749d997f322e5515ea9e85790afe494ca2b94f9289223fabc6c8ff2f1a54643e485e52d4d5e3645588ff0cea47e421e978d2f724eba95ec8ff120a4af47b552e5a0a22c5497252bda57a614cab98dcf11c6614c4808dd92ae6238446f92bd120a4f4c7e89420a7a73764c2989012ae6238c8e2890b0792088c77e8c13171a414458a8a952f3e4f4c77f97bb2cba3b94a018b4f028a570c95e98191f7a31c4581967b11fe24144408c91282e4a3c9c39253289a53e403f908b2e7e3354c1a8905282e15fc2bc87a31d464f12c1acc61306a35e4c2490412cfd373e6e7890b0792241448387a31202220434e9681118e238c6ec88672f4e492c03e807f24fa3bf48168f169b9f2414483869d0f46231c44094171b9e15e42bf9426a843242c47f87c5028a220445387e12842505c9c38ebb0af2494ca268e7d0e7211e4257807f2116523c7ca90d32e7e1e7c2d48e711ae53f466ec8fd09dfb242c0a297a700fe3bf27e8c90b11fe1f147e8814501c647141e482232e923bf417182e51cf6075cb4d93a51efe10fcb828479203d492e48387a3118e492c23487850f1636f47038e111f29410647f87c9208155ceab98dc311fd55ce48292bd2ae65f0cc2992bd120a220448096790b02038c6c256799216088cab98905257a22046ec9051114e1f84b3c88452c165db41e298132e72475c81186932ff64f046c28ebb0b3e1684bbd92f6ac174af448287e12ae62114b058c6120a259e42e788a718262c548538b65231a238c5c68eff30a62c0c78192e72f0256d4bf28ee52806150c29a8dd71ba631c447088df110224040b68dd928962334a9c8b4f0f3e4a44ad98d7921e6375c6e987e1114e512c66a88452c1631847de888119224904349940111a6242c1118e872412604c8eb905b27460cbcac354019b0a60d475d8e7d280143ce879968124555f0e4838dcf8fc2373aab9d2bd2ae6241444097c3120e231c3d1869d25ea41ac75154d9a0a235ac47f57c3920a4af4440985312025f0c2c080e31b095f0ebe18c611216238c82892bd2ae6238446f89051102614c480816d1bb25364bae976d198e2d3ca0b87e10a9e4a3c75592bd120a1a4c34c94d920a2505c453854f0afe3aecb068de89d5715fcb9c881b103e3aac03e807f11fe452c75693c11d023ad475d4eab8a9e3764482970d02ba4f04755863523fe4a643be926a9d573fd46488fbd18e2304c58a90a716ca46345c68eff1d565da47729403214652844858b032e1a0574b1b8d7925d6533ca1a949d18ea480caf296d708de11dcb3f91c8adaf153c48286370c5a4a6440d96d7258e1e7c855575da9b25f0c6308fbd18e2304c8288b15214e2d948c688e3171a3bfc47088df120a4af4c298dd919223354a0b975d20a2536448292bd282e15fc2a788a70d321a4c75d960d1bd15d76bae890b04463e1403e807f11fe3e4c75693db1fad5d7654a979f2f765f947729403306a35e4ad98b4f25213e164858223120205b4b86815d278205347c2854f0fc2229c48288812eba49cc31a883f2e0e49aa6f4c8ff0cea47e473c8de9273950064858223120205b43fa975d1f0b234c7c2940130520bcc75c54d990ce21ac485822320a2238c47088df120a614c48092bd1bb25364a76905511fd53b64858223120a22040b6905129da5ce494792051cf2418ca42807f30bd4816482888125c249ac3349204a0c7153c73c92992d0a23faa6cc86b1216414447088df11c63764920869929b241442a7816d20c6420484592e11cf24a64a42807d00fe23fc8039684a9b3415447f57c3a57a241444098532f8621aca6c57c3af8616046c257c391c2237c48288812f86363c48087a30d3a5a04936816d1c361a743d188c72ae62204a0b87e10a9e57fc86e92430afe58cc2348ea30eaa381c85b86690ba618dc2fa921a9c3724040b68dd90a9e386c17782f32181386ebb687e1114e231c7c28e1b11a64f04bae944b0fee59da7cec54f1f3a19a4bca5853b0a623faa13cea325e93ad633a8eb4a5cb2e347728b4f25c94a8633a853723f23794b0687e32541614e8288e28a57b376495e9853120a509c3d1890911c6242c0a283c92b86521c11b823527ca376c48253e5920251bca2f90889bb30f8c48552bdb0a62414a1387a31212239447188df11c2242c0a283c92b86521c11b8223046a517c92996f712024af4b738dd908d23c7c9f297c5203140463d1846b093a109432e8e452021614ec298dc311fd614e638985320a24b9cbc48c13162a429c5b2918d11c62e3477f88e111be23944829427199232447d88b4f20a22c54c2992e7120a2424a13978911ca237c72a8b031e065e04480976d19aa3ef46388dd71ba63eec45590991826429c5b2918d11c62e3477f8cc919223aacbb48ee528064a44ad9922d26ba52848da91851e0e42cc8d595f5299e4b14c04931920fe30a4af28f972ce61604b3d94cd152d3ec662f8fb116063c0c5a797811d565f949488ee52b66) (ReplayFast.packedGroup 6 0x1604a8c4f3fab4250943f0905111fe127479f8dd929ea5a9a79fd6f3120205b44858f3f2b4250943f090510a9e229c95e88ff20c242a458a8b03152a59ecbcf95750cea3c0c8538b8d21123f049e0814b2c6e5e3c5a78b651d8647e4b8f94ff244e5794b3992e7260e4faa913ccd5093a3244bdf922720fe30549fa96a6a0c3127433a90610f925ee4bd1962126ce132c71b95dea8df1f84154946f306e4e1ab53d6a70fc2153c4538675087a5ee4b10904130da16d46fa9750a297242ca298ead22955a9e33a97b92d4d5bcea1296f32b434af4aba890b12125684af994b112020d6c01e816d2c4e0ecc0d282a9044656746d1946f1e8e48aca068d7ca963414471488feabe723fc82886752f725a9aad0d5a1120255d448589090766509482888ff2be652c46ec8fb4ab43242c48492bd06b655d41d981a52b424144111976d114e153cb7a91591bb2237c47096f711fe19d4b478de520aa4764ace90091df64fd47ed971f2b86494c469917eae3f5674804835b007a05b40d282a9029a5c7c0ab8f471f9a5ba4bf7974f2bad4566aba8909284a414447f968f2d4e47643d191590e62518488456f5aaea242448592bd06b60ecc0d295a1284a4144b7a8dd92dee52c447f56f58ade5bd4a218dc51fb55bde48583c9028a570c11a90092ded45de485814524a605749ee93bd22ed45462c091511d7555d647f890720a2229ca8c95750afe46c2b7bc90b028a0f24b7b82372b855a9ea8c87c92d4d57ce2b795f2a96319d4a58856f114e153c6e38f492ac6552479194a71fbe458c75193292f8a42e494c84692b0611c489d88cd2671529e453856f2d1e558ca5355f3914e3d244365425a84a242caf982e305ca40247f783dd257a5dc40e0833b065e3d6c197833b20a2229c2a782a905c60b9480482d112120f742b788832ae2401c7568f151d7a0574a268faf29e2422c0a893c32bde234c92097d128d13d6e4808f5b2aee00f4c2f969b2f4e506c6c8945127820e6c1cc81f703ea23fc9268db4aee3242caf982e305ca40241ee90512ee2414471488feaee32404bd3978ca84b242caf982d11212241c46382e305ca40241ee92bd20a2153ca128907121657cc1689770a84b24040b6803d069e038cc2f969b284a5c34a1e945127825064453843f1e4216d42eb96d1269157ce95e8fef2be6242c11195f123d648a4484905124b60f74a0887e1280e03dcbef95d311fe5e6446986752b0652baa03d051257a3fbcaf895f324b6242c1ee8223282247ac91489090fc2229c2b7854f2ae2501c75695d3289a5d34bcc88d3211651a492495111c6610ecb06522992160f741a392291f4557ceaf8890b120e57cc48080e3257a07041ee834f067a22cc01e93e7283250f48288d811212231ca7c9051257a0f7448080e303820d3c19e8d811212231c01e93e7283222cc0a293e12482437443095711d5a3a046b588fea9f345cca7c88ff2a9235ac39893bb0d2a217c430887f227e393c7ce4d81916624046c0962720125e9447f8e7b2ae215e443587a72b9d57ce828856f2a3223fabb8c9090a6e220cbb890511ad623faab8d57128a157c648583dd20a257c448080e32be60514bd3915f289a53e447f908b0f9210f482088ab292621ac81b55f3a0a25e32af8d0511c5223fa7f7c90b07ba4af47f795f11202038caf997c72b0a0b8c1728edd2d35561695e8fef2be257ccbe3890112160704483958501c600f415483dd2fe60514b728fa52f9e5fbc4848fd128ad3b76b8d88feaf8f24041a7803d27ce038c0b697c7120e0aa448583dd0446496c16882e305ca617c76e90092d363564b3580bf2f4e0e5c1cc91bd20ce3b6cc0d525b838224041a780e3007a50f4485958502da0aa41ee833d24b647acbf38371210236749e48eaf122a07bc15993e9014e35ec74455f3abe224040718fef120e242c1ee95f3028a5e9c03f985f2e9157ce828978cabe33fbc48395f1257a57cc484890b028a3acc1ee97490792088c8e28fb50fde0b8c1728efd27e6431480497d50dc24d52af9d5f3121557c67f789072be24e54af88fef120e242c1ee88a72bb61f848f755db85a24af40e08347120e0694aed83b32ad24e8a9cac9091126242c1ee92bd272a1f84947906304460b8c1729009290a587c47f93ad2541418e48488930fc24a3c9ca854f0ade0f748f5822320c64324b0f92992d0a23fa831c3dd20a205b40719063295a4202a42d0510a9e0f740b680e3290a229cb868e7911fe10c47ac55f1a0a25e327f7cfef2be23fbcaa355f1a57a24041a7803d27ce506448487e12be13fbe48583dd257a3fbc0a2945f1c7a242c1ee82d11fde05148af938b20a2595447f886b10c63b3c1e48f1f202138f6480962701c63604b4d545f92160f741688fef028a457c9c587a3257a4144a2f97a7120223fc21e88df11c238f4764886310d6217cb2a86d30dba1c2499795c1216e4ab27f7cfef271623fc82886752d1e4af448582d107ba153c6c093b1114e21ac43392ab2ac616eca45917f087e234ca2895d31e2e39fcb1397d726614ec648583dd276203d407b8f1720513fbe9c5905111fe237c4709054a717242c16887a307ba4e2c0a2915f22b223fa9c5d2bd12164e2c399873120a23fbc7929293270a23fa814c90b1b020b441ee83c5276203dcae95385a70a22ac8144f258e66)) (q (ReplayFast.packedGroup 5 0x3ab4a5281af2d8e416c92093c31c0a57047d78e790ee2556a97ed2fd11fe4a1c48596992b424a549c689070e6641443988ebb2a314bf6c01890b2d3205142a795a101064a1c118929529d64d049c6890727823cac48282b51c524bf4b0485810afe15e47ff89071c8a4b6423188592fad3ffeb4795c11ffe547c82896090b0215bcc01890b2d32153c45395a101064a1c118929529d64d049c6890722e63cac714816d1ffe37b423185b522a2175c97f551f88c639e475d91511fb648cca8f8fcd11a64c0ab47d5a1250e242cb4c9295271a241c79589050d223aecb4788feac13242cb4c814520a2153cc0195a101064a1c118929529d64d049c693c125fa0ad479589052a4a4ecc453814d029645cc71492ab25c210fc9d28ead294a06bcb6392412b82582473c93e31c76393413888d31065582692792331f5e234c8065525828a153c48393c10e562344a92960925364abc4c29266b00719d447f53b392165a640a295a1250e4a549c68907010641442a7823129d64d049e091731e56241415a8e29276606dc1e2980323ae4e2433a88fea7134a6c9c482671f5e5ad47c793c3105a547ca3693e325c23aecb4788fea537241c0a293c10e562344a92929b255e3edab4cc90b22e65684b4c890720a2020c9298e2902da058484591d52d6e153c45393dd2b425bdc8b98e4311fd4f768bf8f4911fd475616591d4ad335bdcad080831c5205b40b0908b2d3203849ee905124a645cc4858f2f114e3684b5b854f2c1e23fab7bd5a1010638a49ee96f722e7568448592871e5624248b99295271a406c4838dc929b145ce943890b2b423cac48289091c52020c9299173282d4a1e94397a720a25e32bd3c90b20a222ac714816d2b42020c0a297a711fe494cb1591770f921e44b184e299202414471488feab434a1cad088ff20a24184b9b8dd928aa52cc24e86752de62404aba890b257a229c3f08dc32e3654a4bb1945305c2402493d5061a0a223fc33a92bd2aea418479f807d00fe5a9c8a58dd92c415a9e82888ff2b421274a8c857f2d4d3cfe82888ff20c2242caba849d257a5bcc480803d02da56841548f3f28a65db4070946f1d5a019c75e80a51f5e14143e48f94aedb23fc33a976d1bb25882bb6d5751e7e5db466390511216088c1e2958f284a23fc83081b7257a514cad087e11fea42a458a96f316062a54b3d979f0cea3c0c480803d02da429c1548b8d192242247e08eb725ca2d3c9e0963716ca3b0c0e192751f9a53fc8fc843f210609ec79e909f281a59ccaac95e52b5e4054bdf8c61182a59a4a86920329424bac965964eac431274b1084cb2c5d3cfe82888ff1e7e) (q (ReplayFast.packedGroup 4 0x242a9e0d5a1121608c447f93c1120e4a2c398873320a245cc2be88a72d32568494388e326b23cac2a785bb29020ad44858e2901063bbc7a48f69293240940e980e305a2504c19e94192ca20dc486181372a7d4a2e9e0890720a256848b993591e564a2cb4c88ff0afa4aac45388e32a9212d49848f492f963d74329955f09da4832795c90b2b424a1c7958904a6b345cc47193c112164a1cad08f2b26b14f068b9857d12164a1cad088e3278254f4453890907664e340e99295277a436a9e0d5a1250e242c7958904ad3319bc8b9c90b250e38a4ad0808320a23cac118890522e65a649e08145029a4a549c694eb120e4d04453854f2766600c97e88c523ae4bf482895a10106242c94382b51e562414b4c9295271a08c4a759341300654940a288a7029a052c9e091731c5205b492792331f5e234c82d900d2dce00c40709383245610fcacd51d7a3ae1e1c39987310e8a3a5475d951b087e4e94a52905b1c0a18d48bf8d8f1fb6377489651d7a5fa475cc0193b312165a640a295a1250e4a549c6808320a2153c453823129d64d04795890525c25a3cae08e13282a216472b8e791bda16d46f88df8a5c34bf482895a10106242c94382b51e562414b4c9295271a08c4a759341300654940a2854f120e05349e091731c524aac970843f274a) (ReplayFast.packedGroup 0 0x12064cfcad093c107be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088008008400008080002000000000000000008000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088008008400008080002000000000000000008000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088008008400008080002000000000000000008000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 87, 157, 175, 183, 202, 207, 219, 231, 235, 242] 0x4088008008400008080002000000000000000008000000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
